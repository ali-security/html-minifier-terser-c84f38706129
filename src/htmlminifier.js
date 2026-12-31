'use strict';

var CleanCSS = require('clean-css');
var decode = require('he').decode;
var HTMLParser = require('./htmlparser').HTMLParser;
var RelateUrl = require('relateurl');
var TokenChain = require('./tokenchain');
var Terser = require('terser');
var utils = require('./utils');

// Patterns that need a run to end somewhere (`/\s+$/`, `/(\xA0+)[^\xA0]+/g`) try every position
// of a run that doesn't end there, which takes quadratic time, so such ends are found by loops,
// or by patterns that start at what ends the run

function isAsciiWhitespace(code) {
  return code === 32 || code === 10 || code === 13 || code === 9 || code === 12;
}

function isWhitespaceOrNbsp(code) {
  return isAsciiWhitespace(code) || code === 160;
}

// Where the run of trailing characters that `takes` takes starts
function trailingRunStart(str, takes) {
  var end = str.length;
  while (end > 0 && takes(str.charCodeAt(end - 1))) {
    end--;
  }
  return end;
}

var RE_SPACE_CHAR = /\s/;

// What `\s` matches
function isSpace(code) {
  return RE_SPACE_CHAR.test(String.fromCharCode(code));
}

// `str` without the whitespace `\s` matches at the end (as `str.replace(/\s+$/, '')`)
function trimSpaceEnd(str) {
  return str.slice(0, trailingRunStart(str, isSpace));
}

function trimWhitespace(str) {
  if (!str) {
    return str;
  }
  str = str.replace(/^[ \n\r\t\f]+/, '');
  return str.slice(0, trailingRunStart(str, isAsciiWhitespace));
}

// A run of whitespace and no-break spaces, where every run of other whitespace becomes a space
// (no-break spaces stay)
function collapseNbspRun(spaces) {
  return spaces.replace(/[^\xA0]+/g, ' ');
}

function collapseWhitespaceAll(str) {
  // Non-breaking space is specifically handled inside the replacer function here:
  return str && str.replace(/[ \n\r\t\f\xA0]+/g, function(spaces) {
    return spaces === '\t' ? '\t' : collapseNbspRun(spaces);
  });
}

// Whether the run of ASCII whitespace from `start` to `end` holds a line break
function holdsLineBreak(str, start, end) {
  return /[\n\r]/.test(str.slice(start, end));
}

function collapseWhitespace(str, options, trimLeft, trimRight, collapseAll) {
  var lineBreakBefore = '', lineBreakAfter = '';

  if (options.preserveLineBreaks) {
    // Leading and trailing whitespace with a line break goes, for a line break
    var leadEnd = 0;
    while (leadEnd < str.length && isAsciiWhitespace(str.charCodeAt(leadEnd))) {
      leadEnd++;
    }
    if (holdsLineBreak(str, 0, leadEnd)) {
      lineBreakBefore = '\n';
      str = str.slice(leadEnd);
    }
    var trailStart = trailingRunStart(str, isAsciiWhitespace);
    if (holdsLineBreak(str, trailStart, str.length)) {
      lineBreakAfter = '\n';
      str = str.slice(0, trailStart);
    }
  }

  if (trimLeft) {
    // Non-breaking space is specifically handled inside the replacer function here:
    str = str.replace(/^[ \n\r\t\f\xA0]+/, function(spaces) {
      var conservative = !lineBreakBefore && options.conservativeCollapse;
      if (conservative && spaces === '\t') {
        return '\t';
      }
      return collapseNbspRun(spaces.replace(/^[^\xA0]+/, '')) || (conservative ? ' ' : '');
    });
  }

  if (trimRight) {
    var spacesStart = trailingRunStart(str, isWhitespaceOrNbsp);
    if (spacesStart < str.length) {
      var spaces = str.slice(spacesStart);
      var conservative = !lineBreakAfter && options.conservativeCollapse;
      var trimmed;
      if (conservative && spaces === '\t') {
        trimmed = '\t';
      }
      else {
        // Non-breaking space is specifically handled here: The run of other whitespace
        // after the last one goes
        trimmed = collapseNbspRun(spaces);
        if (spaces.charCodeAt(spaces.length - 1) !== 160) {
          trimmed = trimmed.slice(0, -1);
        }
        trimmed = trimmed || (conservative ? ' ' : '');
      }
      str = str.slice(0, spacesStart) + trimmed;
    }
  }

  if (collapseAll) {
    // strip non space whitespace then compress spaces to one
    str = collapseWhitespaceAll(str);
  }

  return lineBreakBefore + str + lineBreakAfter;
}

var createMapFromString = utils.createMapFromString;
// non-empty tags that will maintain whitespace around them
var inlineTags = createMapFromString('a,abbr,acronym,b,bdi,bdo,big,button,cite,code,del,dfn,em,font,i,ins,kbd,label,mark,math,nobr,object,q,rp,rt,rtc,ruby,s,samp,select,small,span,strike,strong,sub,sup,svg,textarea,time,tt,u,var');
// non-empty tags that will maintain whitespace within them
var inlineTextTags = createMapFromString('a,abbr,acronym,b,big,del,em,font,i,ins,kbd,mark,nobr,rp,s,samp,small,span,strike,strong,sub,sup,time,tt,u,var');
// self-closing tags that will maintain whitespace around them
var selfClosingInlineTags = createMapFromString('comment,img,input,wbr');

function collapseWhitespaceSmart(str, prevTag, nextTag, options) {
  var trimLeft = prevTag && !selfClosingInlineTags(prevTag);
  if (trimLeft && !options.collapseInlineTagWhitespace) {
    trimLeft = prevTag.charAt(0) === '/' ? !inlineTags(prevTag.slice(1)) : !inlineTextTags(prevTag);
  }
  var trimRight = nextTag && !selfClosingInlineTags(nextTag);
  if (trimRight && !options.collapseInlineTagWhitespace) {
    trimRight = nextTag.charAt(0) === '/' ? !inlineTextTags(nextTag.slice(1)) : !inlineTags(nextTag);
  }
  return collapseWhitespace(str, options, trimLeft, trimRight, prevTag && nextTag);
}

function isConditionalComment(text) {
  return /^\[if\s[^\]]+]|\[endif]$/.test(text);
}

function isIgnoredComment(text, options) {
  for (var i = 0, len = options.ignoreCustomComments.length; i < len; i++) {
    if (options.ignoreCustomComments[i].test(text)) {
      return true;
    }
  }
  return false;
}

function isEventAttribute(attrName, options) {
  var patterns = options.customEventAttributes;
  if (patterns) {
    for (var i = patterns.length; i--;) {
      if (patterns[i].test(attrName)) {
        return true;
      }
    }
    return false;
  }
  return /^on[a-z]{3,}$/.test(attrName);
}

function canRemoveAttributeQuotes(value) {
  // https://mathiasbynens.be/notes/unquoted-attribute-values
  return /^[^ \t\n\f\r"'`=<>]+$/.test(value);
}

function attributesInclude(attributes, attribute) {
  for (var i = attributes.length; i--;) {
    if (attributes[i].name.toLowerCase() === attribute) {
      return true;
    }
  }
  return false;
}

function isAttributeRedundant(tag, attrName, attrValue, attrs) {
  attrValue = attrValue ? trimWhitespace(attrValue.toLowerCase()) : '';

  return (
    tag === 'script' &&
    attrName === 'language' &&
    attrValue === 'javascript' ||

    tag === 'form' &&
    attrName === 'method' &&
    attrValue === 'get' ||

    tag === 'input' &&
    attrName === 'type' &&
    attrValue === 'text' ||

    tag === 'script' &&
    attrName === 'charset' &&
    !attributesInclude(attrs, 'src') ||

    tag === 'a' &&
    attrName === 'name' &&
    attributesInclude(attrs, 'id') ||

    tag === 'area' &&
    attrName === 'shape' &&
    attrValue === 'rect'
  );
}

// https://mathiasbynens.be/demo/javascript-mime-type
// https://developer.mozilla.org/en/docs/Web/HTML/Element/script#attr-type
var executableScriptsMimetypes = utils.createMap([
  'text/javascript',
  'text/ecmascript',
  'text/jscript',
  'application/javascript',
  'application/x-javascript',
  'application/ecmascript',
  'module'
]);

var keepScriptsMimetypes = utils.createMap([
  'module'
]);

function isScriptTypeAttribute(attrValue) {
  attrValue = trimWhitespace(attrValue.split(/;/, 2)[0]).toLowerCase();
  return attrValue === '' || executableScriptsMimetypes(attrValue);
}

function keepScriptTypeAttribute(attrValue) {
  attrValue = trimWhitespace(attrValue.split(/;/, 2)[0]).toLowerCase();
  return keepScriptsMimetypes(attrValue);
}

function isExecutableScript(tag, attrs) {
  if (tag !== 'script') {
    return false;
  }
  for (var i = 0, len = attrs.length; i < len; i++) {
    var attrName = attrs[i].name.toLowerCase();
    if (attrName === 'type') {
      return isScriptTypeAttribute(attrs[i].value);
    }
  }
  return true;
}

function isStyleLinkTypeAttribute(attrValue) {
  attrValue = trimWhitespace(attrValue).toLowerCase();
  return attrValue === '' || attrValue === 'text/css';
}

function isStyleSheet(tag, attrs) {
  if (tag !== 'style') {
    return false;
  }
  for (var i = 0, len = attrs.length; i < len; i++) {
    var attrName = attrs[i].name.toLowerCase();
    if (attrName === 'type') {
      return isStyleLinkTypeAttribute(attrs[i].value);
    }
  }
  return true;
}

var isSimpleBoolean = createMapFromString('allowfullscreen,async,autofocus,autoplay,checked,compact,controls,declare,default,defaultchecked,defaultmuted,defaultselected,defer,disabled,enabled,formnovalidate,hidden,indeterminate,inert,ismap,itemscope,loop,multiple,muted,nohref,noresize,noshade,novalidate,nowrap,open,pauseonexit,readonly,required,reversed,scoped,seamless,selected,sortable,truespeed,typemustmatch,visible');
var isBooleanValue = createMapFromString('true,false');

function isBooleanAttribute(attrName, attrValue) {
  return isSimpleBoolean(attrName) || attrName === 'draggable' && !isBooleanValue(attrValue);
}

function isUriTypeAttribute(attrName, tag) {
  return (
    /^(?:a|area|link|base)$/.test(tag) && attrName === 'href' ||
    tag === 'img' && /^(?:src|longdesc|usemap)$/.test(attrName) ||
    tag === 'object' && /^(?:classid|codebase|data|usemap)$/.test(attrName) ||
    tag === 'q' && attrName === 'cite' ||
    tag === 'blockquote' && attrName === 'cite' ||
    (tag === 'ins' || tag === 'del') && attrName === 'cite' ||
    tag === 'form' && attrName === 'action' ||
    tag === 'input' && (attrName === 'src' || attrName === 'usemap') ||
    tag === 'head' && attrName === 'profile' ||
    tag === 'script' && (attrName === 'src' || attrName === 'for')
  );
}

function isNumberTypeAttribute(attrName, tag) {
  return (
    /^(?:a|area|object|button)$/.test(tag) && attrName === 'tabindex' ||
    tag === 'input' && (attrName === 'maxlength' || attrName === 'tabindex') ||
    tag === 'select' && (attrName === 'size' || attrName === 'tabindex') ||
    tag === 'textarea' && /^(?:rows|cols|tabindex)$/.test(attrName) ||
    tag === 'colgroup' && attrName === 'span' ||
    tag === 'col' && attrName === 'span' ||
    (tag === 'th' || tag === 'td') && (attrName === 'rowspan' || attrName === 'colspan')
  );
}

function isLinkType(tag, attrs, value) {
  if (tag !== 'link') {
    return false;
  }
  for (var i = 0, len = attrs.length; i < len; i++) {
    if (attrs[i].name === 'rel' && attrs[i].value === value) {
      return true;
    }
  }
}

function isMediaQuery(tag, attrs, attrName) {
  return attrName === 'media' && (isLinkType(tag, attrs, 'stylesheet') || isStyleSheet(tag, attrs));
}

var srcsetTags = createMapFromString('img,source');

function isSrcset(attrName, tag) {
  return attrName === 'srcset' && srcsetTags(tag);
}

// The candidates of a `srcset` value, split at each comma with whitespace before or after it,
// which goes with it (as `value.split(/\s+,\s*|\s*,\s+/)`, which would try every position of a
// whitespace run that no comma follows)
function splitSrcset(value) {
  var candidates = [];
  var start = 0;
  for (var comma = value.indexOf(','); comma !== -1; comma = value.indexOf(',', comma + 1)) {
    var before = comma;
    while (before > start && isSpace(value.charCodeAt(before - 1))) {
      before--;
    }
    var after = comma + 1;
    while (after < value.length && isSpace(value.charCodeAt(after))) {
      after++;
    }
    if (before < comma || after > comma + 1) {
      candidates.push(value.slice(start, before));
      start = after;
      comma = after - 1;
    }
  }
  candidates.push(value.slice(start));
  return candidates;
}

// The descriptor at the end of a `srcset` candidate, after the whitespace before it, as
// `candidate.match(/\s+([1-9][0-9]*w|[0-9]+(?:\.[0-9]+)?x)$/)` (which would try every position
// of a whitespace run that no descriptor follows)
function matchSrcsetDescriptor(candidate) {
  var descriptorStart = candidate.length;
  while (descriptorStart > 0 && !isSpace(candidate.charCodeAt(descriptorStart - 1))) {
    descriptorStart--;
  }
  var descriptor = candidate.slice(descriptorStart);
  if (!descriptorStart || !/^(?:[1-9][0-9]*w|[0-9]+(?:\.[0-9]+)?x)$/.test(descriptor)) {
    return null;
  }
  return [candidate.slice(trailingRunStart(candidate.slice(0, descriptorStart), isSpace)), descriptor];
}

// Named character references that HTML resolves without a semicolon
var LEGACY_REFERENCE_NAMES = 'Iacute|aacute|uacute|plusmn|Otilde|otilde|agrave|Agrave|Yacute|yacute|Oslash|oslash|atilde|Atilde|brvbar|ccedil|Ccedil|Ograve|curren|divide|eacute|Eacute|ograve|Oacute|egrave|Egrave|Ugrave|frac12|frac14|frac34|ugrave|oacute|iacute|Ntilde|ntilde|Uacute|middot|igrave|Igrave|iquest|Aacute|cedil|laquo|micro|iexcl|Icirc|icirc|acirc|Ucirc|Ecirc|ocirc|Ocirc|ecirc|ucirc|Aring|aring|AElig|aelig|acute|pound|raquo|Acirc|times|THORN|szlig|thorn|COPY|auml|ordf|ordm|Uuml|macr|uuml|Auml|ouml|Ouml|para|nbsp|euml|quot|QUOT|Euml|yuml|cent|sect|copy|sup1|sup2|sup3|iuml|Iuml|ETH|shy|reg|not|yen|amp|AMP|REG|uml|eth|deg|gt|GT|LT|lt';
// Ampersands text would read as starting a character reference, for `&amp` to precede
var RE_LEGACY_ENTITIES = new RegExp('&((?:' + LEGACY_REFERENCE_NAMES + ')(?!;)|[0-9a-zA-Z]+;|#[0-9]|#[xX][0-9a-fA-F])', 'g');
// Ampersands an attribute value would read as starting a character reference (which a legacy name
// followed by `=` or an alphanumeric does not)
var RE_AMP_REFERENCE_ATTR = new RegExp('&(?=(?:' + LEGACY_REFERENCE_NAMES + ')(?![=0-9a-zA-Z])|[0-9a-zA-Z]+;|#[0-9]|#[xX][0-9a-fA-F])', 'g');

// Escape the ampersands that browsers would read as starting a character reference
function escapeReferences(value) {
  return value && value.indexOf('&') !== -1 ? value.replace(RE_AMP_REFERENCE_ATTR, '&amp;') : value;
}

var RE_REFERENCE = /&#?[0-9a-z]+;?/gi;

function decodeAttributeValue(value) {
  return decode(value, { isAttributeValue: true });
}

// Template delimiters, so that escaped ones don't turn into template code: Decoding character
// references as well as CSS and JavaScript escapes, folding strings, and removing what separates
// characters can all write delimiters the source doesn't have, as when `\x7b\x7b` becomes `{{`.
// Where that would happen, the source stays as written, as escaping the output instead could
// break actual template code next to it.

// What common template engines and server-side includes use, whether or not
// `ignoreCustomFragments` names it; opening delimiters decide, as closing ones have no meaning
// without them
var delimiterPairs = [
  ['<%', '%>'],
  ['<?', '?>'],
  ['<#', '>'],
  ['<@', '>'],
  ['<!--#', '-->'],
  ['<!-- htmlmin:ignore -->', '<!-- htmlmin:ignore -->'],
  ['{{', '}}'],
  ['{%', '%}'],
  ['{#', '#}'],
  ['{!', '!}'],
  ['{$', '}'],
  ['${', '}'],
  ['#{', '}'],
  ['@{', '}'],
  ['*{', '}'],
  ['[[', ']]'],
  ['[(', ')]'],
  ['[%', '%]'],
  ['[#', ']']
];
var RE_REGEXP_SPECIAL = /[\\^$.*+?()[\]{}|]/g;
// Custom fragments starting with an opening delimiter from above (like the default ones);
// digits after `{` would make for a quantifier
var RE_PATTERN_COVERED = /^(?:<(?:\\?[%#@]|\\\?)|\\?\{(?:\\?[{%#!]|\\\$)|(?:\\?[#@]|\\[$*])\\?\{|\\\[(?:\\?[%#]|\\[[(]))(?![?*{\d])/;
// How long matches of custom fragments without literal delimiters can't be known, while looking
// at all text before would take quadratic time, so text following more than this is always escaped
var REACH_PATTERNS = 200;
var RE_SPACE_RUN = /\s+/g;
// Comments after a CSS escape, which minifying removes
var RE_ESCAPE_COMMENTS = /(\\(?:[\da-f]{1,6}\s?|[\s\S]))(?:\/\*[\s\S]*?(?:\*\/|$))+/gi;
// What joins strings in JavaScript (`"{" + "{a}}"`), which minifying folds
var RE_JOINS_JS = /["'`]\s*\+\s*["'`]/g;

// Whether a pattern has a `|` outside of groups and character classes
function hasTopLevelAlternation(source) {
  var depth = 0;
  var inClass = false;
  for (var i = 0; i < source.length; i++) {
    var char = source.charAt(i);
    if (char === '\\') {
      i++;
    }
    else if (inClass) {
      inClass = char !== ']';
    }
    else if (char === '[') {
      inClass = true;
    }
    else if (char === '(') {
      depth++;
    }
    else if (char === ')') {
      depth--;
    }
    else if (char === '|' && depth <= 0) {
      return true;
    }
  }
  return false;
}

// Opening and closing delimiters (`pairs`); `opener` finds an opening one, `reach` is how much of
// the text before other text may form one with it, and `pattern` matches custom fragments without
// literal delimiters
function createDelimiters(fragments) {
  var patterns = (Array.isArray(fragments) ? fragments : []).map(function(fragment) {
    return fragment && fragment.source;
  }).filter(function(source) {
    return typeof source === 'string' && (!RE_PATTERN_COVERED.test(source) || hasTopLevelAlternation(source));
  });
  var reach = patterns.length ? REACH_PATTERNS : 0;
  delimiterPairs.forEach(function(pair) {
    reach = Math.max(reach, pair[0].length - 1);
  });
  return {
    pairs: delimiterPairs,
    opener: new RegExp(delimiterPairs.map(function(pair) {
      return pair[0].replace(RE_REGEXP_SPECIAL, '\\$&');
    }).join('|')),
    reach: reach,
    pattern: patterns.join('|')
  };
}

// How often `part` is in `text`, overlapping occurrences included
function countOf(text, part) {
  var count = 0;
  for (var index = text.indexOf(part); index !== -1; index = text.indexOf(part, index + 1)) {
    count++;
  }
  return count;
}

function increment(counts, key) {
  counts[key] = (counts[key] || 0) + 1;
}

function hasKeys(counts) {
  return Object.keys(counts).length > 0;
}

// Whether anything is there more often than before
function holdsMore(before, after) {
  return Object.keys(after).some(function(key) {
    return after[key] > (before[key] || 0);
  });
}

// What custom fragments without literal delimiters match in `text`, and how often, added to `counts`
function matchPatterns(text, delimiters, decodeMatch, counts) {
  counts = counts || Object.create(null);
  if (delimiters.pattern) {
    var pattern = new RegExp(delimiters.pattern, 'g');
    for (var match = pattern.exec(text); match; match = pattern.exec(text)) {
      if (match[0]) {
        var key = match[0].trim();
        increment(counts, decodeMatch ? decodeMatch(key) : key);
      }
      else {
        pattern.lastIndex++;
      }
    }
  }
  return counts;
}

function replacePatterns(text, delimiters, replacer) {
  return delimiters.pattern ? text.replace(new RegExp(delimiters.pattern, 'g'), function(match) {
    return match ? replacer(match) : match;
  }) : text;
}

// Whether text has template delimiters its source doesn't have, where all that may have happened
// to it is that references were decoded and characters removed
function formsDelimiters(source, output, delimiters) {
  if (source === output) {
    return false;
  }
  if (delimiters.opener.test(output) && delimiters.pairs.some(function(pair) {
    return countOf(output, pair[0]) > countOf(source, pair[0]);
  })) {
    return true;
  }
  var matches = matchPatterns(output, delimiters);
  return hasKeys(matches) && holdsMore(matchPatterns(source, delimiters), matches);
}

// As `formsDelimiters`, for text that has every `<` escaped when written
function formsDelimitersEscaped(source, output, delimiters) {
  return formsDelimiters(source.replace(/</g, '&lt;'), output.replace(/</g, '&lt;'), delimiters);
}

// What template engines would read as template code in texts, each piece up to its closing
// delimiter, or the end of the text, and how often
function findTemplateCode(texts, delimiters, decodeCode) {
  var found = Object.create(null);
  texts.forEach(function(text) {
    matchPatterns(text, delimiters, decodeCode, found);
    if (delimiters.opener.test(text)) {
      delimiters.pairs.forEach(function(pair) {
        var open = pair[0];
        var close = pair[1];
        var start = text.indexOf(open);
        while (start !== -1) {
          var closeStart = text.indexOf(close, start + open.length);
          var end = closeStart === -1 ? text.length : closeStart + close.length;
          var piece = text.slice(start, end);
          increment(found, decodeCode ? decodeCode(piece) : piece);
          start = text.indexOf(open, end);
        }
      });
    }
  });
  return found;
}

// Whether text has template code its source doesn't have, where delimiters may also be gone, so
// that counting them wouldn't tell
function formsTemplateCode(source, output, delimiters) {
  if (source === output) {
    return false;
  }
  var code = findTemplateCode([output], delimiters);
  return hasKeys(code) && holdsMore(findTemplateCode([source], delimiters), code);
}

// `text` with the character at `index` (a surrogate pair taken whole) written as a reference
function escapeAt(text, index) {
  var code = text.codePointAt(index);
  var length = code > 0xFFFF ? 2 : 1;
  return text.slice(0, index) + (code === 60 ? '&lt;' : '&#' + code + ';') + text.slice(index + length);
}

// Escape the first character of each opening delimiter in `text`
function escapeOpeners(text, delimiters) {
  var pattern = new RegExp('(?=' + delimiters.opener.source + ')', 'g');
  var result = '';
  var last = 0;
  for (var match = pattern.exec(text); match; match = pattern.exec(text)) {
    var index = match.index;
    var length = text.codePointAt(index) > 0xFFFF ? 2 : 1;
    if (text.charAt(index) !== '&') {
      result += escapeAt(text.slice(last, index + length), index - last);
      last = index + length;
    }
    pattern.lastIndex = index + length;
  }
  return result + text.slice(last);
}

// Escape template delimiters in a value or text where all of them must come from escaped text, or
// leave them where all of them must come from template code; `null` where there's no telling, or
// escaping isn't possible. `output` has `&` and `<` escaped as needed.
function escapeDelimiters(source, output, delimiters, decodeText) {
  function holds(text) {
    return delimiters.opener.test(text) || hasKeys(matchPatterns(text, delimiters));
  }
  if (!holds(output)) {
    return output;
  }
  if (holds(source)) {
    if (formsDelimiters(source, output, delimiters)) {
      return null;
    }
    var live = findTemplateCode([source], delimiters, decodeText);
    var all = findTemplateCode([decodeText(source)], delimiters);
    var code = findTemplateCode([output], delimiters, decodeText);
    return Object.keys(code).every(function(key) {
      return (live[key] || 0) >= Math.max(1, all[key] || 0);
    }) ? output : null;
  }
  var escaped = replacePatterns(escapeOpeners(output, delimiters), delimiters, function(match) {
    var index = match.search(/[^\s&]/);
    return index === -1 ? match : escapeAt(match, index);
  });
  // Escaping can break character references, or have no reference to use
  return holds(escaped) || decodeText(escaped) !== decodeText(output) ? null : escaped;
}

// Escape the start of text that would form a template delimiter with the text it now follows, or
// might, where that's too long to tell; `before` is as much of that as `reach` tells, and one more
// character if there is any, and `reUnescapable` matches what escaping would break at the start
function escapeJunction(before, text, delimiters, reUnescapable) {
  function forms(after) {
    var joined = before + after.slice(0, delimiters.reach);
    return delimiters.pairs.some(function(pair) {
      var start = joined.lastIndexOf(pair[0], before.length - 1);
      return start !== -1 && start + pair[0].length > before.length;
    }) || delimiters.pattern !== '' &&
      holdsMore(matchPatterns(after, delimiters, null, matchPatterns(before, delimiters)), matchPatterns(before + after, delimiters));
  }
  if (!(delimiters.pattern && before.length > delimiters.reach) && !forms(text)) {
    return text;
  }
  var unescapable = reUnescapable.exec(text);
  var start = unescapable ? unescapable[0].length : 0;
  var escaped = start < text.length ? escapeAt(text, start) : text;
  // Delimiters may end in what can't be escaped, or hold references themselves, so something has
  // to separate them
  return forms(escaped) || formsDelimiters(text, escaped, delimiters) ? '<!---->' + text : escaped;
}

// Decode an attribute value except for what may be part of template delimiters
function decodeAroundDelimiters(value, delimiters) {
  // Custom fragments without literal delimiters don't tell what they consist of
  if (delimiters.pattern) {
    return value;
  }
  var uid = uniqueId(value);
  var references = [];
  // The placeholders start and end so that they don't affect how references next to them are read
  var masked = value.replace(RE_REFERENCE, function(reference) {
    var char = decodeAttributeValue(reference);
    return delimiters.pairs.some(function(pair) {
      return pair[0].indexOf(char) !== -1;
    }) ? '<' + uid + (references.push(reference) - 1) + '>' : reference;
  });
  return escapeReferences(decodeAttributeValue(masked)).replace(/\r/g, '&#13;').replace(new RegExp('<' + uid + '([0-9]+)>', 'g'), function(match, index) {
    return references[+index];
  });
}

// Minifiers change how code is escaped, so it's compared with its escapes decoded
function toCharacter(code) {
  return String.fromCodePoint(code <= 0x10FFFF ? code : 0xFFFD);
}

function decodeEscapesCSS(text) {
  return text.indexOf('\\') === -1 ? text : text.replace(/\\(?:([0-9a-f]{1,6})\s?|(\n)|([\s\S]))/gi, function(match, code, lineBreak, char) {
    if (code) {
      return toCharacter(parseInt(code, 16));
    }
    return lineBreak ? '' : char;
  });
}

var escapesJS = { 0: '\0', b: '\b', f: '\f', n: '\n', r: '\r', t: '\t', v: '\v', '\n': '' };

function decodeEscapesJS(text) {
  return text.indexOf('\\') === -1 ? text : text.replace(/\\(?:x([0-9a-f]{2})|u([0-9a-f]{4})|u\{([0-9a-f]+)\}|([\s\S]))/gi, function(match, hex, unicode, codePoint, char) {
    if (!char) {
      return toCharacter(parseInt(hex || unicode || codePoint, 16));
    }
    return Object.prototype.hasOwnProperty.call(escapesJS, char) ? escapesJS[char] : char;
  });
}

// JavaScript with its escapes decoded and the strings it joins joined
function decodeCodeJS(text) {
  return decodeEscapesJS(text.replace(RE_JOINS_JS, ''));
}

// CSS with its escapes decoded, without the comments after them
function decodeCodeCSS(text) {
  return decodeEscapesCSS(text.replace(RE_ESCAPE_COMMENTS, '$1'));
}

// How often each opening delimiter is in CSS, where whitespace in template code may change
function countDelimiters(texts, delimiters) {
  var counts = Object.create(null);
  texts.forEach(function(text) {
    matchPatterns(text, delimiters, function() { return ''; }, counts);
    delimiters.pairs.forEach(function(pair) {
      var count = countOf(text, pair[0]);
      if (count) {
        counts[pair[0]] = (counts[pair[0]] || 0) + count;
      }
    });
  });
  return counts;
}

// Whether escaped template code is gone where the same code is live, so that it may be what was
// escaped: Counting live code alone doesn't tell when the minifier also removed some
function revealsEscaped(before, after, decodeCode, find) {
  var live = find(after, decodeCode);
  if (!hasKeys(live)) {
    return false;
  }
  var liveBefore = find(before, decodeCode);
  var all = find(after.map(decodeCode));
  var allBefore = find(before.map(decodeCode));
  return Object.keys(live).some(function(key) {
    var escapedBefore = (allBefore[key] || 0) - (liveBefore[key] || 0);
    return escapedBefore > Math.max(0, (all[key] || 0) - live[key]);
  });
}

// Have a code minifier return its input where its output would hold template code that its input
// only holds escaped (`\x7b\x7b`), across strings it joins (`"{" + "{a}}"`), or with what separates
// it removed (`{/**/{`); elsewhere, code may well hold the same characters (`[[1,2]]`,
// `@media print{#a{`), but nothing escaped
function guardCodeMinifier(minifyCode, isJS, options) {
  var delimiters = options.delimiters;
  function findCode(texts, decodeCode) {
    return isJS ? findTemplateCode(texts, delimiters, decodeCode) : countDelimiters(texts, delimiters);
  }
  function formsCode(source, output) {
    // Ordinary style sheets hold `*{`, and `{#` without its closing delimiter (`@media print{#a{`)
    var others = isJS ? delimiters : {
      pairs: delimiters.pairs.filter(function(pair) {
        return pair[0] !== '*{' && (pair[0] !== '{#' || output.indexOf('#}') !== -1);
      }),
      opener: delimiters.opener,
      pattern: delimiters.pattern
    };
    // Whitespace doesn't count, as in `[ [`
    if (formsDelimiters(source, output, others) &&
        formsDelimiters(source.replace(RE_SPACE_RUN, ''), output.replace(RE_SPACE_RUN, ''), others)) {
      return true;
    }
    return (isJS || source.indexOf('\\') !== -1) && revealsEscaped([source], [output], isJS ? decodeCodeJS : decodeCodeCSS, findCode);
  }
  return function(text) {
    var output = minifyCode.apply(this, arguments);
    if (typeof text !== 'string' || typeof output !== 'string' || output === text ||
        !delimiters.opener.test(output) && !delimiters.pattern) {
      return output;
    }
    if (formsCode(text, output)) {
      options.log('Keeping CSS or JavaScript as written, as minifying would turn escaped text into template code');
      return text;
    }
    return output;
  };
}

// Whether an escaped ampersand runs into a placeholder, for which a template may render the
// rest of a character reference (e.g. `&amp;<?= $a ?>`), so that it has to stay escaped
function holdsOpenReference(value, markers, toSource) {
  if (value.indexOf('&') === -1) {
    return false;
  }
  return markers.some(function(marker) {
    if (value.indexOf(marker) === -1) {
      return false;
    }
    var pattern = new RegExp('&(?:amp|#0*38|#x0*26);?#?[0-9a-z]*((?:\\t|<!--)' + marker + '[0-9]+(?:' + marker + '|-->))', 'gi');
    for (var match = pattern.exec(value); match; match = pattern.exec(value)) {
      // Placeholders include the whitespace around what they stand for
      if (!/^\s/.test(toSource(match[1]))) {
        return true;
      }
    }
    return false;
  });
}

// The special URL schemes (in whose URLs backslashes are slashes), with their default ports
var SPECIAL_URL_SCHEME_PORTS = {
  ftp: '21',
  file: '',
  http: '80',
  https: '443',
  ws: '80',
  wss: '443'
};

var RE_URL_SCHEME = /^([a-zA-Z][a-zA-Z0-9+.-]*):/;

function isSpecialURLScheme(scheme) {
  return Object.prototype.hasOwnProperty.call(SPECIAL_URL_SCHEME_PORTS, scheme);
}

function isURLSlash(char, special) {
  return char === '/' || special && char === '\\';
}

function isC0ControlOrSpace(code) {
  return code <= 32;
}

// The host of the authority at the start of `rest`, in a URL with `scheme`, as browsers read it
// (with its port, unless that's the default one)
function readURLHost(rest, scheme) {
  var special = isSpecialURLScheme(scheme);
  var host = rest.match(special ? /^[^/\\?#]*/ : /^[^/?#]*/)[0];
  if (scheme === 'file') {
    host = host.toLowerCase();
    return host === 'localhost' ? '' : host;
  }
  host = host.slice(host.lastIndexOf('@') + 1);
  var port = '';
  var colon = host.lastIndexOf(':');
  if (colon > host.lastIndexOf(']')) {
    port = host.slice(colon + 1);
    host = host.slice(0, colon);
    if (!/^[0-9]*$/.test(port)) {
      throw new Error('Invalid URL port: ' + port);
    }
    port = port && String(+port);
    if (special && port === SPECIAL_URL_SCHEME_PORTS[scheme]) {
      port = '';
    }
  }
  if (special) {
    if (!host) {
      throw new Error('Invalid URL host: ' + rest);
    }
    host = host.toLowerCase();
  }
  return port ? host + ':' + port : host;
}

// The scheme and host of `url` as browsers resolve it (as `new URL(url, base)` would) against
// `base` (as this returns it for an absolute URL), throwing where it doesn't resolve
function parseURLOrigin(url, base) {
  // Browsers drop the C0 controls and spaces around a URL, and the tabs and newlines in it
  url = url.replace(/[\t\n\r]/g, '');
  var start = 0;
  while (start < url.length && isC0ControlOrSpace(url.charCodeAt(start))) {
    start++;
  }
  url = url.slice(start, trailingRunStart(url, isC0ControlOrSpace));
  var match = RE_URL_SCHEME.exec(url);
  // Nothing resolves against a base with an opaque path (e.g. `javascript:...`), but a fragment
  if (!match && (!base || base.opaque && url.charAt(0) !== '#')) {
    throw new Error('Invalid URL: ' + url);
  }
  var scheme = match ? match[1].toLowerCase() : base.scheme;
  var rest = match ? url.slice(match[0].length) : url;
  var special = isSpecialURLScheme(scheme);
  var slashes = 0;
  while (slashes < rest.length && isURLSlash(rest.charAt(slashes), special)) {
    slashes++;
  }
  var host;
  if (scheme === 'file') {
    if (slashes > 1) {
      host = readURLHost(rest.slice(2), scheme);
    }
    else {
      host = base && base.scheme === 'file' ? base.host : '';
    }
  }
  else if (special && match && (!base || base.scheme !== scheme)) {
    // A special scheme other than that of the base is followed by the host, after any slashes
    host = readURLHost(rest.slice(slashes), scheme);
  }
  else if (slashes > 1) {
    host = readURLHost(rest.slice(special ? slashes : 2), scheme);
  }
  else {
    host = match && !special ? '' : base.host;
  }
  return {
    scheme: scheme,
    host: host,
    opaque: !special && rest.charAt(0) !== '/'
  };
}

// The scheme and host a browser ends up with for a URL in the markup
function resolveOrigin(url, site, ignoreWww) {
  var origin = parseURLOrigin(decode(url, { isAttributeValue: true }), site ? parseURLOrigin(String(site)) : null);
  return origin.scheme + '://' + (ignoreWww ? origin.host.replace(/^www\./, '') : origin.host);
}

function cleanAttributeValue(tag, attrName, attrValue, options, attrs) {
  if (isEventAttribute(attrName, options)) {
    attrValue = trimWhitespace(attrValue).replace(/^javascript:\s*/i, '');
    if (options.minifyJS === identity) {
      return attrValue;
    }
    // Browsers decode attribute values before running event-handler JS,
    // so decode first for the minifier to get valid JavaScript
    var code = !options.decodeEntities && attrValue.indexOf('&') !== -1 ? decode(attrValue, { isAttributeValue: true }) : attrValue;
    var result = options.minifyJS(code, true);
    // With `decodeEntities`, `normalizeAttr` escapes the value
    return options.decodeEntities ? result : escapeReferences(result);
  }
  else if (attrName === 'class') {
    attrValue = trimWhitespace(attrValue);
    if (options.sortClassName) {
      attrValue = options.sortClassName(attrValue);
    }
    else {
      attrValue = collapseWhitespaceAll(attrValue);
    }
    return attrValue;
  }
  else if (isUriTypeAttribute(attrName, tag)) {
    attrValue = trimWhitespace(attrValue);
    return isLinkType(tag, attrs, 'canonical') ? attrValue : options.minifyURLs(attrValue);
  }
  else if (isNumberTypeAttribute(attrName, tag)) {
    return trimWhitespace(attrValue);
  }
  else if (attrName === 'style') {
    attrValue = trimWhitespace(attrValue);
    if (attrValue) {
      if (/;$/.test(attrValue) && !/&#?[0-9a-zA-Z]+;$/.test(attrValue)) {
        attrValue = trimSpaceEnd(attrValue.slice(0, -1)) + ';';
      }
      if (options.minifyCSS === identity) {
        return attrValue;
      }
      // As with event handlers, minify what browsers read
      var css = !options.decodeEntities && attrValue.indexOf('&') !== -1 ? decode(attrValue, { isAttributeValue: true }) : attrValue;
      var minified = options.minifyCSS(css, 'inline');
      // Left alone (e.g. on a minification error), the value stays as written
      if (minified === css) {
        return attrValue;
      }
      // With `decodeEntities`, `normalizeAttr` escapes the value
      return options.decodeEntities ? minified : escapeReferences(minified);
    }
    return attrValue;
  }
  else if (isSrcset(attrName, tag)) {
    // https://html.spec.whatwg.org/multipage/embedded-content.html#attr-img-srcset
    attrValue = splitSrcset(trimWhitespace(attrValue)).map(function(candidate) {
      var url = candidate;
      var descriptor = '';
      var match = matchSrcsetDescriptor(candidate);
      if (match) {
        url = url.slice(0, -match[0].length);
        var num = +match[1].slice(0, -1);
        var suffix = match[1].slice(-1);
        if (num !== 1 || suffix !== 'x') {
          descriptor = ' ' + num + suffix;
        }
      }
      var minified = options.minifyURLs(url);
      // Browsers skip commas at the start of a candidate, so the rest would become the URL
      if (minified !== url && decode(String(minified), { isAttributeValue: true }).charAt(0) === ',') {
        minified = url;
      }
      return minified + descriptor;
    }).join(', ');
  }
  else if (isMetaViewport(tag, attrs) && attrName === 'content') {
    // Each run of digits is matched whole, with or without a fraction, as `[0-9]+\.[0-9]+`
    // tries every digit of a run that no fraction follows
    var viewport = attrValue.replace(/\s+/g, '').replace(/[0-9]+(?:\.[0-9]+)?/g, function(numString) {
      // "0.90000" -> "0.9"
      // "1.0" -> "1"
      // "1.0001" -> "1.0001" (unchanged)
      // "10" -> "10" (unchanged)
      return numString.indexOf('.') === -1 ? numString : (+numString).toString();
    });
    return formsDelimiters(attrValue, viewport, options.delimiters) ? attrValue : viewport;
  }
  else if (isContentSecurityPolicy(tag, attrs) && attrName.toLowerCase() === 'content') {
    return collapseWhitespaceAll(attrValue);
  }
  else if (options.customAttrCollapse && options.customAttrCollapse.test(attrName)) {
    var collapsed = attrValue.replace(/\n+|\r+|\s{2,}/g, '');
    return formsDelimiters(attrValue, collapsed, options.delimiters) ? attrValue : collapsed;
  }
  else if (tag === 'script' && attrName === 'type') {
    // Whitespace around each `;` goes (as with `/\s*;\s*/g`, which would try every position
    // of a whitespace run that no `;` follows)
    attrValue = trimWhitespace(attrValue.split(';').map(function(part, index, parts) {
      if (index > 0) {
        part = part.replace(/^\s+/, '');
      }
      return index < parts.length - 1 ? trimSpaceEnd(part) : part;
    }).join(';'));
  }
  else if (isMediaQuery(tag, attrs, attrName)) {
    attrValue = trimWhitespace(attrValue);
    return options.minifyCSS(attrValue, 'media');
  }
  return attrValue;
}

function isMetaViewport(tag, attrs) {
  if (tag !== 'meta') {
    return false;
  }
  for (var i = 0, len = attrs.length; i < len; i++) {
    if (attrs[i].name === 'name' && attrs[i].value === 'viewport') {
      return true;
    }
  }
}

function isContentSecurityPolicy(tag, attrs) {
  if (tag !== 'meta') {
    return false;
  }
  for (var i = 0, len = attrs.length; i < len; i++) {
    if (attrs[i].name.toLowerCase() === 'http-equiv' && attrs[i].value.toLowerCase() === 'content-security-policy') {
      return true;
    }
  }
}

function ignoreCSS(id) {
  return '/* clean-css ignore:start */' + id + '/* clean-css ignore:end */';
}

// Wrap CSS declarations for CleanCSS > 3.x
// See https://github.com/jakubpawlowicz/clean-css/issues/418
function wrapCSS(text, type) {
  switch (type) {
    case 'inline':
      return '*{' + text + '}';
    case 'media':
      return '@media ' + text + '{a{top:0}}';
    default:
      return text;
  }
}

function unwrapCSS(text, type) {
  var matches;
  switch (type) {
    case 'inline':
      matches = text.match(/^\*\{([\s\S]*)\}$/);
      break;
    case 'media':
      // The query ends at the first brace, without the whitespace before it (as with
      // `([\s\S]*?)\s*{`, which would try every position of a whitespace run in the query)
      matches = text.match(/^@media ([^{]*){[\s\S]*}$/);
      if (matches) {
        matches[1] = trimSpaceEnd(matches[1]);
      }
      break;
  }
  return matches ? matches[1] : text;
}

function cleanConditionalComment(comment, options) {
  return options.processConditionalComments ? comment.replace(/^(\[if\s[^\]]+]>)([\s\S]*?)(<!\[endif])$/, function(match, prefix, text, suffix) {
    return prefix + minify(text, options, true) + suffix;
  }) : comment;
}

// A tag name ends at whitespace, a slash, or the closing bracket, so `</scriptx>` names a
// different element and leaves the body running
var RE_SCRIPT_END = /<\/script(?=[\s/>])/i;
// The `<` of an end tag in CSS that ends the `style` element, or a fallback element around it,
// which only decoded escapes can have put there
var RE_STYLE_END = /<(?=\/(?:style|noscript|noframes|noembed)[\s/>])/i;
// The `<` of an end tag of `fallbackTags`, whose content is markup to the minifier but text to
// browsers, which end the element at that tag even within an attribute value or a script
var RE_FALLBACK_END = /<(?=\/(?:noscript|noframes|noembed)[\s/>])/gi;
var fallbackTags = createMapFromString('noembed,noframes,noscript');
// Text whose first `<` that browsers read as the start of a tag or the like leaves no attribute
// value or comment open, which would take in more than what is up to the next `>`
var RE_TAG_OPEN = /^(?:[^<]|<(?![a-z!/?]))*<(?=[a-z!/?])(?!!--)(?:[^=]|=\s*(?:"[^"]*"|'[^']*')|=(?!\s*["']))*$/i;

// Whether content would end the `script` or `style` element holding it (or, for `style`,
// a fallback element like `noscript` around it), or, by way of `<script` after an open
// `<!--`, keep a `script` element from ending at its end tag
// https://html.spec.whatwg.org/multipage/scripting.html#restrictions-for-contents-of-script-elements
function breaksRawText(content, tag) {
  if (tag !== 'script') {
    return content.search(RE_STYLE_END) !== -1;
  }
  if (content.search(RE_SCRIPT_END) !== -1) {
    return true;
  }
  var start = 0;
  while ((start = content.indexOf('<!--', start)) !== -1) {
    // The dashes of `<!--` may be those of `-->`, too (`<!-->`)
    var end = content.indexOf('-->', start + 2);
    if (/<script[\s/>]/i.test(end === -1 ? content.slice(start) : content.slice(start, end))) {
      return true;
    }
    if (end === -1) {
      return false;
    }
    start = end + 3;
  }
  return false;
}

// `insideFallback`: Whether an element around it, like `noscript`, ends at its end tag here, too;
// `toSource` puts back what placeholders stand for
function processScript(text, options, tag, currentAttrs, insideFallback, toSource) {
  for (var i = 0, len = currentAttrs.length; i < len; i++) {
    if (currentAttrs[i].name.toLowerCase() === 'type' &&
        options.processScripts.indexOf(currentAttrs[i].value) > -1) {
      // Minifying may decode what the template escapes for the element around it; placeholders
      // are put back, as what the markup holds is read with its own (with options of its own,
      // as minifying template code wraps the minifiers)
      var minified = minify(toSource ? toSource(text) : text, Object.create(options));
      return breaksRawText(minified, tag) || insideFallback && minified.search(RE_FALLBACK_END) !== -1 ? text : minified;
    }
  }
  return text;
}

// Tag omission rules from https://html.spec.whatwg.org/multipage/syntax.html#optional-tags
// with the following deviations:
// - retain <body> if followed by <noscript>
// - </rb>, </rt>, </rtc>, </rp> & </tfoot> follow https://www.w3.org/TR/html5/syntax.html#optional-tags
// - retain all tags which are adjacent to non-standard HTML tags
var optionalStartTags = createMapFromString('html,head,body,colgroup,tbody');
var optionalEndTags = createMapFromString('html,head,body,li,dt,dd,p,rb,rt,rtc,rp,optgroup,option,colgroup,caption,thead,tbody,tfoot,tr,td,th');
var headerTags = createMapFromString('meta,link,script,style,template,noscript');
var descriptionTags = createMapFromString('dt,dd');
var pBlockTags = createMapFromString('address,article,aside,blockquote,details,div,dl,fieldset,figcaption,figure,footer,form,h1,h2,h3,h4,h5,h6,header,hgroup,hr,main,menu,nav,ol,p,pre,section,table,ul');
var pInlineTags = createMapFromString('a,audio,del,ins,map,noscript,video');
var rubyTags = createMapFromString('rb,rt,rtc,rp');
var rtcTag = createMapFromString('rb,rtc,rp');
var optionTag = createMapFromString('option,optgroup');
var tableContentTags = createMapFromString('tbody,tfoot');
var tableSectionTags = createMapFromString('thead,tbody,tfoot');
var cellTags = createMapFromString('td,th');
var topLevelTags = createMapFromString('html,head,body');
var compactTags = createMapFromString('html,body');
var looseTags = createMapFromString('head,colgroup,caption');
var trailingTags = createMapFromString('dt,thead');
var htmlTags = createMapFromString('a,abbr,acronym,address,applet,area,article,aside,audio,b,base,basefont,bdi,bdo,bgsound,big,blink,blockquote,body,br,button,canvas,caption,center,cite,code,col,colgroup,command,content,data,datalist,dd,del,details,dfn,dialog,dir,div,dl,dt,element,em,embed,fieldset,figcaption,figure,font,footer,form,frame,frameset,h1,h2,h3,h4,h5,h6,head,header,hgroup,hr,html,i,iframe,image,img,input,ins,isindex,kbd,keygen,label,legend,li,link,listing,main,map,mark,marquee,menu,menuitem,meta,meter,multicol,nav,nobr,noembed,noframes,noscript,object,ol,optgroup,option,output,p,param,picture,plaintext,pre,progress,q,rb,rp,rt,rtc,ruby,s,samp,script,section,select,shadow,small,source,spacer,span,strike,strong,style,sub,summary,sup,table,tbody,td,template,textarea,tfoot,th,thead,time,title,tr,track,tt,u,ul,var,video,wbr,xmp');

function canRemoveParentTag(optionalStartTag, tag) {
  switch (optionalStartTag) {
    case 'html':
    case 'head':
      return true;
    case 'body':
      return !headerTags(tag);
    case 'colgroup':
      return tag === 'col';
    case 'tbody':
      return tag === 'tr';
  }
  return false;
}

function isStartTagMandatory(optionalEndTag, tag) {
  switch (tag) {
    case 'colgroup':
      return optionalEndTag === 'colgroup';
    case 'tbody':
      return tableSectionTags(optionalEndTag);
  }
  return false;
}

function canRemovePrecedingTag(optionalEndTag, tag) {
  switch (optionalEndTag) {
    case 'html':
    case 'head':
    case 'body':
    case 'colgroup':
    case 'caption':
      return true;
    case 'li':
    case 'optgroup':
    case 'tr':
      return tag === optionalEndTag;
    case 'dt':
    case 'dd':
      return descriptionTags(tag);
    case 'p':
      return pBlockTags(tag);
    case 'rb':
    case 'rt':
    case 'rp':
      return rubyTags(tag);
    case 'rtc':
      return rtcTag(tag);
    case 'option':
      return optionTag(tag);
    case 'thead':
    case 'tbody':
      return tableContentTags(tag);
    case 'tfoot':
      return tag === 'tbody';
    case 'td':
    case 'th':
      return cellTags(tag);
  }
  return false;
}

var reEmptyAttribute = new RegExp(
  '^(?:class|id|style|title|lang|dir|on(?:focus|blur|change|click|dblclick|mouse(' +
    '?:down|up|over|move|out)|key(?:press|down|up)))$');

function canDeleteEmptyAttribute(tag, attrName, attrValue, options) {
  var isValueEmpty = !attrValue || /^\s*$/.test(attrValue);
  if (!isValueEmpty) {
    return false;
  }
  if (typeof options.removeEmptyAttributes === 'function') {
    return options.removeEmptyAttributes(attrName, tag);
  }
  return tag === 'input' && attrName === 'value' || reEmptyAttribute.test(attrName);
}

function hasAttrName(name, attrs) {
  for (var i = attrs.length - 1; i >= 0; i--) {
    if (attrs[i].name === name) {
      return true;
    }
  }
  return false;
}

function canRemoveElement(tag, attrs) {
  switch (tag) {
    case 'textarea':
      return false;
    case 'audio':
    case 'script':
    case 'video':
      if (hasAttrName('src', attrs)) {
        return false;
      }
      break;
    case 'iframe':
      if (hasAttrName('src', attrs) || hasAttrName('srcdoc', attrs)) {
        return false;
      }
      break;
    case 'object':
      if (hasAttrName('data', attrs)) {
        return false;
      }
      break;
    case 'applet':
      if (hasAttrName('code', attrs)) {
        return false;
      }
      break;
  }
  return true;
}

function canCollapseWhitespace(tag) {
  return !/^(?:script|style|pre|textarea)$/.test(tag);
}

function canTrimWhitespace(tag) {
  return !/^(?:pre|textarea)$/.test(tag);
}

// Decoding references or CSS and JavaScript escapes may have written the end tag of a `noscript`
// element around this one. One in the source is escaped, too, as what is decoded after it, here
// or in later attributes, would be markup.
function escapeFallbackEnd(attrValue) {
  return typeof attrValue === 'string' && attrValue.indexOf('</') !== -1 ? attrValue.replace(RE_FALLBACK_END, '&lt;') : attrValue;
}

// Whether a value is minified as browsers read it, with its character references decoded
function minifiesDecodedValue(attrName, options) {
  return isEventAttribute(attrName, options) ?
    options.minifyJS !== identity :
    attrName === 'style' && options.minifyCSS !== identity;
}

function normalizeAttr(attr, attrs, tag, options, markers, toSource) {
  var attrName = options.name(attr.name),
      attrValue = attr.value;

  // What a template may complete into a character reference stays escaped
  if (attrValue && markers && markers.length) {
    var minifiesDecoded = minifiesDecodedValue(attrName, options);
    if ((minifiesDecoded || options.decodeEntities) && holdsOpenReference(attrValue, markers, toSource)) {
      if (minifiesDecoded) {
        return {
          attr: attr,
          name: attrName,
          value: escapeFallbackEnd(attrValue)
        };
      }
      options = Object.create(options);
      options.decodeEntities = false;
    }
  }

  var decoded = attrValue && attrValue.indexOf('&') !== -1 && (options.decodeEntities || minifiesDecodedValue(attrName, options)) ?
    decodeAttributeValue(attrValue) :
    null;
  var normalized = normalizeAttrValue(attr, attrs, tag, options, attrName, options.decodeEntities && decoded !== null ? decoded : attrValue);
  // Decoding may write template delimiters, which then are to be escaped again
  if (decoded === null || !normalized || !normalized.value || typeof normalized.value !== 'string' ||
      !formsDelimiters(attrValue, decoded, options.delimiters)) {
    return normalized;
  }
  var escaped = escapeDelimiters(attrValue, normalized.value, options.delimiters, decodeAttributeValue);
  if (escaped === null) {
    // Code stays as written, other values are decoded but for what may be part of delimiters
    escaped = (minifiesDecodedValue(attrName, options) ? attrValue : decodeAroundDelimiters(attrValue, options.delimiters)).replace(RE_FALLBACK_END, '&lt;');
  }
  normalized.value = escaped;
  return normalized;
}

function normalizeAttrValue(attr, attrs, tag, options, attrName, attrValue) {
  if (options.removeRedundantAttributes &&
    isAttributeRedundant(tag, attrName, attrValue, attrs) ||
    options.removeScriptTypeAttributes && tag === 'script' &&
    attrName === 'type' && isScriptTypeAttribute(attrValue) && !keepScriptTypeAttribute(attrValue) ||
    options.removeStyleLinkTypeAttributes && (tag === 'style' || tag === 'link') &&
    attrName === 'type' && isStyleLinkTypeAttribute(attrValue)) {
    return;
  }

  if (attrValue) {
    attrValue = cleanAttributeValue(tag, attrName, attrValue, options, attrs);
  }

  if (options.removeEmptyAttributes &&
      canDeleteEmptyAttribute(tag, attrName, attrValue, options)) {
    return;
  }

  if (options.decodeEntities && attrValue) {
    attrValue = escapeReferences(attrValue);
  }

  attrValue = escapeFallbackEnd(attrValue);

  return {
    attr: attr,
    name: attrName,
    value: attrValue
  };
}

// `toSource` puts back what placeholders stand for
function buildAttr(normalized, hasUnarySlash, options, isLast, uidAttr, toSource) {
  var attrName = normalized.name,
      attrValue = normalized.value,
      attr = normalized.attr,
      attrQuote = attr.quote,
      attrFragment,
      emittedAttrValue;

  if (typeof attrValue !== 'undefined' && (!options.removeAttributeQuotes ||
      ~attrValue.indexOf(uidAttr) || !canRemoveAttributeQuotes(attrValue))) {
    if (!options.preventAttributesEscaping) {
      if (typeof options.quoteCharacter === 'undefined') {
        var apos = (attrValue.match(/'/g) || []).length;
        var quot = (attrValue.match(/"/g) || []).length;
        attrQuote = apos < quot ? '\'' : '"';
      }
      else {
        attrQuote = options.quoteCharacter === '\'' ? '\'' : '"';
      }
      // What a placeholder stands for isn't escaped, so it can't move into quotes it holds
      if (attr.quote && attrQuote !== attr.quote && toSource) {
        var source = toSource(attrValue);
        if (source !== attrValue && source.indexOf(attrQuote) !== -1) {
          attrQuote = attr.quote;
        }
      }
      if (attrQuote === '"') {
        attrValue = attrValue.replace(/"/g, '&#34;');
      }
      else {
        attrValue = attrValue.replace(/'/g, '&#39;');
      }
    }
    emittedAttrValue = attrQuote + attrValue + attrQuote;
    if (!isLast && !options.removeTagWhitespace) {
      emittedAttrValue += ' ';
    }
  }
  // make sure trailing slash is not interpreted as HTML self-closing tag
  else if (isLast && !hasUnarySlash && !/\/$/.test(attrValue)) {
    emittedAttrValue = attrValue;
  }
  else {
    emittedAttrValue = attrValue + ' ';
  }

  if (typeof attrValue === 'undefined' || options.collapseBooleanAttributes &&
      isBooleanAttribute(attrName.toLowerCase(), attrValue.toLowerCase())) {
    attrFragment = attrName;
    if (!isLast) {
      attrFragment += ' ';
    }
  }
  else {
    attrFragment = attrName + attr.customAssign + emittedAttrValue;
  }

  return attr.customOpen + attrFragment + attr.customClose;
}

function identity(value) {
  return value;
}

// What `.` doesn't match
function isLineTerminator(char) {
  return char === '\n' || char === '\r' || char === '\u2028' || char === '\u2029';
}

// Where the whitespace from `index` on ends
function skipSpace(text, index) {
  while (index < text.length && RE_SPACE_CHAR.test(text.charAt(index))) {
    index++;
  }
  return index;
}

// Reads the URL of a `url()` in CSS from `start` on, up to the first `quote` (if any) that
// whitespace and a `)` follow; a backslash escapes the character after it, which then doesn't end
// the URL, and the URL doesn't reach past the end of the line. Returns where the URL and the
// `url()` end, or, with `end` -1, where the read failed.
function readURL(text, start, quote) {
  var index = start;
  while (index < text.length) {
    var char = text.charAt(index);
    if (char === '\\') {
      if (index + 1 === text.length || isLineTerminator(text.charAt(index + 1))) {
        break;
      }
      index += 2;
    }
    else if (quote) {
      if (isLineTerminator(char)) {
        break;
      }
      if (char === quote) {
        var quoteEnd = skipSpace(text, index + 1);
        if (text.charAt(quoteEnd) === ')') {
          return { end: index, close: quoteEnd + 1 };
        }
      }
      index++;
    }
    else if (char === ')') {
      return { end: index, close: index + 1 };
    }
    else if (RE_SPACE_CHAR.test(char)) {
      var spaceEnd = skipSpace(text, index);
      if (text.charAt(spaceEnd) === ')') {
        return { end: index, close: spaceEnd + 1 };
      }
      // Otherwise the URL takes in the whitespace, up to a line terminator
      while (index < spaceEnd && !isLineTerminator(text.charAt(index))) {
        index++;
      }
      if (index < spaceEnd) {
        break;
      }
    }
    else {
      index++;
    }
  }
  return { end: -1, failedAt: index };
}

// Removes the `-->` on a last line of its own that hid a script from old browsers, from the line
// break before it on (as `code.replace(/\n\s*-->\s*$/, '')`, which would try every line break of
// a run that no `-->` follows)
function removeCommentEnd(code) {
  var trimmed = trimSpaceEnd(code);
  if (trimmed.slice(-3) !== '-->') {
    return code;
  }
  var rest = trimmed.slice(0, -3);
  var lineBreak = rest.indexOf('\n', trimSpaceEnd(rest).length);
  return lineBreak === -1 ? code : code.slice(0, lineBreak);
}

// Replaces each `url()` in CSS as `text.replace(/(url\s*\(\s*)("|'|)((?:\\.|[^\\\n\r\u2028\u2029])*?)\2(\s*\))/ig, replacer)`
// would. That pattern searches the rest of the line again for every `url(` on it that nothing
// closes, which takes quadratic time, while a read here that failed for a quote (or none) at a
// position makes any later read for it up to there fail alike: It would go the same way from there.
function replaceURLs(text, replacer) {
  var reStart = /url\s*\(\s*/ig;
  var failedAt = { '': -1, '"': -1, '\'': -1 };
  var result = '';
  var last = 0;
  for (var match = reStart.exec(text); match; match = reStart.exec(text)) {
    var urlStart = reStart.lastIndex;
    var quote = text.charAt(urlStart);
    var url = null;
    if ((quote === '"' || quote === '\'') && failedAt[quote] < urlStart + 1) {
      url = readURL(text, urlStart + 1, quote);
      url.start = urlStart + 1;
    }
    if (!url || url.end === -1) {
      if (url) {
        failedAt[quote] = url.failedAt;
      }
      quote = '';
      url = failedAt[''] < urlStart ? readURL(text, urlStart, '') : null;
      if (url) {
        url.start = urlStart;
        if (url.end === -1) {
          failedAt[''] = url.failedAt;
          url = null;
        }
      }
    }
    if (url) {
      result += text.slice(last, match.index) + replacer(
        text.slice(match.index, url.close),
        text.slice(match.index, urlStart),
        quote,
        text.slice(url.start, url.end),
        text.slice(url.end + quote.length, url.close)
      );
      last = url.close;
      reStart.lastIndex = last;
    }
  }
  return result + text.slice(last);
}

function processOptions(values) {
  var options = {
    name: function(name) {
      return name.toLowerCase();
    },
    canCollapseWhitespace: canCollapseWhitespace,
    canTrimWhitespace: canTrimWhitespace,
    html5: true,
    ignoreCustomComments: [
      /^!/,
      /^\s*#/
    ],
    ignoreCustomFragments: [
      /<%[\s\S]*?%>/,
      /<\?[\s\S]*?\?>/
    ],
    includeAutoGeneratedTags: true,
    log: identity,
    minifyCSS: identity,
    minifyJS: identity,
    minifyURLs: identity
  };
  // The built-in URL minifier, if enabled
  var relateURLs;
  Object.keys(values).forEach(function(key) {
    var value = values[key];
    if (key === 'caseSensitive') {
      if (value) {
        options.name = identity;
      }
    }
    else if (key === 'log') {
      if (typeof value === 'function') {
        options.log = value;
      }
    }
    else if (key === 'minifyCSS' && typeof value !== 'function') {
      if (!value) {
        return;
      }
      if (typeof value !== 'object') {
        value = {};
      }
      options.minifyCSS = function(text, type) {
        // A backslash escapes the character after it, which then doesn't end the URL
        text = replaceURLs(text, function(match, prefix, quote, url, suffix) {
          // The built-in URL minifier would read CSS escapes as slashes
          if (options.minifyURLs === relateURLs && url.indexOf('\\') !== -1) {
            return match;
          }
          return prefix + quote + options.minifyURLs(url) + quote + suffix;
        });
        var cleanCssOutput = new CleanCSS(value).minify(wrapCSS(text, type));
        if (cleanCssOutput.errors.length > 0) {
          cleanCssOutput.errors.forEach(options.log);
          return text;
        }
        return unwrapCSS(cleanCssOutput.styles, type);
      };
    }
    else if (key === 'minifyJS' && typeof value !== 'function') {
      if (!value) {
        return;
      }
      if (typeof value !== 'object') {
        value = {};
      }
      (value.parse || (value.parse = {})).bare_returns = false;
      options.minifyJS = function(text, inline) {
        var start = text.match(/^\s*<!--.*/);
        var code = start ? removeCommentEnd(text.slice(start[0].length)) : text;
        value.parse.bare_returns = inline;
        var result = Terser.minify(code, value);
        if (result.error) {
          options.log(result.error);
          return text;
        }
        return result.code.replace(/;$/, '');
      };
    }
    else if (key === 'minifyURLs' && typeof value !== 'function') {
      if (!value) {
        return;
      }
      if (typeof value === 'string') {
        value = { site: value };
      }
      else if (typeof value !== 'object') {
        value = {};
      }
      options.minifyURLs = relateURLs = function(text) {
        try {
          var url = RelateUrl.relate(text, value);
          // A shortened URL can mean something else on its own, such as `javascript:...` or `//host`
          var isSafe = resolveOrigin(url, value.site, value.ignore_www) === resolveOrigin(text, value.site, value.ignore_www);
          // The URL parser drops what may separate template delimiters, like line breaks and tabs
          return isSafe && !formsTemplateCode(text, url, options.delimiters) ? url : text;
        }
        catch (err) {
          options.log(err);
          return text;
        }
      };
    }
    else {
      options[key] = value;
    }
  });
  options.delimiters = createDelimiters(options.ignoreCustomFragments);
  if (options.minifyCSS !== identity) {
    options.minifyCSS = guardCodeMinifier(options.minifyCSS, false, options);
  }
  if (options.minifyJS !== identity) {
    options.minifyJS = guardCodeMinifier(options.minifyJS, true, options);
  }
  return options;
}

// Replaces what the global `pattern` matches in `str`, with the whitespace before it, as a
// leading `(\s*)` on `pattern` would (`replacer` gets that whitespace after the match, then the
// groups); walking back from a match finds it, where such a `(\s*)` would try every position of
// a whitespace run that no match follows
function replaceWithSpaceBefore(str, pattern, replacer) {
  var result = '';
  var last = 0;
  pattern.lastIndex = 0;
  for (var match = pattern.exec(str); match; match = pattern.exec(str)) {
    var start = match.index;
    while (start > last && RE_SPACE_CHAR.test(str.charAt(start - 1))) {
      start--;
    }
    var prefix = str.slice(start, match.index);
    result += str.slice(last, start) + replacer.apply(null, [prefix + match[0], prefix].concat(match.slice(1)));
    last = pattern.lastIndex;
    if (!match[0]) {
      pattern.lastIndex++;
    }
  }
  return result + str.slice(last);
}

function uniqueId(value) {
  var id;
  do {
    id = Math.random().toString(36).replace(/^0\.[0-9]*/, '');
  } while (~value.indexOf(id));
  return id;
}

var specialContentTags = createMapFromString('script,style');

function createSortFns(value, options, uidIgnore, uidAttr) {
  var attrChains = options.sortAttributes && Object.create(null);
  var classChain = options.sortClassName && new TokenChain();

  function attrNames(attrs) {
    return attrs.map(function(attr) {
      return options.name(attr.name);
    });
  }

  function shouldSkipUID(token, uid) {
    return !uid || token.indexOf(uid) === -1;
  }

  function shouldSkipUIDs(token) {
    return shouldSkipUID(token, uidIgnore) && shouldSkipUID(token, uidAttr);
  }

  function scan(input) {
    var currentTag, currentType;
    new HTMLParser(input, {
      start: function(tag, attrs) {
        if (attrChains) {
          if (!attrChains[tag]) {
            attrChains[tag] = new TokenChain();
          }
          attrChains[tag].add(attrNames(attrs).filter(shouldSkipUIDs));
        }
        for (var i = 0, len = attrs.length; i < len; i++) {
          var attr = attrs[i];
          if (classChain && attr.value && options.name(attr.name) === 'class') {
            classChain.add(trimWhitespace(attr.value).split(/[ \t\n\f\r]+/).filter(shouldSkipUIDs));
          }
          else if (options.processScripts && attr.name.toLowerCase() === 'type') {
            currentTag = tag;
            currentType = attr.value;
          }
        }
      },
      end: function() {
        currentTag = '';
      },
      chars: function(text) {
        if (options.processScripts && specialContentTags(currentTag) &&
            options.processScripts.indexOf(currentType) > -1) {
          scan(text);
        }
      }
    });
  }

  var log = options.log;
  options.log = identity;
  options.sortAttributes = false;
  options.sortClassName = false;
  scan(minify(value, options));
  options.log = log;
  if (attrChains) {
    var attrSorters = Object.create(null);
    for (var tag in attrChains) {
      attrSorters[tag] = attrChains[tag].createSorter();
    }
    options.sortAttributes = function(tag, attrs) {
      var sorter = attrSorters[tag];
      if (sorter) {
        var attrMap = Object.create(null);
        var names = attrNames(attrs);
        names.forEach(function(name, index) {
          (attrMap[name] || (attrMap[name] = [])).push(attrs[index]);
        });
        sorter.sort(names).forEach(function(name, index) {
          attrs[index] = attrMap[name].shift();
        });
      }
    };
  }
  if (classChain) {
    var sorter = classChain.createSorter();
    options.sortClassName = function(value) {
      return sorter.sort(value.split(/[ \n\f\r]+/)).join(' ');
    };
  }
}

function minify(value, options, partialMarkup) {
  if (options.collapseWhitespace) {
    value = collapseWhitespace(value, options, true, true);
  }

  var buffer = [],
      charsPrevTag,
      currentChars = '',
      hasChars,
      currentTag = '',
      currentAttrs = [],
      stackNoTrimWhitespace = [],
      stackNoCollapseWhitespace = [],
      optionalStartTag = '',
      optionalEndTag = '',
      ignoredMarkupChunks = [],
      ignoredCustomMarkupChunks = [],
      uidIgnore,
      uidAttr,
      uidPattern,
      // Where the last walk of `trimTrailingWhitespace` began and the entry it stopped at, with the
      // last end tag it passed: What lies between, end tags and emptied text, a later walk that
      // gets there passes over alike, until an entry up to there changes (each walk passing over
      // all end tags before it would take quadratic time on deeply nested markup)
      trimFrom = -1,
      trimStop = -1,
      trimRunEndTag = null,
      // How many elements are open whose end tag, in a script, ends them (see `RE_FALLBACK_END`),
      // in all and by name
      fallbackDepth = 0,
      fallbackCounts = Object.create(null),
      // Under `continueOnParseError`, the first text entry that may hold a `<` kept as text
      // without a `>` after it, for `escapeOpenLt`
      openLtIndex = -1,
      openLtChecked = false,
      // Whether a node was removed since the last output
      removed = false,
      // Which entries of `buffer` belong to start tags (whose attributes don't start with `<`)
      tagEntries = [];

  // temporarily replace ignored chunks with comments,
  // so that we don't have to worry what's there.
  // for all we care there might be
  // completely-horribly-broken-alien-non-html-emoj-cthulhu-filled content
  value = value.replace(/<!-- htmlmin:ignore -->([\s\S]*?)<!-- htmlmin:ignore -->/g, function(match, group1) {
    if (!uidIgnore) {
      uidIgnore = uniqueId(value);
      var pattern = new RegExp('^' + uidIgnore + '([0-9]+)$');
      if (options.ignoreCustomComments) {
        options.ignoreCustomComments = options.ignoreCustomComments.slice();
      }
      else {
        options.ignoreCustomComments = [];
      }
      options.ignoreCustomComments.push(pattern);
    }
    var token = '<!--' + uidIgnore + ignoredMarkupChunks.length + '-->';
    ignoredMarkupChunks.push(group1);
    return token;
  });

  var customFragments = options.ignoreCustomFragments.map(function(re) {
    return re.source;
  });
  if (customFragments.length) {
    // The whitespace before a fragment goes with it (see `replaceWithSpaceBefore`)
    var reCustomIgnore = new RegExp('(?:' + customFragments.join('|') + ')+\\s*', 'g');
    // temporarily replace custom ignored fragments with unique attributes
    value = replaceWithSpaceBefore(value, reCustomIgnore, function(match) {
      if (!uidAttr) {
        uidAttr = uniqueId(value);
        // Placeholders, with the whitespace after them (and before them, see `replaceWithSpaceBefore`)
        uidPattern = new RegExp(uidAttr + '([0-9]+)' + uidAttr + '(\\s*)', 'g');
        // Unless enabled, `minifyCSS` stays `identity` for `style` attributes to be left as written
        if (options.minifyCSS && options.minifyCSS !== identity) {
          options.minifyCSS = (function(fn) {
            return function(text, type) {
              text = replaceWithSpaceBefore(text, uidPattern, function(match, prefix, index) {
                var chunks = ignoredCustomMarkupChunks[+index];
                return chunks[1] + uidAttr + index + uidAttr + chunks[2];
              });
              var ids = [];
              new CleanCSS().minify(wrapCSS(text, type)).warnings.forEach(function(warning) {
                var match = uidPattern.exec(warning);
                if (match) {
                  var id = uidAttr + match[1] + uidAttr;
                  text = text.replace(id, ignoreCSS(id));
                  ids.push(id);
                }
              });
              text = fn(text, type);
              ids.forEach(function(id) {
                text = text.replace(ignoreCSS(id), id);
              });
              return text;
            };
          })(options.minifyCSS);
        }
        // Unless enabled, `minifyJS` stays `identity` for event handlers to be left as written
        if (options.minifyJS && options.minifyJS !== identity) {
          options.minifyJS = (function(fn) {
            return function(text, type) {
              return fn(replaceWithSpaceBefore(text, uidPattern, function(match, prefix, index) {
                var chunks = ignoredCustomMarkupChunks[+index];
                return chunks[1] + uidAttr + index + uidAttr + chunks[2];
              }), type);
            };
          })(options.minifyJS);
        }
      }
      var token = uidAttr + ignoredCustomMarkupChunks.length + uidAttr;
      // The fragment, with the whitespace before and after it (as `/^(\s*)[\s\S]*?(\s*)$/`
      // matches it, which would try every position of whitespace runs within it)
      var leading = /^\s*/.exec(match)[0];
      var rest = match.slice(leading.length);
      ignoredCustomMarkupChunks.push([match, leading, rest.slice(trimSpaceEnd(rest).length)]);
      return '\t' + token + '\t';
    });
  }

  if (options.sortAttributes && typeof options.sortAttributes !== 'function' ||
      options.sortClassName && typeof options.sortClassName !== 'function') {
    createSortFns(value, options, uidIgnore, uidAttr);
  }

  function _canCollapseWhitespace(tag, attrs) {
    return options.canCollapseWhitespace(tag, attrs, canCollapseWhitespace);
  }

  function _canTrimWhitespace(tag, attrs) {
    return options.canTrimWhitespace(tag, attrs, canTrimWhitespace);
  }

  function truncateBuffer(length) {
    buffer.length = Math.max(0, length);
    tagEntries.length = Math.min(tagEntries.length, buffer.length);
    bufferChanged(buffer.length);
    if (buffer.length <= openLtIndex) {
      openLtIndex = -1;
    }
    removed = true;
  }

  function removeStartTag() {
    var index = buffer.length - 1;
    while (index > 0 && !/^<[^/!]/.test(buffer[index])) {
      index--;
    }
    truncateBuffer(index);
  }

  function removeEndTag() {
    var index = buffer.length - 1;
    while (index > 0 && !/^<\//.test(buffer[index])) {
      index--;
    }
    truncateBuffer(index);
  }

  // Where a node was removed after a `<` kept as text, `next` moves up to it and would make it a
  // tag (`<<!---->img>`), or become part of one, so such a `<` is written as a reference
  // (browsers read what was removed as the end of the tag, and `next` as text)
  function escapeOpenLt(next) {
    if (openLtIndex === -1) {
      return;
    }
    // A tag or comment may be removed yet, so for text after it, the `<` still counts; for
    // another one right after it, there is nothing new to check
    var isMarkup = next.length > 1 && next.charAt(0) === '<';
    if (isMarkup && openLtChecked) {
      return;
    }
    var index = buffer.length - 1;
    var text = '';
    for (; index >= openLtIndex; index--) {
      var end = buffer[index].lastIndexOf('>') + 1;
      text = buffer[index].slice(end) + text;
      if (end) {
        break;
      }
    }
    if (RE_TAG_OPEN.test(text + next.charAt(0))) {
      for (var i = Math.max(index, openLtIndex); i < buffer.length; i++) {
        var entry = buffer[i];
        var entryEnd = entry.lastIndexOf('>') + 1;
        if (entry.indexOf('<', entryEnd) !== -1) {
          buffer[i] = entry.slice(0, entryEnd) + entry.slice(entryEnd).replace(/</g, '&lt;');
          bufferChanged(i);
        }
      }
    }
    else if (isMarkup) {
      openLtChecked = true;
      return;
    }
    openLtIndex = -1;
  }

  function bufferPush(entry, isText) {
    if (entry && options.continueOnParseError) {
      if (removed) {
        escapeOpenLt(entry);
      }
      if (isText) {
        openLtChecked = false;
        if (openLtIndex === -1 && entry.lastIndexOf('<') > entry.lastIndexOf('>')) {
          openLtIndex = buffer.length;
        }
      }
      removed = false;
    }
    buffer.push(entry);
  }

  function openFallback(tag) {
    if (fallbackTags(tag)) {
      fallbackDepth++;
      fallbackCounts[tag] = (fallbackCounts[tag] || 0) + 1;
    }
  }

  function closeFallback(tag) {
    // An end tag that partial markup keeps may close none of them
    if (fallbackDepth && fallbackCounts[tag]) {
      fallbackDepth--;
      fallbackCounts[tag]--;
    }
  }

  // Whether what minifying wrote for content holds an end tag that would end a `noscript` element
  // or the like around it (as minifying decodes escapes)
  function writesFallbackEnd(minified) {
    return fallbackDepth > 0 && typeof minified === 'string' && minified.search(RE_FALLBACK_END) !== -1;
  }

  // what custom fragment and `htmlmin:ignore` placeholders hold
  var markers = [uidAttr, uidIgnore].filter(Boolean);

  // Character references and placeholders, which escaping would break, and characters numeric
  // references don't stand for (`&#128;` is the euro sign)
  var reUnescapable = new RegExp('^(?:&#?\\w+;?|[\\x80-\\x9f]' + (uidAttr ? '|\\s*' + uidAttr + '[0-9]+' + uidAttr + '\\t?' : '') + ')+');

  // The end of the text written last, back to the markup before it
  function getTextBefore(length) {
    var text = '';
    for (var i = buffer.length - 1; i >= 0 && text.length < length; i--) {
      var entry = buffer[i];
      if (tagEntries[i] || entry.charAt(0) === '<' && entry.charAt(entry.length - 1) === '>') {
        break;
      }
      text = entry + text;
    }
    return text.slice(-length);
  }

  // put back what placeholders stand for
  function toSource(str) {
    if (uidPattern) {
      str = replaceWithSpaceBefore(str, uidPattern, function(match, prefix, index) {
        return ignoredCustomMarkupChunks[+index][0];
      });
    }
    if (uidIgnore) {
      str = str.replace(new RegExp('<!--' + uidIgnore + '([0-9]+)-->', 'g'), function(match, index) {
        return ignoredMarkupChunks[+index];
      });
    }
    return str;
  }

  var reFragmentPlaceholder = uidAttr && new RegExp('\\t?' + uidAttr + '([0-9]+)' + uidAttr + '\\t?', 'g');
  var reIgnorePlaceholder = uidIgnore && new RegExp('<!--' + uidIgnore + '([0-9]+)-->', 'g');

  // put back what placeholders stand for as written, `htmlmin:ignore` blocks with the comments
  // around them (which the output, like `toSource`, leaves out), for markup to be read as browsers
  // read it
  function toWritten(str) {
    if (reFragmentPlaceholder && str.indexOf(uidAttr) !== -1) {
      str = str.replace(reFragmentPlaceholder, function(match, index) {
        var chunks = ignoredCustomMarkupChunks[+index];
        return chunks ? chunks[0] : match;
      });
    }
    if (reIgnorePlaceholder && str.indexOf(uidIgnore) !== -1) {
      str = str.replace(reIgnorePlaceholder, function(match, index) {
        var chunk = ignoredMarkupChunks[+index];
        return typeof chunk === 'string' ? '<!-- htmlmin:ignore -->' + chunk + '<!-- htmlmin:ignore -->' : match;
      });
    }
    return str;
  }

  // An entry of `buffer` up to `index` changed, which a walk passed over (see `trimFrom`)
  function bufferChanged(index) {
    if (index <= trimFrom) {
      trimFrom = -1;
    }
  }

  // look for trailing whitespaces, bypass any inline tags
  function trimTrailingWhitespace(index, nextTag) {
    var from = index;
    var endTag = null;
    for (; index >= 0 && _canTrimWhitespace(endTag); index--) {
      if (index === trimFrom && trimStop < trimFrom) {
        // On to where the last walk stopped, past what it passed over
        index = trimStop;
        if (trimRunEndTag !== null) {
          endTag = trimRunEndTag;
        }
        if (index < 0 || !_canTrimWhitespace(endTag)) {
          break;
        }
      }
      var str = buffer[index];
      var match = str.match(/^<\/([\w:-]+)>$/);
      if (match) {
        endTag = match[1];
      }
      else if (/>$/.test(str) || (buffer[index] = collapseWhitespaceSmart(str, null, nextTag, options))) {
        break;
      }
    }
    trimFrom = from;
    trimStop = index;
    trimRunEndTag = endTag;
  }

  // look for trailing whitespaces from previously processed text
  // which may not be trimmed due to a following comment or an empty
  // element which has now been removed
  function squashTrailingWhitespace(nextTag) {
    var charsIndex = buffer.length - 1;
    if (buffer.length > 1) {
      var item = buffer[buffer.length - 1];
      if (/^(?:<!|$)/.test(item) && item.indexOf(uidIgnore) === -1) {
        charsIndex--;
      }
    }
    trimTrailingWhitespace(charsIndex, nextTag);
  }

  new HTMLParser(value, {
    partialMarkup: partialMarkup,
    continueOnParseError: options.continueOnParseError,
    customAttrAssign: options.customAttrAssign,
    customAttrSurround: options.customAttrSurround,
    html5: options.html5,
    toSource: toWritten,

    // `written`: All between name and end of a tag to be kept as written, as browsers read it
    // otherwise (with its slash, if any)
    start: function(tag, attrs, unary, unarySlash, autoGenerated, written) {
      if (tag.toLowerCase() === 'svg') {
        options = Object.create(options);
        options.caseSensitive = true;
        options.keepClosingSlash = true;
        options.name = identity;
      }
      var keepsWritten = typeof written === 'string';
      if (keepsWritten) {
        // Without an assignment, as one attribute that stands for all of them
        attrs = [{ name: written, customAssign: '', customOpen: '', customClose: '', quote: '' }];
      }
      tag = options.name(tag);
      currentTag = tag;
      charsPrevTag = tag;
      if (!inlineTextTags(tag)) {
        currentChars = '';
      }
      hasChars = false;
      currentAttrs = attrs;

      var optional = options.removeOptionalTags;
      if (optional) {
        var htmlTag = htmlTags(tag);
        // <html> may be omitted if first thing inside is not comment
        // <head> may be omitted if first thing inside is an element
        // <body> may be omitted if first thing inside is not space, comment, <meta>, <link>, <script>, <style> or <template>
        // <colgroup> may be omitted if first thing inside is <col>
        // <tbody> may be omitted if first thing inside is <tr>
        if (htmlTag && canRemoveParentTag(optionalStartTag, tag)) {
          removeStartTag();
        }
        optionalStartTag = '';
        // end-tag-followed-by-start-tag omission rules
        if (htmlTag && canRemovePrecedingTag(optionalEndTag, tag)) {
          removeEndTag();
          // <colgroup> cannot be omitted if preceding </colgroup> is omitted
          // <tbody> cannot be omitted if preceding </tbody>, </thead> or </tfoot> is omitted
          optional = !isStartTagMandatory(optionalEndTag, tag);
        }
        optionalEndTag = '';
      }

      // set whitespace flags for nested tags (eg. <code> within a <pre>)
      if (options.collapseWhitespace) {
        if (!stackNoTrimWhitespace.length) {
          squashTrailingWhitespace(tag);
        }
        if (!unary) {
          if (!_canTrimWhitespace(tag, attrs) || stackNoTrimWhitespace.length) {
            stackNoTrimWhitespace.push(tag);
          }
          if (!_canCollapseWhitespace(tag, attrs) || stackNoCollapseWhitespace.length) {
            stackNoCollapseWhitespace.push(tag);
          }
        }
      }

      if (!unary) {
        openFallback(tag.toLowerCase());
      }

      var openTag = '<' + tag;
      // What is written includes the slash
      var hasUnarySlash = !keepsWritten && unarySlash && options.keepClosingSlash;

      var tagStart = buffer.length;
      bufferPush(openTag, false);

      if (keepsWritten) {
        buffer.push(written);
      }
      else {
        if (options.sortAttributes) {
          options.sortAttributes(tag, attrs);
        }

        var parts = [];
        for (var i = attrs.length, isLast = true; --i >= 0;) {
          var normalized = normalizeAttr(attrs[i], attrs, tag, options, markers, toSource);
          if (normalized) {
            parts.unshift(buildAttr(normalized, hasUnarySlash, options, isLast, uidAttr, toWritten));
            isLast = false;
          }
        }
        if (parts.length > 0) {
          buffer.push(' ');
          buffer.push.apply(buffer, parts);
        }
        // start tag must never be omitted if it has any attributes
        else if (optional && optionalStartTags(tag)) {
          optionalStartTag = tag;
        }
      }

      buffer.push(buffer.pop() + (hasUnarySlash ? '/' : '') + '>');
      for (var tagIndex = tagStart; tagIndex < buffer.length; tagIndex++) {
        tagEntries[tagIndex] = true;
      }

      if (autoGenerated && !options.includeAutoGeneratedTags) {
        removeStartTag();
        optionalStartTag = '';
      }
    },
    end: function(tag, attrs, autoGenerated) {
      if (tag.toLowerCase() === 'svg') {
        options = Object.getPrototypeOf(options);
      }
      tag = options.name(tag);

      // check if current tag is in a whitespace stack
      if (options.collapseWhitespace) {
        if (stackNoTrimWhitespace.length) {
          if (tag === stackNoTrimWhitespace[stackNoTrimWhitespace.length - 1]) {
            stackNoTrimWhitespace.pop();
          }
        }
        else {
          squashTrailingWhitespace('/' + tag);
        }
        if (stackNoCollapseWhitespace.length &&
          tag === stackNoCollapseWhitespace[stackNoCollapseWhitespace.length - 1]) {
          stackNoCollapseWhitespace.pop();
        }
      }
      closeFallback(tag.toLowerCase());

      var isElementEmpty = false;
      if (tag === currentTag) {
        currentTag = '';
        isElementEmpty = !hasChars;
      }

      if (options.removeOptionalTags) {
        // <html>, <head> or <body> may be omitted if the element is empty
        if (isElementEmpty && topLevelTags(optionalStartTag)) {
          removeStartTag();
        }
        optionalStartTag = '';
        // </html> or </body> may be omitted if not followed by comment
        // </head> may be omitted if not followed by space or comment
        // </p> may be omitted if no more content in non-</a> parent
        // except for </dt> or </thead>, end tags may be omitted if no more content in parent element
        if (htmlTags(tag) && optionalEndTag && !trailingTags(optionalEndTag) && (optionalEndTag !== 'p' || !pInlineTags(tag))) {
          removeEndTag();
        }
        optionalEndTag = optionalEndTags(tag) ? tag : '';
      }

      if (options.removeEmptyElements && isElementEmpty && canRemoveElement(tag, attrs)) {
        // remove last "element" from buffer
        removeStartTag();
        optionalStartTag = '';
        optionalEndTag = '';
      }
      else {
        if (autoGenerated && !options.includeAutoGeneratedTags) {
          optionalEndTag = '';
          removed = true;
        }
        else {
          bufferPush('</' + tag + '>', false);
        }
        charsPrevTag = '/' + tag;
        if (!inlineTags(tag)) {
          currentChars = '';
        }
        else if (isElementEmpty) {
          currentChars += '|';
        }
      }
    },
    chars: function(text, prevTag, nextTag) {
      prevTag = prevTag === '' ? 'comment' : prevTag;
      nextTag = nextTag === '' ? 'comment' : nextTag;
      // Whether decoding the text would write template delimiters, so that it stays as written
      var textKeepsDelimiters = false;
      if (options.decodeEntities && text && !specialContentTags(currentTag)) {
        var decodedText = decode(text);
        // Text is written with `<` escaped
        textKeepsDelimiters = formsDelimitersEscaped(text, decodedText, options.delimiters);
        if (!textKeepsDelimiters) {
          text = decodedText;
        }
      }
      if (options.collapseWhitespace) {
        if (!stackNoTrimWhitespace.length) {
          if (prevTag === 'comment') {
            var prevComment = buffer[buffer.length - 1];
            if (prevComment.indexOf(uidIgnore) === -1) {
              if (!prevComment) {
                prevTag = charsPrevTag;
              }
              if (buffer.length > 1 && (!prevComment || !options.conservativeCollapse && / $/.test(currentChars))) {
                var charsIndex = buffer.length - 2;
                var charsTrimmed = trimSpaceEnd(buffer[charsIndex]);
                text = buffer[charsIndex].slice(charsTrimmed.length) + text;
                buffer[charsIndex] = charsTrimmed;
                bufferChanged(charsIndex);
              }
            }
          }
          if (prevTag) {
            if (prevTag === '/nobr' || prevTag === 'wbr') {
              if (/^\s/.test(text)) {
                var tagIndex = buffer.length - 1;
                while (tagIndex > 0 && buffer[tagIndex].lastIndexOf('<' + prevTag) !== 0) {
                  tagIndex--;
                }
                trimTrailingWhitespace(tagIndex - 1, 'br');
              }
            }
            else if (inlineTextTags(prevTag.charAt(0) === '/' ? prevTag.slice(1) : prevTag)) {
              text = collapseWhitespace(text, options, /(?:^|\s)$/.test(currentChars));
            }
          }
          if (prevTag || nextTag) {
            text = collapseWhitespaceSmart(text, prevTag, nextTag, options);
          }
          else {
            text = collapseWhitespace(text, options, true, true);
          }
          if (!text && /\s$/.test(currentChars) && prevTag && prevTag.charAt(0) === '/') {
            trimTrailingWhitespace(buffer.length - 1, nextTag);
          }
        }
        if (!stackNoCollapseWhitespace.length && nextTag !== 'html' && !(prevTag && nextTag)) {
          text = collapseWhitespace(text, options, false, false, true);
        }
      }
      if (options.processScripts && specialContentTags(currentTag)) {
        text = processScript(text, options, currentTag, currentAttrs, fallbackDepth > 0, toWritten);
      }
      // Scripts and style sheets have no escape that is safe anywhere, so they stay as written
      if (isExecutableScript(currentTag, currentAttrs)) {
        var minifiedJS = options.minifyJS(text);
        if (!writesFallbackEnd(minifiedJS)) {
          text = minifiedJS;
        }
      }
      if (isStyleSheet(currentTag, currentAttrs)) {
        var minifiedCSS = options.minifyCSS(text);
        if (!writesFallbackEnd(minifiedCSS)) {
          text = minifiedCSS;
        }
      }
      if (options.removeOptionalTags && text) {
        // <html> may be omitted if first thing inside is not comment
        // <body> may be omitted if first thing inside is not space, comment, <meta>, <link>, <script>, <style> or <template>
        if (optionalStartTag === 'html' || optionalStartTag === 'body' && !/^\s/.test(text)) {
          removeStartTag();
        }
        optionalStartTag = '';
        // </html> or </body> may be omitted if not followed by comment
        // </head>, </colgroup> or </caption> may be omitted if not followed by space or comment
        if (compactTags(optionalEndTag) || looseTags(optionalEndTag) && !/^\s/.test(text)) {
          removeEndTag();
        }
        optionalEndTag = '';
      }
      charsPrevTag = /^\s*$/.test(text) ? prevTag : 'comment';
      if (options.decodeEntities && text && !textKeepsDelimiters && !specialContentTags(currentTag)) {
        // Escape any `&` symbols that start either:
        // 1) a legacy named character reference (i.e. one that doesn't end with `;`)
        // 2) or any other character reference (i.e. one that does end with `;`, or a numeric one, which needs none)
        // Note that `&` can be escaped as `&amp`, without the semi-colon.
        // https://mathiasbynens.be/notes/ambiguous-ampersands
        text = text.replace(RE_LEGACY_ENTITIES, '&amp$1').replace(/</g, '&lt;');
      }
      // What was between this text and the one before may be gone
      if (text && !specialContentTags(currentTag)) {
        var textBefore = getTextBefore(options.delimiters.reach + 1);
        if (textBefore) {
          text = escapeJunction(textBefore, text, options.delimiters, reUnescapable);
        }
      }
      if (uidPattern && options.collapseWhitespace && stackNoTrimWhitespace.length) {
        text = replaceWithSpaceBefore(text, uidPattern, function(match, prefix, index) {
          return ignoredCustomMarkupChunks[+index][0];
        });
      }
      // Only whether there is text so far, and how it ends, counts (`/ $/`, `/\s$/`, `/(?:^|\s)$/`),
      // so its last character stands for it, as testing ever longer text takes quadratic time
      currentChars = (currentChars + text).slice(-1);
      if (text) {
        hasChars = true;
      }
      bufferPush(text, true);
    },
    comment: function(text, nonStandard) {
      var prefix = nonStandard ? '<!' : '<!--';
      var suffix = nonStandard ? '>' : '-->';
      if (isConditionalComment(text)) {
        var cleaned = cleanConditionalComment(text, options);
        // Like scripts, kept as written where minifying would end a `noscript` element around it
        text = prefix + (writesFallbackEnd(cleaned) ? text : cleaned) + suffix;
      }
      else if (options.removeComments) {
        if (isIgnoredComment(text, options)) {
          text = '<!--' + text + '-->';
        }
        else {
          text = '';
          removed = true;
        }
      }
      else {
        text = prefix + text + suffix;
      }
      if (options.removeOptionalTags && text) {
        // preceding comments suppress tag omissions
        optionalStartTag = '';
        optionalEndTag = '';
      }
      bufferPush(text, false);
    },
    doctype: function(doctype) {
      bufferPush(options.useShortDoctype ? '<!doctype' +
        (options.removeTagWhitespace ? '' : ' ') + 'html>' :
        collapseWhitespaceAll(doctype), false);
    },
    // Kept as written, as what browsers read there differs from what the parser does
    rest: function(text) {
      // like comments, it suppresses tag omissions
      optionalStartTag = '';
      optionalEndTag = '';
      bufferPush(text, false);
    },
    strayEnd: function() {
      removed = true;
    },
    warn: function(message) {
      options.log('Warning: ' + message);
    }
  });

  if (options.removeOptionalTags) {
    // <html> may be omitted if first thing inside is not comment
    // <head> or <body> may be omitted if empty
    if (topLevelTags(optionalStartTag)) {
      removeStartTag();
    }
    // except for </dt> or </thead>, end tags may be omitted if no more content in parent element
    if (optionalEndTag && !trailingTags(optionalEndTag)) {
      removeEndTag();
    }
  }
  if (options.collapseWhitespace) {
    squashTrailingWhitespace('br');
  }

  return joinResultSegments(buffer, options, uidPattern ? function(str) {
    return replaceWithSpaceBefore(str, uidPattern, function(match, prefix, index, suffix) {
      var chunk = ignoredCustomMarkupChunks[+index][0];
      if (options.collapseWhitespace) {
        if (prefix !== '\t') {
          chunk = prefix + chunk;
        }
        if (suffix !== '\t') {
          chunk += suffix;
        }
        return collapseWhitespace(chunk, {
          preserveLineBreaks: options.preserveLineBreaks,
          conservativeCollapse: !options.trimCustomFragments
        }, /^[ \n\r\t\f]/.test(chunk), /[ \n\r\t\f]$/.test(chunk));
      }
      return chunk;
    });
  } : identity, uidIgnore ? function(str) {
    return str.replace(new RegExp('<!--' + uidIgnore + '([0-9]+)-->', 'g'), function(match, index) {
      return ignoredMarkupChunks[+index];
    });
  } : identity);
}

function joinResultSegments(results, options, restoreCustom, restoreIgnore) {
  var str;
  var maxLineLength = options.maxLineLength;
  if (maxLineLength) {
    var line = '', lines = [];
    while (results.length) {
      var len = line.length;
      var end = results[0].indexOf('\n');
      if (end < 0) {
        line += restoreIgnore(restoreCustom(results.shift()));
      }
      else {
        line += restoreIgnore(restoreCustom(results[0].slice(0, end)));
        results[0] = results[0].slice(end + 1);
      }
      if (len > 0 && line.length > maxLineLength) {
        lines.push(line.slice(0, len));
        line = line.slice(len);
      }
      else if (end >= 0) {
        lines.push(line);
        line = '';
      }
    }
    if (line) {
      lines.push(line);
    }
    str = lines.join('\n');
  }
  else {
    str = restoreIgnore(restoreCustom(results.join('')));
  }
  return options.collapseWhitespace ? collapseWhitespace(str, options, true, true) : str;
}

exports.minify = function(value, options) {
  var start = Date.now();
  options = processOptions(options || {});
  var result = minify(value, options);
  options.log('minified in: ' + (Date.now() - start) + 'ms');
  return result;
};
