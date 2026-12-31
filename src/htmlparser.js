/*!
 * HTML Parser By John Resig (ejohn.org)
 * Modified by Juriy "kangax" Zaytsev
 * Original code by Erik Arvidsson, Mozilla Public License
 * http://erik.eae.net/simplehtmlparser/simplehtmlparser.js
 */

/*
 * // Use like so:
 * HTMLParser(htmlString, {
 *     start: function(tag, attrs, unary) {},
 *     end: function(tag) {},
 *     chars: function(text) {},
 *     comment: function(text) {}
 * });
 *
 * // or to get an XML string:
 * HTMLtoXML(htmlString);
 *
 * // or to get an XML DOM Document
 * HTMLtoDOM(htmlString);
 *
 * // or to inject into an existing document/DOM node
 * HTMLtoDOM(htmlString, document);
 * HTMLtoDOM(htmlString, document.body);
 *
 */

/* global ActiveXObject, DOMDocument */

'use strict';

var createMapFromString = require('./utils').createMapFromString;

function makeMap(values) {
  return createMapFromString(values, true);
}

// Regular Expressions for parsing tags and attributes
var singleAttrIdentifier = /([^\s"'<>/=]+)/,
    singleAttrAssigns = [/=/],
    singleAttrValues = [
      // attr value double quotes
      /"([^"]*)"+/.source,
      // attr value, single quotes
      /'([^']*)'+/.source,
      // attr value, no quotes
      /([^ \t\n\f\r"'`=<>]+)/.source
    ],
    // https://www.w3.org/TR/1999/REC-xml-names-19990114/#NT-QName
    qname = (function() {
      // based on https://www.npmjs.com/package/ncname
      var combiningChar = '\\u0300-\\u0345\\u0360\\u0361\\u0483-\\u0486\\u0591-\\u05A1\\u05A3-\\u05B9\\u05BB-\\u05BD\\u05BF\\u05C1\\u05C2\\u05C4\\u064B-\\u0652\\u0670\\u06D6-\\u06E4\\u06E7\\u06E8\\u06EA-\\u06ED\\u0901-\\u0903\\u093C\\u093E-\\u094D\\u0951-\\u0954\\u0962\\u0963\\u0981-\\u0983\\u09BC\\u09BE-\\u09C4\\u09C7\\u09C8\\u09CB-\\u09CD\\u09D7\\u09E2\\u09E3\\u0A02\\u0A3C\\u0A3E-\\u0A42\\u0A47\\u0A48\\u0A4B-\\u0A4D\\u0A70\\u0A71\\u0A81-\\u0A83\\u0ABC\\u0ABE-\\u0AC5\\u0AC7-\\u0AC9\\u0ACB-\\u0ACD\\u0B01-\\u0B03\\u0B3C\\u0B3E-\\u0B43\\u0B47\\u0B48\\u0B4B-\\u0B4D\\u0B56\\u0B57\\u0B82\\u0B83\\u0BBE-\\u0BC2\\u0BC6-\\u0BC8\\u0BCA-\\u0BCD\\u0BD7\\u0C01-\\u0C03\\u0C3E-\\u0C44\\u0C46-\\u0C48\\u0C4A-\\u0C4D\\u0C55\\u0C56\\u0C82\\u0C83\\u0CBE-\\u0CC4\\u0CC6-\\u0CC8\\u0CCA-\\u0CCD\\u0CD5\\u0CD6\\u0D02\\u0D03\\u0D3E-\\u0D43\\u0D46-\\u0D48\\u0D4A-\\u0D4D\\u0D57\\u0E31\\u0E34-\\u0E3A\\u0E47-\\u0E4E\\u0EB1\\u0EB4-\\u0EB9\\u0EBB\\u0EBC\\u0EC8-\\u0ECD\\u0F18\\u0F19\\u0F35\\u0F37\\u0F39\\u0F3E\\u0F3F\\u0F71-\\u0F84\\u0F86-\\u0F8B\\u0F90-\\u0F95\\u0F97\\u0F99-\\u0FAD\\u0FB1-\\u0FB7\\u0FB9\\u20D0-\\u20DC\\u20E1\\u302A-\\u302F\\u3099\\u309A';
      var digit = '0-9\\u0660-\\u0669\\u06F0-\\u06F9\\u0966-\\u096F\\u09E6-\\u09EF\\u0A66-\\u0A6F\\u0AE6-\\u0AEF\\u0B66-\\u0B6F\\u0BE7-\\u0BEF\\u0C66-\\u0C6F\\u0CE6-\\u0CEF\\u0D66-\\u0D6F\\u0E50-\\u0E59\\u0ED0-\\u0ED9\\u0F20-\\u0F29';
      var extender = '\\xB7\\u02D0\\u02D1\\u0387\\u0640\\u0E46\\u0EC6\\u3005\\u3031-\\u3035\\u309D\\u309E\\u30FC-\\u30FE';
      var letter = 'A-Za-z\\xC0-\\xD6\\xD8-\\xF6\\xF8-\\u0131\\u0134-\\u013E\\u0141-\\u0148\\u014A-\\u017E\\u0180-\\u01C3\\u01CD-\\u01F0\\u01F4\\u01F5\\u01FA-\\u0217\\u0250-\\u02A8\\u02BB-\\u02C1\\u0386\\u0388-\\u038A\\u038C\\u038E-\\u03A1\\u03A3-\\u03CE\\u03D0-\\u03D6\\u03DA\\u03DC\\u03DE\\u03E0\\u03E2-\\u03F3\\u0401-\\u040C\\u040E-\\u044F\\u0451-\\u045C\\u045E-\\u0481\\u0490-\\u04C4\\u04C7\\u04C8\\u04CB\\u04CC\\u04D0-\\u04EB\\u04EE-\\u04F5\\u04F8\\u04F9\\u0531-\\u0556\\u0559\\u0561-\\u0586\\u05D0-\\u05EA\\u05F0-\\u05F2\\u0621-\\u063A\\u0641-\\u064A\\u0671-\\u06B7\\u06BA-\\u06BE\\u06C0-\\u06CE\\u06D0-\\u06D3\\u06D5\\u06E5\\u06E6\\u0905-\\u0939\\u093D\\u0958-\\u0961\\u0985-\\u098C\\u098F\\u0990\\u0993-\\u09A8\\u09AA-\\u09B0\\u09B2\\u09B6-\\u09B9\\u09DC\\u09DD\\u09DF-\\u09E1\\u09F0\\u09F1\\u0A05-\\u0A0A\\u0A0F\\u0A10\\u0A13-\\u0A28\\u0A2A-\\u0A30\\u0A32\\u0A33\\u0A35\\u0A36\\u0A38\\u0A39\\u0A59-\\u0A5C\\u0A5E\\u0A72-\\u0A74\\u0A85-\\u0A8B\\u0A8D\\u0A8F-\\u0A91\\u0A93-\\u0AA8\\u0AAA-\\u0AB0\\u0AB2\\u0AB3\\u0AB5-\\u0AB9\\u0ABD\\u0AE0\\u0B05-\\u0B0C\\u0B0F\\u0B10\\u0B13-\\u0B28\\u0B2A-\\u0B30\\u0B32\\u0B33\\u0B36-\\u0B39\\u0B3D\\u0B5C\\u0B5D\\u0B5F-\\u0B61\\u0B85-\\u0B8A\\u0B8E-\\u0B90\\u0B92-\\u0B95\\u0B99\\u0B9A\\u0B9C\\u0B9E\\u0B9F\\u0BA3\\u0BA4\\u0BA8-\\u0BAA\\u0BAE-\\u0BB5\\u0BB7-\\u0BB9\\u0C05-\\u0C0C\\u0C0E-\\u0C10\\u0C12-\\u0C28\\u0C2A-\\u0C33\\u0C35-\\u0C39\\u0C60\\u0C61\\u0C85-\\u0C8C\\u0C8E-\\u0C90\\u0C92-\\u0CA8\\u0CAA-\\u0CB3\\u0CB5-\\u0CB9\\u0CDE\\u0CE0\\u0CE1\\u0D05-\\u0D0C\\u0D0E-\\u0D10\\u0D12-\\u0D28\\u0D2A-\\u0D39\\u0D60\\u0D61\\u0E01-\\u0E2E\\u0E30\\u0E32\\u0E33\\u0E40-\\u0E45\\u0E81\\u0E82\\u0E84\\u0E87\\u0E88\\u0E8A\\u0E8D\\u0E94-\\u0E97\\u0E99-\\u0E9F\\u0EA1-\\u0EA3\\u0EA5\\u0EA7\\u0EAA\\u0EAB\\u0EAD\\u0EAE\\u0EB0\\u0EB2\\u0EB3\\u0EBD\\u0EC0-\\u0EC4\\u0F40-\\u0F47\\u0F49-\\u0F69\\u10A0-\\u10C5\\u10D0-\\u10F6\\u1100\\u1102\\u1103\\u1105-\\u1107\\u1109\\u110B\\u110C\\u110E-\\u1112\\u113C\\u113E\\u1140\\u114C\\u114E\\u1150\\u1154\\u1155\\u1159\\u115F-\\u1161\\u1163\\u1165\\u1167\\u1169\\u116D\\u116E\\u1172\\u1173\\u1175\\u119E\\u11A8\\u11AB\\u11AE\\u11AF\\u11B7\\u11B8\\u11BA\\u11BC-\\u11C2\\u11EB\\u11F0\\u11F9\\u1E00-\\u1E9B\\u1EA0-\\u1EF9\\u1F00-\\u1F15\\u1F18-\\u1F1D\\u1F20-\\u1F45\\u1F48-\\u1F4D\\u1F50-\\u1F57\\u1F59\\u1F5B\\u1F5D\\u1F5F-\\u1F7D\\u1F80-\\u1FB4\\u1FB6-\\u1FBC\\u1FBE\\u1FC2-\\u1FC4\\u1FC6-\\u1FCC\\u1FD0-\\u1FD3\\u1FD6-\\u1FDB\\u1FE0-\\u1FEC\\u1FF2-\\u1FF4\\u1FF6-\\u1FFC\\u2126\\u212A\\u212B\\u212E\\u2180-\\u2182\\u3007\\u3021-\\u3029\\u3041-\\u3094\\u30A1-\\u30FA\\u3105-\\u312C\\u4E00-\\u9FA5\\uAC00-\\uD7A3';
      var ncnameChar = '[' + letter + digit + '\\.\\-_' + combiningChar + extender + ']';
      var ncname = '[' + letter + '_]' + ncnameChar + '*';
      return {
        qnameCapture: '(' + ncname + '(?::' + ncname + ')?)',
        ncnameChar: ncnameChar
      };
    })(),
    qnameCapture = qname.qnameCapture,
    ncnameChar = qname.ncnameChar,
    startTagOpen = new RegExp('^<' + qnameCapture),
    startTagClose = /^\s*(\/?)>/,
    endTag = new RegExp('^<\\/' + qnameCapture + '(?!' + ncnameChar + ')[^>]*>'),
    doctype = /^<!DOCTYPE\s?[^>]+>/i;

var IS_REGEX_CAPTURING_BROKEN = false;
'x'.replace(/x(.)?/g, function(m, g) {
  IS_REGEX_CAPTURING_BROKEN = g === '';
});

// Empty Elements
var empty = makeMap('area,base,basefont,br,col,embed,frame,hr,img,input,isindex,keygen,link,meta,param,source,track,wbr');

// Inline Elements
var inline = makeMap('a,abbr,acronym,applet,b,basefont,bdo,big,br,button,cite,code,del,dfn,em,font,i,iframe,img,input,ins,kbd,label,map,noscript,object,q,s,samp,script,select,small,span,strike,strong,sub,sup,svg,textarea,tt,u,var');

// Elements that you can, intentionally, leave open
// (and which close themselves)
var closeSelf = makeMap('colgroup,dd,dt,li,option,p,td,tfoot,th,thead,tr,source');

// Attributes that have their values filled in disabled='disabled'
var fillAttrs = makeMap('checked,compact,declare,defer,disabled,ismap,multiple,nohref,noresize,noshade,nowrap,readonly,selected');

// Special Elements (can contain anything)
var special = makeMap('script,style');

// Elements whose content is markup to the parser but text to browsers (to those with scripting,
// in the case of `noscript`), which end them at the first end tag of their name, wherever it stands
var fallback = makeMap('noembed,noframes,noscript');

// A `<` browsers read as the start of a tag, an end tag, a comment, a doctype, or the like
var markupStart = /^<[a-zA-Z!?/]/;

// Markup past the start of the input
var markupWithin = /<[a-zA-Z!?/]/;

// An `htmlmin:ignore` comment after a `=`, without which a quote that follows would open a value
var assignIgnore = /=\s*<!-- htmlmin:ignore -->/;

// Elements whose content browsers read as text up to their end tag, while the parser reads it as
// markup (`script` and `style` it reads as text, too)
var textContent = makeMap('iframe,noembed,noframes,noscript,textarea,title,xmp');

// Whitespace within a tag
var tagSpace = /[\t\n\f\r ]/;

// HTML5 tags https://html.spec.whatwg.org/multipage/indices.html#elements-3
// Phrasing Content https://html.spec.whatwg.org/multipage/dom.html#phrasing-content
var nonPhrasing = makeMap('address,article,aside,base,blockquote,body,caption,col,colgroup,dd,details,dialog,div,dl,dt,fieldset,figcaption,figure,footer,form,h1,h2,h3,h4,h5,h6,head,header,hgroup,hr,html,legend,li,menuitem,meta,ol,optgroup,option,param,rp,rt,source,style,summary,tbody,td,tfoot,th,thead,title,tr,track,ul');

var reCache = {};

// What a `script` or `style` element holds, up to the first end tag of its name that a `>` follows,
// and how far that end tag reaches (or `null`); a search, as `([\s\S]*?)</tag[^>]*>` would try
// every position of content without such an end tag, and every one of its end tags without a `>`
function findRawTextEnd(html, tag) {
  var reEndTag = reCache[tag] || (reCache[tag] = new RegExp('</' + tag, 'i'));
  var match = reEndTag.exec(html);
  var end = match ? html.indexOf('>', match.index + match[0].length) : -1;
  return end === -1 ? null : { content: html.slice(0, match.index), length: end + 1 };
}

// Where the `>` that ends the tag at `start` stands, as browsers read it (only a quote right after
// a `=` opens a value), or -1 where the input ends within the tag
function findTagClose(html, start) {
  var state = 'name';
  for (var i = start + 1; i < html.length; i++) {
    var char = html.charAt(i);
    if (state === 'dq' || state === 'sq') {
      if (char === (state === 'dq' ? '"' : '\'')) {
        state = 'afterValue';
      }
    }
    else if (char === '>') {
      return i;
    }
    else if (state === 'beforeValue') {
      if (char === '"') {
        state = 'dq';
      }
      else if (char === '\'') {
        state = 'sq';
      }
      else if (!tagSpace.test(char)) {
        state = 'unquoted';
      }
    }
    else if (state === 'unquoted') {
      if (tagSpace.test(char)) {
        state = 'beforeName';
      }
    }
    else if (tagSpace.test(char)) {
      state = state === 'attrName' || state === 'afterName' ? 'afterName' : 'beforeName';
    }
    else if (char === '/') {
      state = 'selfClosing';
    }
    else if (char === '=' && (state === 'attrName' || state === 'afterName')) {
      state = 'beforeValue';
    }
    else if (state !== 'name') {
      state = 'attrName';
    }
  }
  return -1;
}

// Where browsers end the comment at `start` (`<!--`), or -1 where the input ends within it
function findCommentEnd(html, start) {
  var from = start + 4;
  if (html.charAt(from) === '>') {
    return from + 1;
  }
  if (html.slice(from, from + 2) === '->') {
    return from + 2;
  }
  var dashes = html.indexOf('-->', from);
  var bang = html.indexOf('--!>', from);
  if (bang !== -1 && (dashes === -1 || bang < dashes)) {
    return bang + 4;
  }
  return dashes === -1 ? -1 : dashes + 3;
}

function attrForHandler(handler) {
  var pattern = singleAttrIdentifier.source +
                '(?:\\s*(' + joinSingleAttrAssigns(handler) + ')' +
                '[ \\t\\n\\f\\r]*(?:' + singleAttrValues.join('|') + '))?';
  if (handler.customAttrSurround) {
    var attrClauses = [];
    for (var i = handler.customAttrSurround.length - 1; i >= 0; i--) {
      attrClauses[i] = '(?:' +
                       '(' + handler.customAttrSurround[i][0].source + ')\\s*' +
                       pattern +
                       '\\s*(' + handler.customAttrSurround[i][1].source + ')' +
                       ')';
    }
    attrClauses.push('(?:' + pattern + ')');
    pattern = '(?:' + attrClauses.join('|') + ')';
  }
  return new RegExp('^\\s*' + pattern);
}

function joinSingleAttrAssigns(handler) {
  return singleAttrAssigns.concat(
    handler.customAttrAssign || []
  ).map(function(assign) {
    return '(?:' + assign.source + ')';
  }).join('|');
}

function HTMLParser(html, handler) {
  var stack = [], lastTag;
  // Where in `stack` the elements of each name stand, so that finding one takes no walk down it
  // (which would take quadratic time on stray end tags in deeply nested elements)
  var stackPositions = Object.create(null);
  var attribute = attrForHandler(handler);
  var last, prevTag, nextTag;
  // Where in the input what is parsed now starts
  var fullHtml = html, index = 0;
  // Where browsers end the `noscript`, `noframes`, or `noembed` element last entered: at the
  // first end tag of that name, also within comments, raw text, or attribute values (-1 before
  // the first), and where that element stands in `stack`
  var fallbackTag = '', fallbackEnd = -1, fallbackIndex = -1;
  // Whether the rest of the input was kept as written
  var kept = false;
  // Puts back what custom fragment and `htmlmin:ignore` placeholders stand for, as written
  var toSource = handler.rest && handler.toSource;
  // Up to where the content of `textContent` elements of each name holds no placeholder that
  // hides their end tag (see `hidesTextEnd`)
  var textEndsChecked = Object.create(null);
  while (html) {
    last = html;
    var nextIndex = fullHtml.length - html.length;
    // An end tag within a tag is not written as such, so the next one counts
    if (index < fallbackEnd && nextIndex > fallbackEnd) {
      fallbackEnd = findFallbackEnd(nextIndex);
    }
    index = nextIndex;
    // Make sure we're not in a script or style element
    if (!lastTag || !special(lastTag)) {
      var textEnd = html.indexOf('<');
      if (textEnd === 0) {
        // Comment:
        if (/^<!--/.test(html)) {
          var commentEnd = html.indexOf('-->');

          if (commentEnd >= 0) {
            if (keepsRest(index + commentEnd + 3)) {
              break;
            }
            // Without the `<`, as a comment may be a placeholder itself
            var commentSource = sourceOf(html.slice(1, commentEnd + 3));
            if (commentSource !== null && findCommentEnd('<' + commentSource, 0) !== commentSource.length + 1) {
              keepsApart();
              break;
            }
            if (handler.comment) {
              handler.comment(html.substring(4, commentEnd));
            }
            html = html.substring(commentEnd + 3);
            prevTag = '';
            continue;
          }
        }

        // https://en.wikipedia.org/wiki/Conditional_comment#Downlevel-revealed_conditional_comment
        if (/^<!\[/.test(html)) {
          var conditionalEnd = html.indexOf(']>');

          if (conditionalEnd >= 0) {
            if (keepsRest(index + conditionalEnd + 2)) {
              break;
            }
            if (handler.comment) {
              handler.comment(html.substring(2, conditionalEnd + 1), true /* non-standard */);
            }
            html = html.substring(conditionalEnd + 2);
            prevTag = '';
            continue;
          }
        }

        // Doctype:
        var doctypeMatch = html.match(doctype);
        if (doctypeMatch) {
          if (keepsRest(index + doctypeMatch[0].length)) {
            break;
          }
          if (handler.doctype) {
            handler.doctype(doctypeMatch[0]);
          }
          html = html.substring(doctypeMatch[0].length);
          prevTag = '';
          continue;
        }

        // End tag:
        var endTagMatch = html.match(endTag);
        if (endTagMatch) {
          html = html.substring(endTagMatch[0].length);
          endTagMatch[0].replace(endTag, parseEndTag);
          prevTag = '/' + endTagMatch[1].toLowerCase();
          continue;
        }

        // Start tag:
        var startTagMatch = parseStartTag(html);
        if (startTagMatch) {
          if (keepsApartTag(startTagMatch)) {
            break;
          }
          html = startTagMatch.rest;
          handleStartTag(startTagMatch);
          prevTag = startTagMatch.tagName.toLowerCase();
          if (!kept && hidesTextEnd(prevTag)) {
            break;
          }
          continue;
        }

        // Treat `<` as text
        if (handler.continueOnParseError) {
          // Unless browsers read it as the start of markup, as changing what follows it, or
          // writing it as text, could bring to life what they read as part of that markup
          if (handler.rest && markupStart.test(html)) {
            warn(index, 'as the markup there cannot be parsed');
            keepRest();
            break;
          }
          textEnd = html.indexOf('<', 1);
        }
      }

      var text;
      if (textEnd >= 0) {
        text = html.substring(0, textEnd);
        html = html.substring(textEnd);
      }
      else {
        text = html;
        html = '';
      }

      // next tag
      var nextTagMatch = parseStartTag(html);
      if (nextTagMatch) {
        nextTag = nextTagMatch.tagName;
      }
      else {
        nextTagMatch = html.match(endTag);
        if (nextTagMatch) {
          nextTag = '/' + nextTagMatch[1];
        }
        else {
          nextTag = '';
        }
      }

      if (handler.chars) {
        handler.chars(text, prevTag, nextTag);
      }
      prevTag = '';
    }
    else {
      var stackedTag = lastTag.toLowerCase();
      var rawText = findRawTextEnd(html, stackedTag);
      if (keepsRest(index + (rawText ? rawText.content.length : html.length))) {
        break;
      }
      // A placeholder may hide the end tag browsers end the element at
      var rawSource = sourceOf(rawText ? html.slice(0, rawText.length) : html);
      if (rawSource !== null) {
        var sourceEnd = findRawTextEnd(rawSource, stackedTag);
        if (rawText ? !sourceEnd || sourceEnd.length !== rawSource.length : sourceEnd) {
          keepsApart();
          break;
        }
      }

      if (rawText) {
        var rawContent = rawText.content;
        if (stackedTag !== 'script' && stackedTag !== 'style' && stackedTag !== 'noscript') {
          rawContent = rawContent
            .replace(/<!--([\s\S]*?)-->/g, '$1')
            .replace(/<!\[CDATA\[([\s\S]*?)]]>/g, '$1');
        }

        if (handler.chars) {
          handler.chars(rawContent);
        }

        html = html.slice(rawText.length);
      }

      parseEndTag('</' + stackedTag + '>', stackedTag);
    }

    if (html === last) {
      throw new Error('Parse Error: ' + html);
    }
  }

  if (!handler.partialMarkup) {
    // Clean up any remaining tags
    index = fullHtml.length;
    parseEndTag();
  }

  function findFallbackEnd(from) {
    var pattern = new RegExp('</' + fallbackTag + '[ \\t\\n\\f\\r/>]', 'gi');
    pattern.lastIndex = from;
    var match = pattern.exec(fullHtml);
    return match ? match.index : fullHtml.length;
  }

  function warn(pos, reason) {
    if (handler.warn) {
      var lineStart = fullHtml.lastIndexOf('\n', pos - 1);
      var line = fullHtml.slice(0, pos).split('\n').length;
      handler.warn('Kept everything from line ' + line + ', column ' + (pos - lineStart) + ' as written, ' + reason);
    }
  }

  // Keeps the rest of the input (or `rest`, its source) as written, without end tags for what is open
  function keepRest(rest) {
    if (typeof rest !== 'string') {
      rest = fullHtml.slice(index);
    }
    // Without an `htmlmin:ignore` comment after a `=`, a quote that follows would open a value
    var source = sourceOf(rest);
    if (source !== null && assignIgnore.test(source)) {
      rest = source;
    }
    handler.rest(rest);
    html = '';
    truncateStack(0);
    lastTag = '';
    kept = true;
  }

  // Where markup up to `end` that isn't a tag holds the end tag browsers go by, they read what
  // follows in another place than the parser does, so that only the source is safe to write
  function keepsRest(end) {
    if (!handler.rest || end <= fallbackEnd || index > fallbackEnd) {
      return false;
    }
    warn(fallbackEnd, 'as browsers end the `' + fallbackTag + '` element there');
    keepRest();
    return true;
  }

  // The source of text that holds placeholders, or `null` where it holds none
  function sourceOf(text) {
    if (!toSource) {
      return null;
    }
    var source = toSource(text);
    return source === text ? null : source;
  }

  // A custom fragment or `htmlmin:ignore` block may start in one value and end in another (as
  // when untrusted text holds the delimiters), so that browsers read the markup after it
  // differently than the parser does, and only the source is safe to write
  function keepsApart() {
    warn(index, 'as a custom fragment or `htmlmin:ignore` block there spans other markup');
    var rest = fullHtml.slice(index);
    var source = sourceOf(rest);
    keepRest(source === null ? rest : source);
    return true;
  }

  // Whether a placeholder in a value stands for text with the quote that ends the value, or, as
  // quoting the value could then end it early, with any quote where the value is unquoted
  function holdsOwnQuote(attr) {
    for (var i = 1; i < attr.length; i++) {
      var value = attr[i];
      var source = value ? sourceOf(value) : null;
      if (source === null) {
        continue;
      }
      var before = attr[0].slice(0, attr[0].lastIndexOf(value));
      var end = before.length;
      while (end > 0 && tagSpace.test(before.charAt(end - 1))) {
        end--;
      }
      var quote = before.charAt(end - 1);
      if (quote === '"' || quote === '\'' ? source.indexOf(quote) !== -1 : quote === '=' && /["']/.test(source)) {
        return true;
      }
    }
    return false;
  }

  // For a start tag, which stays as written where a placeholder only spans parts of it, while
  // the rest of the input does where the tag ends early in the source, with markup after that
  function keepsApartTag(match) {
    if (!toSource || !match.attrs.some(holdsOwnQuote)) {
      return false;
    }
    var end = fullHtml.length - match.rest.length;
    var source = toSource(fullHtml.slice(index, end));
    var close = findTagClose(source, 0);
    if (close === -1 || markupWithin.test(source.slice(close + 1))) {
      return keepsApart();
    }
    // All that stands between the name and the end of the tag
    match.written = fullHtml.slice(index + 1 + match.tagName.length, end - 1);
    return false;
  }

  // Whether a placeholder in the content of the element just started, which browsers read as
  // text up to its end tag, hides the end tag they go by, which keeps the rest as written
  function hidesTextEnd(tagName) {
    var tag = tagName.toLowerCase();
    var pos = fullHtml.length - html.length;
    if (!toSource || !textContent(tag) || pos <= textEndsChecked[tag]) {
      return false;
    }
    var pattern = new RegExp('</' + tag + '[\\t\\n\\f\\r />]', 'gi');
    pattern.lastIndex = pos;
    var match = pattern.exec(fullHtml);
    var end = match ? match.index : fullHtml.length;
    textEndsChecked[tag] = end;
    var source = sourceOf(fullHtml.slice(pos, end));
    if (source === null || source.search(new RegExp('</' + tag + '[\\t\\n\\f\\r />]', 'i')) === -1) {
      return false;
    }
    index = pos;
    return keepsApart();
  }

  function parseStartTag(input) {
    var start = input.match(startTagOpen);
    if (start) {
      var match = {
        tagName: start[1],
        attrs: []
      };
      input = input.slice(start[0].length);
      var end, attr;
      while (!(end = input.match(startTagClose)) && (attr = input.match(attribute))) {
        input = input.slice(attr[0].length);
        match.attrs.push(attr);
      }
      if (end) {
        match.unarySlash = end[1];
        match.rest = input.slice(end[0].length);
        return match;
      }
    }
  }

  function closeIfFound(tagName) {
    if (findTag(tagName) >= 0) {
      parseEndTag('', tagName);
      return true;
    }
  }

  function handleStartTag(match) {
    var tagName = match.tagName;
    var unarySlash = match.unarySlash;

    if (handler.html5) {
      if (lastTag === 'p' && nonPhrasing(tagName)) {
        parseEndTag('', lastTag);
      }
      else if (tagName === 'tbody') {
        closeIfFound('thead');
      }
      else if (tagName === 'tfoot') {
        if (!closeIfFound('tbody')) {
          closeIfFound('thead');
        }
      }
      if (tagName === 'col' && findTag('colgroup') < 0) {
        lastTag = 'colgroup';
        pushStack({ tag: lastTag, attrs: [] });
        if (handler.start) {
          handler.start(lastTag, [], false, '');
        }
      }
    }

    if (!handler.html5 && !inline(tagName)) {
      while (lastTag && inline(lastTag)) {
        parseEndTag('', lastTag);
      }
    }

    if (closeSelf(tagName) && lastTag === tagName) {
      parseEndTag('', tagName);
    }

    if (kept) {
      return;
    }

    // Browsers read the content of these as text even after `/>`
    var isFallback = fallback(tagName);
    var unary = empty(tagName) || tagName === 'html' && lastTag === 'head' || !!unarySlash && !isFallback;

    if (isFallback && handler.rest && index > fallbackEnd) {
      fallbackTag = tagName.toLowerCase();
      fallbackEnd = findFallbackEnd(fullHtml.length - html.length);
      fallbackIndex = stack.length;
    }

    var attrs = match.attrs.map(function(args) {
      var name, value, customOpen, customClose, customAssign, quote;
      var ncp = 7; // number of captured parts, scalar

      // hackish work around FF bug https://bugzilla.mozilla.org/show_bug.cgi?id=369778
      if (IS_REGEX_CAPTURING_BROKEN && args[0].indexOf('""') === -1) {
        if (args[3] === '') { delete args[3]; }
        if (args[4] === '') { delete args[4]; }
        if (args[5] === '') { delete args[5]; }
      }

      function populate(index) {
        customAssign = args[index];
        value = args[index + 1];
        if (typeof value !== 'undefined') {
          return '"';
        }
        value = args[index + 2];
        if (typeof value !== 'undefined') {
          return '\'';
        }
        value = args[index + 3];
        if (typeof value === 'undefined' && fillAttrs(name)) {
          value = name;
        }
        return '';
      }

      var j = 1;
      if (handler.customAttrSurround) {
        for (var i = 0, l = handler.customAttrSurround.length; i < l; i++, j += ncp) {
          name = args[j + 1];
          if (name) {
            quote = populate(j + 2);
            customOpen = args[j];
            customClose = args[j + 6];
            break;
          }
        }
      }

      if (!name && (name = args[j])) {
        quote = populate(j + 1);
      }

      return {
        name: name,
        value: value,
        customAssign: customAssign || '=',
        customOpen: customOpen || '',
        customClose: customClose || '',
        quote: quote || ''
      };
    });

    if (!unary) {
      pushStack({ tag: tagName, attrs: attrs });
      lastTag = tagName;
      unarySlash = '';
    }

    if (handler.start) {
      // `written` is all that stands between name and end of a tag that is to be kept as written
      handler.start(tagName, attrs, unary, unarySlash, false, match.written);
    }
  }

  function pushStack(entry) {
    var needle = entry.tag.toLowerCase();
    (stackPositions[needle] || (stackPositions[needle] = [])).push(stack.length);
    stack.push(entry);
  }

  function truncateStack(length) {
    for (var i = stack.length - 1; i >= length; i--) {
      stackPositions[stack[i].tag.toLowerCase()].pop();
    }
    stack.length = length;
  }

  // The position of the innermost open element of the name, or -1
  function findTag(tagName) {
    var positions = stackPositions[tagName.toLowerCase()];
    return positions && positions.length ? positions[positions.length - 1] : -1;
  }

  function parseEndTag(tag, tagName) {
    var pos;

    // Find the closest opened tag of the same type
    if (tagName) {
      pos = findTag(tagName);
    }
    // If no tag name is provided, clean shop
    else {
      pos = 0;
    }

    if (pos >= 0) {
      // Closing a `noscript` element or the like before its own end tag would make markup of
      // what browsers read as its content
      if (pos <= fallbackIndex && fallbackIndex < stack.length && index < fallbackEnd) {
        warn(index, 'as it would end the `' + fallbackTag + '` element before browsers do');
        keepRest();
        return;
      }

      // Close all the open elements, up the stack
      for (var i = stack.length - 1; i >= pos; i--) {
        if (handler.end) {
          handler.end(stack[i].tag, stack[i].attrs, i > pos || !tag);
        }
      }

      // Remove the open elements from the stack
      truncateStack(pos);
      lastTag = pos && stack[pos - 1].tag;
      if (fallbackIndex >= pos) {
        fallbackIndex = -1;
      }
    }
    else if (tagName.toLowerCase() === 'br') {
      if (handler.start) {
        handler.start(tagName, [], true, '');
      }
    }
    else if (tagName.toLowerCase() === 'p') {
      if (handler.start) {
        handler.start(tagName, [], false, '', true);
      }
      if (handler.end) {
        handler.end(tagName, []);
      }
    }
    else if (handler.strayEnd) {
      handler.strayEnd(tagName);
    }
  }
}

exports.HTMLParser = HTMLParser;
exports.HTMLtoXML = function(html) {
  var results = '';

  new HTMLParser(html, {
    start: function(tag, attrs, unary) {
      results += '<' + tag;

      for (var i = 0, len = attrs.length; i < len; i++) {
        results += ' ' + attrs[i].name + '="' + (attrs[i].value || '').replace(/"/g, '&#34;') + '"';
      }

      results += (unary ? '/' : '') + '>';
    },
    end: function(tag) {
      results += '</' + tag + '>';
    },
    chars: function(text) {
      results += text;
    },
    comment: function(text) {
      results += '<!--' + text + '-->';
    },
    ignore: function(text) {
      results += text;
    }
  });

  return results;
};

exports.HTMLtoDOM = function(html, doc) {
  // There can be only one of these elements
  var one = {
    html: true,
    head: true,
    body: true,
    title: true
  };

  // Enforce a structure for the document
  var structure = {
    link: 'head',
    base: 'head'
  };

  if (doc) {
    doc = doc.ownerDocument || doc.getOwnerDocument && doc.getOwnerDocument() || doc;
  }
  else if (typeof DOMDocument !== 'undefined') {
    doc = new DOMDocument();
  }
  else if (typeof document !== 'undefined' && document.implementation && document.implementation.createDocument) {
    doc = document.implementation.createDocument('', '', null);
  }
  else if (typeof ActiveX !== 'undefined') {
    doc = new ActiveXObject('Msxml.DOMDocument');
  }

  var elems = [],
      documentElement = doc.documentElement ||
        doc.getDocumentElement && doc.getDocumentElement();

  // If we're dealing with an empty document then we
  // need to pre-populate it with the HTML document structure
  if (!documentElement && doc.createElement) {
    (function() {
      var html = doc.createElement('html');
      var head = doc.createElement('head');
      head.appendChild(doc.createElement('title'));
      html.appendChild(head);
      html.appendChild(doc.createElement('body'));
      doc.appendChild(html);
    })();
  }

  // Find all the unique elements
  if (doc.getElementsByTagName) {
    for (var i in one) {
      one[i] = doc.getElementsByTagName(i)[0];
    }
  }

  // If we're working with a document, inject contents into
  // the body element
  var curParentNode = one.body;

  new HTMLParser(html, {
    start: function(tagName, attrs, unary) {
      // If it's a pre-built element, then we can ignore
      // its construction
      if (one[tagName]) {
        curParentNode = one[tagName];
        return;
      }

      var elem = doc.createElement(tagName);

      for (var attr in attrs) {
        elem.setAttribute(attrs[attr].name, attrs[attr].value);
      }

      if (structure[tagName] && typeof one[structure[tagName]] !== 'boolean') {
        one[structure[tagName]].appendChild(elem);
      }
      else if (curParentNode && curParentNode.appendChild) {
        curParentNode.appendChild(elem);
      }

      if (!unary) {
        elems.push(elem);
        curParentNode = elem;
      }
    },
    end: function(/* tag */) {
      elems.length -= 1;

      // Init the new parentNode
      curParentNode = elems[elems.length - 1];
    },
    chars: function(text) {
      curParentNode.appendChild(doc.createTextNode(text));
    },
    comment: function(/* text */) {
      // create comment node
    },
    ignore: function(/* text */) {
      // What to do here?
    }
  });

  return doc;
};
