//! Documentation. After clippy's `doc`, `tabs_in_doc_comments`, `four_forward_slashes` and
//! `empty_line_after`.

use crate::cx::Cx;
use crate::diag::{Applicability, Finding};
use crate::early::EarlyCx;
use crate::lint::*;
use crate::markdown::{Container, Doc, Paragraph};
use urc_hir as hir;
use urc_hir::{DefId, DefKind};
use urc_span::{Span, SyntaxContext, source_map};
use urc_syntax::ast::{AttrKind, Attribute};
use urc_syntax::token::{AttrStyle, CommentKind};

const LINTS: &[LintId] = &[
    DOC_LAZY_CONTINUATION,
    DOC_OVERINDENTED_LIST_ITEMS,
    DOC_NESTED_REFDEFS,
    EMPTY_DOCS,
    NEEDLESS_DOCTEST_MAIN,
    TEST_ATTR_IN_DOCTEST,
    DOC_SUSPICIOUS_FOOTNOTES,
    DOC_MARKDOWN,
    DOC_COMMENT_DOUBLE_SPACE_LINEBREAKS,
    DOC_LINK_WITH_QUOTES,
];

pub fn check(cx: &mut EarlyCx<'_>, attributes: &[Attribute]) {
    if !attributes
        .iter()
        .any(|a| a.name().is_some_and(|name| name.as_str() == "doc"))
    {
        return;
    }
    tabs(cx, attributes);
    if outer_with_bang(cx, attributes) || !LINTS.iter().any(|&lint| cx.is_on(lint)) {
        return;
    }
    let Some(doc) = Doc::new(attributes) else {
        return;
    };
    if doc.is_empty() {
        let is_doc = |a: &&Attribute| {
            matches!(a.kind, AttrKind::DocComment(..))
                || a.name().is_some_and(|n| n.as_str() == "doc") && crate::attrs::value(a).is_some()
        };
        let mut docs = attributes.iter().filter(is_doc);
        if let Some(first) = docs.next() {
            let span = first.span.to(docs.next_back().unwrap_or(first).span);
            let finding = Finding::new(EMPTY_DOCS, span, "empty doc comment");
            cx.emit(finding.help("consider removing or filling it"));
        }
        return;
    }
    continuations(cx, &doc);
    for &(line, from, to, in_quote) in &doc.nested_definitions {
        if let Some(span) = doc.lines[line].span(from, to) {
            let place = if in_quote { "quote" } else { "list item" };
            let finding = Finding::new(
                DOC_NESTED_REFDEFS,
                span,
                format!("link reference defined in {place}"),
            )
            .suggest(
                "for an intra-doc link, add `[]` between the label and the colon",
                span.shrink_to_hi(),
                "[]",
                Applicability::Maybe,
            )
            .help("link definitions are not shown in rendered documentation");
            cx.emit(finding);
        }
    }
    code(cx, &doc);
    for paragraph in &doc.paragraphs {
        quoted_links(cx, &doc, paragraph);
        footnotes(cx, &doc, paragraph);
        breaks(cx, &doc, paragraph);
        markdown(cx, &doc, paragraph);
    }
}

fn tabs(cx: &mut EarlyCx<'_>, attributes: &[Attribute]) {
    if !cx.is_on(TABS_IN_DOC_COMMENTS) {
        return;
    }
    for attribute in attributes {
        let AttrKind::DocComment(_, text) = attribute.kind else {
            continue;
        };
        let text = text.as_str();
        let mut at = 0;
        while let Some(start) = text[at..].find('\t').map(|start| at + start) {
            let len = text[start..].bytes().take_while(|b| *b == b'\t').count();
            at = start + len;
            let lo = attribute.span.lo + 3 + start as u32;
            let span = Span {
                lo,
                hi: lo + len as u32,
                ..attribute.span
            };
            let finding = Finding::new(
                TABS_IN_DOC_COMMENTS,
                span,
                "using tabs in doc comments is not recommended",
            );
            let help = "consider using four spaces per tab";
            cx.emit(finding.suggest(help, span, "    ".repeat(len), Applicability::Maybe));
        }
    }
}

/// `///! text`
fn outer_with_bang(cx: &mut EarlyCx<'_>, attributes: &[Attribute]) -> bool {
    let edits: Vec<(Span, String)> = attributes
        .iter()
        .filter(|a| a.style == AttrStyle::Outer)
        .filter_map(|attribute| match attribute.kind {
            AttrKind::DocComment(kind, text) => {
                let text = text.as_str().strip_prefix('!')?;
                Some((
                    attribute.span,
                    match kind {
                        CommentKind::Line => format!("//!{text}"),
                        CommentKind::Block => format!("/*!{text}*/"),
                    },
                ))
            }
            _ => None,
        })
        .collect();
    let (Some(first), Some(last)) = (edits.first(), edits.last()) else {
        return false;
    };
    let message = "this is an outer doc comment and does not apply to the parent module or crate";
    let help = "use an inner doc comment to document the parent module or crate";
    let finding = Finding::new(SUSPICIOUS_DOC_COMMENTS, first.0.to(last.0), message);
    cx.emit(finding.suggest_all(help, edits, Applicability::Maybe));
    true
}

fn continuations(cx: &mut EarlyCx<'_>, doc: &Doc) {
    for next in &doc.continuations {
        let line = &doc.lines[next.line];
        let Some(span) = line.span(0, next.lead) else {
            continue;
        };
        let lead = &line.text[..next.lead];
        if next.containers.is_empty() || lead.contains('\t') {
            continue;
        }
        let marks = lead.matches('>').count();
        let quotes = next
            .containers
            .iter()
            .filter(|c| **c == Container::Quote)
            .count();
        if marks < quotes {
            let mut rest = lead;
            let mut at = span;
            let mut added = String::new();
            for container in &next.containers {
                let text = match container {
                    Container::Quote => "> ".to_owned(),
                    Container::Item(indent) => " ".repeat(*indent),
                };
                if let Some(after) = rest.strip_prefix(text.as_str()) {
                    (rest, at.lo) = (after, at.lo + text.len() as u32);
                } else if let (Container::Quote, Some(mark)) = (container, rest.find('>')) {
                    (rest, at.lo) = (&rest[mark + 1..], at.lo + mark as u32 + 1);
                } else {
                    added.push_str(&text);
                }
            }
            let finding = Finding::new(
                DOC_LAZY_CONTINUATION,
                span,
                "doc quote line without `>` marker",
            )
            .suggest(
                "add markers to start of line",
                at,
                added,
                Applicability::Exact,
            )
            .help("if this not intended to be a quote at all, escape it with `\\>`");
            cx.emit(finding);
            continue;
        }
        if marks != 0 && quotes != 0 {
            continue;
        }
        let spaces = lead.matches(' ').count();
        let wanted: usize = next
            .containers
            .iter()
            .map(|container| match container {
                Container::Item(indent) => *indent,
                Container::Quote => 0,
            })
            .sum();
        if spaces < wanted {
            let finding = Finding::new(
                DOC_LAZY_CONTINUATION,
                span,
                "doc list item without indentation",
            )
            .suggest(
                "indent this line",
                span.shrink_to_hi(),
                " ".repeat(wanted - spaces),
                Applicability::Maybe,
            )
            .help("if this is supposed to be its own paragraph, add a blank line");
            cx.emit(finding);
        } else if spaces > wanted {
            let text = " ".repeat(wanted);
            let help = format!("try using `{text}` ({wanted} spaces)");
            let finding = Finding::new(
                DOC_OVERINDENTED_LIST_ITEMS,
                span,
                "doc list item overindented",
            );
            cx.emit(finding.suggest(help, span, text, Applicability::Maybe));
        }
    }
}

/// Whether rustdoc runs a block of code: `(is Rust, is run)`.
fn tags(language: &str) -> (bool, bool) {
    let (mut is_rust, mut is_other, mut is_run) = (false, false, true);
    for tag in language
        .split([',', ' ', '\t'])
        .map(str::trim)
        .filter(|tag| !tag.is_empty())
    {
        match tag {
            "rust" | "should_panic" | "standalone_crate" => is_rust = true,
            "no_run" | "test_harness" => (is_rust, is_run) = (true, false),
            "ignore" | "compile_fail" => return (false, false),
            _ if tag.starts_with("ignore-") => return (false, false),
            _ if tag.starts_with("edition") => {}
            _ => is_other = true,
        }
    }
    (is_rust || !is_other, is_run)
}

fn code(cx: &mut EarlyCx<'_>, doc: &Doc) {
    for code in &doc.code {
        let (true, is_run) = tags(&code.language) else {
            continue;
        };
        let lines = &doc.lines[code.first..code.end];
        if is_run
            && let Some(line) = lines.iter().find(|line| line.text.trim() == "#[test]")
            && let Some(span) =
                line.span(line.text.find('#').unwrap_or(0), line.text.trim_end().len())
        {
            cx.emit(Finding::new(
                TEST_ATTR_IN_DOCTEST,
                span,
                "unit tests in doctest are not executed",
            ));
        }
        if !cx.is_on(NEEDLESS_DOCTEST_MAIN) {
            continue;
        }
        let text: Vec<&str> = lines.iter().map(|line| line.text.as_str()).collect();
        let text = text.join("\n");
        if is_only_main(&text)
            && let Some(line) = lines.iter().find(|line| line.text.contains("fn main"))
            && let Some(from) = line.text.find("fn main")
            && let Some(span) = line.span(from, from + "fn main".len())
        {
            cx.emit(Finding::new(
                NEEDLESS_DOCTEST_MAIN,
                span,
                "needless `fn main` in doctest",
            ));
        }
    }
}

/// Whether some code is nothing but `fn main() { … }`.
fn is_only_main(text: &str) -> bool {
    // Comments and what's in quotes doesn't count.
    let mut plain = String::new();
    let mut chars = text.chars().peekable();
    let mut before = ' ';
    while let Some(c) = chars.next() {
        match c {
            '/' if chars.peek() == Some(&'/') => {
                chars.by_ref().find(|c| *c == '\n');
                plain.push('\n');
            }
            '/' if chars.peek() == Some(&'*') => {
                let mut last = ' ';
                chars
                    .by_ref()
                    .find(|&c| std::mem::replace(&mut last, c) == '*' && c == '/');
            }
            '"' => {
                if before == '#' || before == 'r' {
                    // Raw strings aren't looked into.
                    return false;
                }
                while let Some(c) = chars.next() {
                    match c {
                        '\\' => drop(chars.next()),
                        '"' => break,
                        _ => {}
                    }
                }
                plain.push('"');
            }
            '\'' => {
                let ahead: Vec<char> = chars.clone().take(2).collect();
                if ahead.first() == Some(&'\\') || ahead.get(1) == Some(&'\'') {
                    let mut last = ' ';
                    chars.by_ref().find(|&c| {
                        c == '\'' && std::mem::replace(&mut last, c) != '\\' || {
                            last = c;
                            false
                        }
                    });
                }
                plain.push('\'');
            }
            c => plain.push(c),
        }
        before = c;
    }
    let squeezed = plain.split_whitespace().collect::<Vec<_>>().join(" ");
    let Some(rest) = squeezed.strip_prefix("fn main") else {
        return false;
    };
    let rest = rest
        .trim_start()
        .strip_prefix('(')
        .map(str::trim_start)
        .and_then(|rest| rest.strip_prefix(')'));
    let Some(rest) = rest.map(str::trim_start) else {
        return false;
    };
    let rest = match rest.strip_prefix("->") {
        Some(rest) => match rest.trim_start().strip_prefix("()") {
            Some(rest) => rest.trim_start(),
            None => return false,
        },
        None => rest,
    };
    let mut depth = 0;
    for (at, c) in rest.char_indices() {
        match c {
            '{' => depth += 1,
            '}' => depth -= 1,
            _ => {}
        }
        if depth == 0 {
            return at != 0 && rest[at + 1..].trim().is_empty();
        }
    }
    false
}

fn quoted_links(cx: &mut EarlyCx<'_>, doc: &Doc, paragraph: &Paragraph) {
    if !cx.is_on(DOC_LINK_WITH_QUOTES) {
        return;
    }
    for &(at, from) in &paragraph.lines {
        let line = &doc.lines[at];
        for quote in ['\'', '"'] {
            for (start, _) in line
                .text
                .match_indices(['['])
                .filter(|(start, _)| *start >= from)
            {
                let Some(label) = line.text[start + 1..].strip_prefix(quote) else {
                    continue;
                };
                let Some(len) = label
                    .find(']')
                    .filter(|&end| end > 1 && label[..end].ends_with(quote))
                else {
                    continue;
                };
                let is_code = line.text[..start].matches('`').count() % 2 == 1;
                let is_escaped = line.text[..start].ends_with('\\');
                if label[..len - 1].contains(quote) || is_code || is_escaped {
                    continue;
                }
                let Some(span) = line.span(start + 1, start + 2 + len) else {
                    continue;
                };
                let message = "possible intra-doc link using quotes instead of backticks";
                cx.emit(Finding::new(DOC_LINK_WITH_QUOTES, span, message));
            }
        }
    }
}

fn footnotes(cx: &mut EarlyCx<'_>, doc: &Doc, paragraph: &Paragraph) {
    if !cx.is_on(DOC_SUSPICIOUS_FOOTNOTES) {
        return;
    }
    for &(at, from) in &paragraph.lines {
        let line = &doc.lines[at];
        for (start, _) in line
            .text
            .match_indices("[^")
            .filter(|(start, _)| *start >= from)
        {
            let digits = line.text[start + 2..]
                .bytes()
                .take_while(u8::is_ascii_digit)
                .count();
            let end = start + 2 + digits;
            let after = &line.text.as_bytes()[end..];
            let is_escaped = start != 0 && line.text.as_bytes()[start - 1] == b'\\';
            let in_code = line.text[..start].matches('`').count() % 2 == 1;
            let label = &line.text[start + 1..end];
            if digits == 0
                || after.first() != Some(&b']')
                || after.get(1) == Some(&b':')
                || is_escaped
                || in_code
                || doc.definitions.iter().any(|(name, _)| name == label)
            {
                continue;
            }
            let Some(span) = line.span(start, end + 1) else {
                continue;
            };
            let end_of_line = line.span(line.text.len(), line.text.len()).unwrap_or(span);
            let finding = Finding::new(
                DOC_SUSPICIOUS_FOOTNOTES,
                span,
                "looks like a footnote ref, but has no matching footnote",
            );
            let text = format!("\n///\n/// [{label}]: <!-- description -->");
            cx.emit(finding.suggest(
                "add footnote definition",
                end_of_line,
                text,
                Applicability::Placeholders,
            ));
        }
    }
}

fn breaks(cx: &mut EarlyCx<'_>, doc: &Doc, paragraph: &Paragraph) {
    if !cx.is_on(DOC_COMMENT_DOUBLE_SPACE_LINEBREAKS) {
        return;
    }
    let mut spans = Vec::new();
    let mut whole = String::new();
    for &(at, from) in &paragraph.lines[..paragraph.lines.len() - 1] {
        let line = &doc.lines[at];
        let end = line.text.trim_end().len();
        whole.push_str(&line.text[from..]);
        // It could be in a piece of code or a link.
        let is_open = whole.matches('`').count() % 2 == 1
            || whole.matches('(').count() > whole.matches(')').count();
        if line.text[end..].starts_with("  ")
            && !is_open
            && let Some(span) = line.span(end, end + 2)
        {
            spans.push(span);
        }
    }
    if let Some(&first) = spans.first() {
        let message = "doc comment uses two spaces for a hard line break";
        let mut finding = Finding::new(DOC_COMMENT_DOUBLE_SPACE_LINEBREAKS, first, message);
        let edits = spans.iter().map(|&span| (span, "\\".to_owned())).collect();
        for &span in &spans[1..] {
            finding = finding.also(span, "");
        }
        cx.emit(finding.suggest_all(
            "replace this double space with a backslash: `\\`",
            edits,
            Applicability::Exact,
        ));
    }
}

/// The text of a paragraph, with what isn't plain text blanked out.
struct Plain {
    text: Vec<u8>,
    is_unbalanced: bool,
}

fn plain(doc: &Doc, whole: &str) -> Plain {
    let mut text = whole.as_bytes().to_vec();
    let blank = |text: &mut Vec<u8>, from: usize, to: usize| {
        text[from..to]
            .iter_mut()
            .filter(|b| **b != b'\n')
            .for_each(|b| *b = b' ');
    };
    let mut is_unbalanced = false;
    let mut at = 0;
    while at < text.len() {
        match text[at] {
            b'\\' => at += 2,
            b'`' => {
                let len = text[at..].iter().take_while(|b| **b == b'`').count();
                let mut end = at + len;
                let close = loop {
                    let Some(next) = text[end..].iter().position(|b| *b == b'`') else {
                        break None;
                    };
                    let run = text[end + next..]
                        .iter()
                        .take_while(|b| **b == b'`')
                        .count();
                    end += next + run;
                    if run == len {
                        break Some(end);
                    }
                };
                match close {
                    Some(end) => {
                        blank(&mut text, at, end);
                        at = end;
                    }
                    None => {
                        is_unbalanced = true;
                        at += len;
                    }
                }
            }
            b'<' if text
                .get(at + 1)
                .is_some_and(|b| b.is_ascii_alphabetic() || matches!(b, b'/' | b'!')) =>
            {
                match text[at..].iter().position(|b| *b == b'>') {
                    Some(len) => {
                        let mut end = at + len + 1;
                        let closes = match &text[at..end] {
                            tag if tag.starts_with(b"<code") => "</code",
                            tag if tag.starts_with(b"<q") => "</q",
                            _ => "",
                        };
                        if !closes.is_empty()
                            && let Some(close) = whole[end..].find(closes)
                        {
                            end += close;
                        }
                        blank(&mut text, at, end);
                        at = end;
                    }
                    None => at += 1,
                }
            }
            _ => at += 1,
        }
    }
    // Links: what they lead to, and what leads to a page of its own.
    let mut opens = Vec::new();
    let mut at = 0;
    while at < text.len() {
        match text[at] {
            b'\\' => at += 1,
            b'[' => opens.push(at),
            b']' => {
                let Some(open) = opens.pop() else {
                    at += 1;
                    continue;
                };
                // A footnote
                if text.get(open + 1) == Some(&b'^') {
                    blank(&mut text, open, at + 1);
                    at += 1;
                    continue;
                }
                let (end, target) = match text.get(at + 1) {
                    Some(b'(') => match text[at..].iter().position(|b| *b == b')') {
                        Some(len) => (at + len + 1, whole[at + 2..at + len].to_owned()),
                        None => (at + 1, String::new()),
                    },
                    Some(b'[') => match text[at + 1..].iter().position(|b| *b == b']') {
                        Some(len) => (at + len + 2, defined(doc, &whole[at + 2..at + 1 + len])),
                        None => (at + 1, String::new()),
                    },
                    _ => (at + 1, defined(doc, &whole[open + 1..at])),
                };
                blank(&mut text, at, end);
                if target.trim_start_matches('<').starts_with("http")
                    || target.trim() == whole[open + 1..at].trim() && !target.is_empty()
                {
                    blank(&mut text, open, at);
                }
                at = end;
                continue;
            }
            _ => {}
        }
        at += 1;
    }
    Plain {
        text,
        is_unbalanced,
    }
}

fn defined(doc: &Doc, label: &str) -> String {
    let label = label.replace('\n', " ");
    let is_it = |(name, _): &&(String, String)| name.eq_ignore_ascii_case(&label);
    doc.definitions
        .iter()
        .find(is_it)
        .map_or(String::new(), |(_, target)| target.clone())
}

fn markdown(cx: &mut EarlyCx<'_>, doc: &Doc, paragraph: &Paragraph) {
    if !cx.is_on(DOC_MARKDOWN) && !cx.is_on(DOC_LINK_WITH_QUOTES) {
        return;
    }
    let mut whole = String::new();
    // Where the lines start in it.
    let mut starts = Vec::new();
    for &(at, from) in &paragraph.lines {
        starts.push((whole.len(), at, from));
        whole.push_str(&doc.lines[at].text[from..]);
        whole.push('\n');
    }
    let place = |from: usize, to: usize| {
        let &(start, at, offset) = starts.iter().rev().find(|(start, ..)| *start <= from)?;
        doc.lines[at].span(from - start + offset, to - start + offset)
    };
    let plain = plain(doc, &whole);
    if plain.is_unbalanced {
        let (at, from) = paragraph.lines[0];
        let line = &doc.lines[at];
        let end = paragraph
            .lines
            .last()
            .and_then(|&(at, _)| doc.lines[at].span(0, doc.lines[at].text.len()));
        if let (Some(span), Some(end)) = (line.span(from, line.text.len()), end) {
            let finding = Finding::new(DOC_MARKDOWN, span.to(end), "backticks are unbalanced");
            cx.emit(finding.help("a backtick may be missing a pair"));
        }
        return;
    }
    let Ok(text) = String::from_utf8(plain.text) else {
        return;
    };
    let mut at = 0;
    for part in text.split(|c: char| c.is_whitespace() || c == '\'') {
        let from = at;
        at += part.len() + 1;
        // Only single bytes separate them, but for unusual spaces.
        if !text.is_char_boundary(at.min(text.len()))
            || text.get(from..from + part.len()) != Some(part)
        {
            return;
        }
        let trims = |c: char| !c.is_alphanumeric() && c != ':';
        let mut word = part.trim_end_matches(trims);
        if let Some(longer) = part.get(..word.len() + 2)
            && longer.ends_with("()")
        {
            word = longer;
        }
        let len = word.len();
        word = word.trim_start_matches(trims);
        if word.starts_with(':') && !word.starts_with("::") {
            word = word.trim_start_matches(':');
        }
        if word.ends_with(':') && !word.ends_with("::") {
            // `_emphasis_:`
            word = word.trim_end_matches(':').trim_end_matches('_');
        }
        let is_known = cx
            .inputs
            .conf
            .doc_valid_idents
            .iter()
            .any(|name| name == word);
        if is_known || word.chars().all(|c| c == ':') {
            continue;
        }
        let from = from + (len - word.len()).min(part.len());
        let Some(from) = part
            .find(word)
            .map(|found| from - (len - word.len()).min(part.len()) + found)
        else {
            continue;
        };
        let mut word = word;
        let mut open = word.matches('(').count() as i32 - word.matches(')').count() as i32;
        while open > 0
            && let Some(longer) = text.get(from..=from + word.len())
            && longer.ends_with(')')
        {
            word = longer;
            open -= 1;
        }
        let Some(span) = place(from, from + word.len()) else {
            continue;
        };
        if let Some((scheme, rest)) = word.split_once("://")
            && !scheme.is_empty()
            && scheme.bytes().all(|b| b.is_ascii_alphanumeric())
            && !rest.is_empty()
        {
            let message = "you should put bare URLs between `<`/`>` or make a proper Markdown link";
            cx.replace(DOC_MARKDOWN, span, message, "try", format!("<{word}>"));
            continue;
        }
        let has_underscore = word != "_" && !word.contains("\\_") && word.contains('_');
        let has_hyphen = word != "-" && word.contains('-');
        if paragraph.in_quote || has_underscore && has_hyphen {
            continue;
        }
        if has_underscore || word.contains("::") || is_camel_case(word) || word.ends_with("()") {
            let message = "item in documentation is missing backticks";
            cx.replace(DOC_MARKDOWN, span, message, "try", format!("`{word}`"));
        }
    }
}

fn is_camel_case(word: &str) -> bool {
    if word.starts_with(|c: char| c.is_ascii_digit() || c.is_ascii_lowercase()) {
        return false;
    }
    let is_upper = |text: &str| text.chars().all(|c| c.is_ascii_uppercase());
    let word = match (word.strip_suffix("es"), word.strip_suffix("ified")) {
        (Some(prefix), _) if is_upper(prefix) && prefix.ends_with(['S', 'X']) => prefix,
        (_, Some(prefix)) if is_upper(prefix) => prefix,
        _ => word.strip_suffix('s').unwrap_or(word),
    };
    word.chars().all(char::is_alphanumeric)
        && word.chars().filter(|c| c.is_uppercase()).count() > 1
        && word.chars().any(|c| c.is_lowercase())
}

// -------------------------------------------------------------------------------------------
// Around the comments

/// What a gap between an attribute and what it belongs to is checked with.
pub struct Placed<'a> {
    pub kind: &'a str,
    /// Where the item starts, after its attributes.
    pub start: Span,
    pub is_free: bool,
}

pub fn around(cx: &mut EarlyCx<'_>, attributes: &[Attribute], item: &Placed<'_>) {
    empty_lines(cx, attributes, item);
    if item.is_free {
        four_slashes(cx, attributes, item);
    }
}

fn empty_lines(cx: &mut EarlyCx<'_>, attributes: &[Attribute], item: &Placed<'_>) {
    if !(cx.is_on(EMPTY_LINE_AFTER_DOC_COMMENTS) || cx.is_on(EMPTY_LINE_AFTER_OUTER_ATTR))
        || item.start.from_expansion()
    {
        return;
    }
    let outer: Vec<&Attribute> = attributes
        .iter()
        .filter(|a| {
            a.style == AttrStyle::Outer && !a.span.from_expansion() && a.span.lo < item.start.lo
        })
        .filter(|a| a.name().is_none_or(|name| name.as_str() != "derive"))
        .collect();
    let mut found: Option<(&Attribute, Vec<Span>, bool)> = None;
    for (at, attribute) in outer.iter().enumerate() {
        let next = outer.get(at + 1).map_or(item.start, |next| next.span);
        if next.lo <= attribute.span.hi {
            continue;
        }
        let gap = Span {
            lo: attribute.span.hi,
            hi: next.lo,
            ..attribute.span
        };
        let text = cx.text(gap);
        let has_comment = crate::cx::has_comment(text);
        let mut rest = text.to_owned();
        for comment in crate::cx::comments(text) {
            rest = rest.replacen(comment, &"x".repeat(comment.len()), 1);
        }
        if rest.chars().any(|c| !c.is_whitespace() && c != 'x') {
            // Another attribute that didn't stay.
            continue;
        }
        let mut empty = Vec::new();
        let mut start = None;
        for (at, byte) in rest.bytes().enumerate() {
            match byte {
                b'\n' => {
                    if let Some(start) = start {
                        empty.push(Span {
                            lo: gap.lo + start,
                            hi: gap.lo + at as u32,
                            ..gap
                        });
                    }
                    start = Some(at as u32 + 1);
                }
                b' ' | b'\t' | b'\r' => {}
                _ => start = None,
            }
        }
        if empty.is_empty() {
            continue;
        }
        match &mut found {
            Some((_, spans, comments)) => {
                spans.extend(empty);
                *comments |= has_comment;
            }
            None => found = Some((attribute, empty, has_comment)),
        }
    }
    let Some((first, empty, _)) = found else {
        return;
    };
    let is_doc = matches!(first.kind, AttrKind::DocComment(..));
    let (lint, after, applies) = match is_doc {
        true => (
            EMPTY_LINE_AFTER_DOC_COMMENTS,
            "doc comment",
            "the comment documents this",
        ),
        false => (
            EMPTY_LINE_AFTER_OUTER_ATTR,
            "outer attribute",
            "the attribute applies to this",
        ),
    };
    let (lines, are, them) = if empty.len() > 1 {
        ("lines", "are", "them")
    } else {
        ("line", "is", "it")
    };
    let edits = empty
        .iter()
        .map(|span| {
            (
                Span {
                    lo: span.lo - 1,
                    ..*span
                },
                String::new(),
            )
        })
        .collect();
    let finding = Finding::new(
        lint,
        first.span.to(*empty.last().unwrap()),
        format!("empty {lines} after {after}"),
    )
    .also(item.start, format!("{applies} {}", item.kind))
    .suggest_all(
        format!("if the empty {lines} {are} unintentional, remove {them}"),
        edits,
        Applicability::Maybe,
    );
    cx.emit(finding);
}

fn four_slashes(cx: &mut EarlyCx<'_>, attributes: &[Attribute], item: &Placed<'_>) {
    if !cx.is_on(FOUR_FORWARD_SLASHES) || item.start.from_expansion() {
        return;
    }
    let start = attributes
        .iter()
        .filter(|a| a.style == AttrStyle::Outer && matches!(a.kind, AttrKind::DocComment(..)))
        .map(|a| a.span)
        .fold(item.start, |span, comment| {
            if comment.lo < span.lo {
                comment.to(span)
            } else {
                span
            }
        });
    let Some(file) = source_map().file_of(item.start.lo) else {
        return;
    };
    let (first, _) = file.line_col(item.start.lo);
    let mut whole = start;
    let mut edits = Vec::new();
    let lines = file.lines();
    for line in (0..first.saturating_sub(1)).rev() {
        let text = file.line_text(line + 1);
        let trimmed = text.trim();
        if !trimmed.is_empty() && !trimmed.starts_with("//") && !trimmed.starts_with("#[") {
            break;
        }
        if trimmed.starts_with("////") && !matches!(trimmed.as_bytes().get(4), Some(b'/' | b'!')) {
            let lo = file.start + lines[line];
            let end = lo + text.trim_end().len() as u32;
            let span = Span {
                lo,
                hi: end,
                ctxt: SyntaxContext::ROOT,
            };
            whole = span.to(whole);
            edits.push((span, text.trim_end().replacen("////", "///", 1)));
        }
    }
    if edits.is_empty() {
        return;
    }
    let message = "this item has comments with 4 forward slashes (`////`). These look like doc comments, but they aren't";
    let help = match edits.len() {
        1 => "make this a doc comment by removing one `/`",
        _ => "turn these into doc comments by removing one `/`",
    };
    cx.emit(
        Finding::new(FOUR_FORWARD_SLASHES, whole, message).suggest_all(
            help,
            edits,
            Applicability::Exact,
        ),
    );
}

// -------------------------------------------------------------------------------------------
// Sections

pub fn sections(cx: &Cx<'_>, item: &hir::Item) {
    let wanted = [
        MISSING_SAFETY_DOC,
        UNNECESSARY_SAFETY_DOC,
        MISSING_ERRORS_DOC,
        MISSING_PANICS_DOC,
    ];
    if !wanted.iter().any(|&lint| cx.wants(lint))
        || item.span.from_expansion() && !is_written(cx, item)
    {
        return;
    }
    let is_unsafe = match &item.kind {
        hir::ItemKind::Fn(f) => {
            if f.foreign
                || f.container.is_some_and(|of| {
                    matches!(cx.hir.def_kind(of), DefKind::Impl { of_trait: true })
                })
            {
                return;
            }
            f.sig.safety_unsafe
        }
        hir::ItemKind::Trait(t) => t.is_unsafe,
        _ => return,
    };
    if !cx.inputs.conf.check_private_items && (!cx.is_exported(item.def) || is_hidden(cx, item.def))
    {
        return;
    }
    let hir::ItemKind::Fn(f) = &item.kind else {
        let has_safety = |doc: Doc| doc.has_heading(SAFETY);
        let Some(has_safety) = Doc::new(cx.inputs.attributes_of(item.def))
            .filter(|doc| !doc.is_partial)
            .map(has_safety)
        else {
            return;
        };
        let (lint, message) = match (is_unsafe, has_safety) {
            (true, false) => (
                MISSING_SAFETY_DOC,
                "docs for unsafe trait missing `# Safety` section",
            ),
            (false, true) => (
                UNNECESSARY_SAFETY_DOC,
                "docs for safe trait have unnecessary `# Safety` section",
            ),
            _ => return,
        };
        cx.emit(Finding::new(lint, header(cx, item), message));
        return;
    };
    if cx.hir.name(item.def).as_str() == "main" && f.container.is_none() {
        return;
    }
    let Some(doc) = Doc::new(cx.inputs.attributes_of(item.def)).filter(|doc| !doc.is_partial)
    else {
        return;
    };
    let span = f.sig_span;
    match (is_unsafe, doc.has_heading(SAFETY)) {
        (true, false) => {
            cx.emit(Finding::new(
                MISSING_SAFETY_DOC,
                span,
                "unsafe function's docs are missing a `# Safety` section",
            ));
        }
        (false, true) => {
            let message = "safe function's docs have unnecessary `# Safety` section";
            cx.emit(Finding::new(UNNECESSARY_SAFETY_DOC, span, message));
        }
        _ => {}
    }
    if cx.wants(MISSING_ERRORS_DOC)
        && !doc.has_heading(&["Errors"])
        && f.sig.output.as_ref().is_some_and(|ty| {
            let ty = urc_ty::lower_ty::TyLowerer::new(cx.tcx, item.def).lower(ty);
            match ty.kind() {
                urc_ty::TyKind::Adt(_, args) if cx.is(ty, "Result") => args
                    .as_slice()
                    .get(1)
                    .and_then(|e| e.as_ty())
                    .is_some_and(|e| !e.is_never() && !cx.is(e, "Infallible")),
                _ => false,
            }
        })
    {
        let message = "docs for function returning `Result` missing `# Errors` section";
        cx.emit(Finding::new(MISSING_ERRORS_DOC, span, message));
    }
    if cx.wants(MISSING_PANICS_DOC)
        && !doc.has_heading(&["Panics"])
        && let Some(body) = f.body
        // Another body of a trait's method may not.
        && !f.container.is_some_and(|of| cx.hir.def_kind(of) == DefKind::Trait)
        && let Some(panic) = find_panic(cx, body)
    {
        let finding = Finding::new(
            MISSING_PANICS_DOC,
            span,
            "docs for function which may panic missing `# Panics` section",
        );
        cx.emit(finding.note_at(panic, "first possible panic found here"));
    }
}

const SAFETY: &[&str] = &[
    "Safety",
    "SAFETY",
    "Implementation safety",
    "Implementation Safety",
];

/// Items of `macro_rules` count, those of other macros don't.
fn is_written(cx: &Cx<'_>, item: &hir::Item) -> bool {
    crate::is_reportable(cx.inputs, item.span)
}

fn is_hidden(cx: &Cx<'_>, def: DefId) -> bool {
    std::iter::successors(Some(def), |&def| cx.hir.parent(def)).any(|def| {
        cx.inputs.attributes_of(def).iter().any(|attribute| {
            attribute.name().is_some_and(|name| name.as_str() == "doc")
                && crate::attrs::list(attribute)
                    .iter()
                    .any(|meta| meta.path == "hidden")
        })
    })
}

/// From the start of an item to its `{`.
fn header(cx: &Cx<'_>, item: &hir::Item) -> Span {
    let text = cx.snippet(item.span);
    let end = text
        .find('{')
        .map_or(text.len(), |end| text[..end].trim_end().len());
    Span {
        hi: item.span.lo + end as u32,
        ..item.span
    }
}

fn find_panic(cx: &Cx<'_>, id: hir::BodyId) -> Option<Span> {
    let body = cx.hir.body(id);
    let types = cx.tcx.typeck(id);
    body.exprs.iter().find_map(|e| {
        if e.span.from_expansion() {
            let mut call = e.span.ctxt.outer_expn().data();
            while call.call_site.from_expansion() {
                call = call.call_site.ctxt.outer_expn().data();
            }
            let is_panic = matches!(
                call.name.as_str(),
                "panic" | "assert" | "assert_eq" | "assert_ne"
            );
            return is_panic.then_some(call.call_site);
        }
        let hir::ExprKind::MethodCall {
            receiver, segment, ..
        } = &e.kind
        else {
            return None;
        };
        let is_panic = matches!(segment.ident.as_str(), "unwrap" | "expect")
            && matches!(
                cx.std_ty(cx.peel_refs(types.expr_ty(*receiver))),
                Some("Option" | "Result")
            );
        is_panic.then_some(e.span)
    })
}
