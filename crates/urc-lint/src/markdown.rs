//! The documentation of an item, and as much of its Markdown as rules need: which lines
//! continue a paragraph, and in what; headings; code.

use urc_span::{Span, SyntaxContext, source_map};
use urc_syntax::ast::{AttrArgs, AttrKind, Attribute};
use urc_syntax::token::CommentKind;

pub struct Line {
    pub text: String,
    /// Where the text starts, if it's in a line comment that somebody wrote there.
    pub start: Option<Span>,
}

impl Line {
    /// The place of some of the text.
    pub fn span(&self, from: usize, to: usize) -> Option<Span> {
        let start = self.start?;
        Some(Span {
            lo: start.lo + from as u32,
            hi: start.lo + to as u32,
            ..start
        })
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Container {
    Quote,
    /// An item of a list, with how far what's in it is indented.
    Item(usize),
}

/// A line of a paragraph other than its first.
pub struct Continuation {
    pub line: usize,
    /// How much comes before the text.
    pub lead: usize,
    pub containers: Vec<Container>,
}

/// A paragraph or heading: its lines, and where the text starts in them.
pub struct Paragraph {
    pub lines: Vec<(usize, usize)>,
    pub in_quote: bool,
    pub is_heading: bool,
}

pub struct Code {
    pub language: String,
    /// The first line of the code and the one after the last.
    pub first: usize,
    pub end: usize,
}

#[derive(Default)]
pub struct Doc {
    pub lines: Vec<Line>,
    pub continuations: Vec<Continuation>,
    pub paragraphs: Vec<Paragraph>,
    pub code: Vec<Code>,
    /// `- [x]: y`: the line, where `[x]` is, and whether it's in a quote.
    pub nested_definitions: Vec<(usize, usize, usize, bool)>,
    /// `[x]: y`
    pub definitions: Vec<(String, String)>,
    /// Whether a macro makes some of it, so that not all of it is known.
    pub is_partial: bool,
}

/// `#[doc = concat!(…)]`, which urc doesn't expand but leaves empty.
fn is_macro_value(attribute: &Attribute) -> bool {
    crate::attrs::value(attribute).is_none_or(|text| text.as_str().is_empty())
        && matches!(&attribute.kind, AttrKind::Normal(item) if matches!(&item.args, AttrArgs::Eq(_, value)
            if !source_map().snippet(value.span).unwrap_or_default().ends_with(['"', '#'])))
}

impl Doc {
    /// Nothing for what's hidden from the documentation.
    pub fn new(attributes: &[Attribute]) -> Option<Doc> {
        let mut doc = Doc::default();
        for attribute in attributes {
            if attribute.name().is_none_or(|name| name.as_str() != "doc") {
                continue;
            }
            match &attribute.kind {
                AttrKind::DocComment(CommentKind::Line, text) => {
                    let span = attribute.span;
                    let is_there = !span.from_expansion() && span.ctxt == SyntaxContext::ROOT;
                    let start = is_there.then(|| Span {
                        lo: span.lo + 3,
                        ..span
                    });
                    doc.lines.push(Line {
                        text: text.as_str().to_owned(),
                        start,
                    });
                }
                AttrKind::DocComment(CommentKind::Block, text) => {
                    let span = attribute.span;
                    let text = text.as_str();
                    let is_there = !span.from_expansion() && span.ctxt == SyntaxContext::ROOT;
                    let has_stars = text
                        .lines()
                        .skip(1)
                        .all(|line| line.trim_start().starts_with('*') || line.trim().is_empty());
                    for (at, line) in text.split('\n').enumerate() {
                        let plain = match line.trim_start().strip_prefix('*') {
                            Some(plain) if has_stars && at != 0 => plain,
                            _ => line,
                        };
                        let offset = plain.as_ptr() as usize - text.as_ptr() as usize;
                        let lo = span.lo + 3 + offset as u32;
                        let start = is_there.then_some(Span { lo, ..span });
                        doc.lines.push(Line {
                            text: plain.trim_end_matches('\r').to_owned(),
                            start,
                        });
                    }
                }
                AttrKind::Normal(_) => {
                    if is_macro_value(attribute) {
                        doc.is_partial = true;
                        doc.lines.push(Line {
                            text: "…".to_owned(),
                            start: None,
                        });
                    } else if let Some(text) = crate::attrs::value(attribute) {
                        let lines = text.as_str().split('\n');
                        doc.lines.extend(lines.map(|line| Line {
                            text: line.to_owned(),
                            start: None,
                        }));
                    } else if crate::attrs::list(attribute)
                        .iter()
                        .any(|meta| meta.path == "hidden")
                    {
                        return None;
                    }
                }
            }
        }
        let is_blank = |line: &&mut Line| !line.text.trim().is_empty();
        let indent = |line: &Line| line.text.len() - line.text.trim_start_matches(' ').len();
        let least = doc
            .lines
            .iter_mut()
            .filter(is_blank)
            .map(|line| indent(line))
            .min()
            .unwrap_or(0);
        for line in &mut doc.lines {
            let least = least.min(indent(line));
            line.text.drain(..least);
            if let Some(start) = &mut line.start {
                start.lo += least as u32;
            }
        }
        doc.parse();
        Some(doc)
    }

    pub fn is_empty(&self) -> bool {
        self.lines.iter().all(|line| line.text.trim().is_empty())
    }

    pub fn has_heading(&self, names: &[&str]) -> bool {
        self.paragraphs.iter().filter(|p| p.is_heading).any(|p| {
            let (line, from) = p.lines[0];
            names.contains(
                &self.lines[line].text[from..]
                    .trim()
                    .trim_end_matches('#')
                    .trim(),
            )
        })
    }

    fn parse(&mut self) {
        let lines = std::mem::take(&mut self.lines);
        let mut containers: Vec<Container> = Vec::new();
        let mut leaf = Leaf::None;
        for (at, line) in lines.iter().enumerate() {
            let text = line.text.as_str();
            let (matched, mut pos) = enter(text, &containers);
            if let Leaf::Fence { mark, len, depth } = leaf {
                if matched >= depth {
                    let rest = text[pos..].trim();
                    if rest.len() >= len && rest.bytes().all(|b| b == mark) {
                        leaf = Leaf::None;
                        self.code.last_mut().unwrap().end = at;
                    } else {
                        self.code.last_mut().unwrap().end = at + 1;
                    }
                    continue;
                }
                leaf = Leaf::None;
            }
            if text[pos..].trim().is_empty() {
                if let Some(quote) = containers[matched..]
                    .iter()
                    .position(|c| *c == Container::Quote)
                {
                    containers.truncate(matched + quote);
                }
                leaf = Leaf::None;
                continue;
            }
            if matches!(leaf, Leaf::Html | Leaf::Note) && matched == containers.len() {
                continue;
            }
            let in_paragraph = leaf == Leaf::Paragraph;
            let after_item = matches!(containers.get(matched), Some(Container::Item(_)));
            let block = Block::of(&text[pos..], in_paragraph, after_item);
            if in_paragraph && block.is_none() {
                let lead = text.len() - text[pos..].trim_start().len();
                let trimmed = text[lead..].trim_end();
                let last = self.paragraphs.last_mut().unwrap();
                if matched == containers.len()
                    && trimmed.bytes().all(|b| b == b'=' || b == b'-')
                    && is_run(trimmed)
                {
                    last.is_heading = true;
                    leaf = Leaf::None;
                } else if last.lines.len() == 1 && is_table_rule(trimmed) {
                    self.paragraphs.pop();
                    leaf = Leaf::Table;
                } else {
                    last.lines.push((at, lead));
                    self.continuations.push(Continuation {
                        line: at,
                        lead,
                        containers: containers.clone(),
                    });
                }
                continue;
            }
            if leaf == Leaf::Table && block.is_none() && matched == containers.len() {
                continue;
            }
            containers.truncate(matched);
            leaf = Leaf::None;
            let mut block = block;
            let mut is_first = false;
            loop {
                let rest = &text[pos..];
                let lead = rest.len() - rest.trim_start().len();
                match block {
                    Some(Block::Quote) => {
                        containers.push(Container::Quote);
                        pos += lead + 1;
                    }
                    Some(Block::Item(marker)) => {
                        let after = &rest[lead + marker..];
                        let spaces = after.len() - after.trim_start().len();
                        let spaces = if after.trim().is_empty() || spaces > 4 {
                            1
                        } else {
                            spaces
                        };
                        containers.push(Container::Item(lead + marker + spaces));
                        pos = (pos + lead + marker + spaces).min(text.len());
                    }
                    Some(Block::Heading(level)) => {
                        let from = text.len() - text[pos + lead + level..].trim_start().len();
                        self.paragraphs.push(Paragraph {
                            lines: vec![(at, from)],
                            in_quote: false,
                            is_heading: true,
                        });
                        break;
                    }
                    Some(Block::Fence(mark, len)) => {
                        leaf = Leaf::Fence {
                            mark,
                            len,
                            depth: containers.len(),
                        };
                        self.code.push(Code {
                            language: rest[lead + len..].trim().to_owned(),
                            first: at + 1,
                            end: at + 1,
                        });
                        break;
                    }
                    Some(Block::Rule) => break,
                    Some(Block::Html) => {
                        leaf = Leaf::Html;
                        break;
                    }
                    None if rest.trim().is_empty() || lead >= 4 => break,
                    None => {
                        let from = pos + lead;
                        match definition(&text[from..]) {
                            Some((label, _)) if label.starts_with('^') => {
                                self.definitions.push((label.to_owned(), String::new()));
                                leaf = Leaf::Note;
                            }
                            // What it leads to is on the next line.
                            Some((label, ""))
                                if lines.get(at + 1).is_some_and(|next| {
                                    !next.text.trim().is_empty() && !next.text.trim().contains(' ')
                                }) =>
                            {
                                let target = lines[at + 1].text.trim().to_owned();
                                self.definitions.push((label.to_owned(), target));
                                leaf = Leaf::Note;
                            }
                            Some((label, target)) if !target.is_empty() => {
                                self.definitions.push((label.to_owned(), target.to_owned()));
                                if let Some(last) = containers.last()
                                    && is_first
                                {
                                    let is_quote = *last == Container::Quote;
                                    self.nested_definitions.push((
                                        at,
                                        from,
                                        from + label.len() + 2,
                                        is_quote,
                                    ));
                                }
                            }
                            _ => {
                                self.paragraphs.push(Paragraph {
                                    lines: vec![(at, from)],
                                    in_quote: containers.contains(&Container::Quote),
                                    is_heading: false,
                                });
                                leaf = Leaf::Paragraph;
                            }
                        }
                        break;
                    }
                }
                is_first = true;
                block = Block::of(&text[pos..], false, false);
                // Past the space after `>`.
                if block.is_none()
                    && containers.last() == Some(&Container::Quote)
                    && text[pos..].starts_with(' ')
                {
                    pos += 1;
                }
            }
        }
        self.lines = lines;
    }
}

/// `[label]: target`
fn definition(text: &str) -> Option<(&str, &str)> {
    let (label, rest) = text.strip_prefix('[')?.split_once("]:")?;
    let target = rest
        .trim()
        .split_once(' ')
        .map_or("", |(_, title)| title.trim());
    let is_title =
        target.is_empty() || target.starts_with(['"', '\'', '(']) || label.starts_with('^');
    let is_label = is_title && !label.contains(['[', ']']) && !label.trim().is_empty();
    is_label.then(|| (label, rest.trim()))
}

/// `----`
fn is_run(text: &str) -> bool {
    text.bytes().all(|b| Some(b) == text.bytes().next())
}

fn is_table_rule(text: &str) -> bool {
    text.contains('-')
        && text.contains('|')
        && text.bytes().all(|b| matches!(b, b'|' | b'-' | b':' | b' '))
}

/// How many of the containers go on in a line, and where what's in them starts.
fn enter(text: &str, containers: &[Container]) -> (usize, usize) {
    let mut pos = 0;
    for (at, container) in containers.iter().enumerate() {
        let rest = &text[pos..];
        let spaces = rest.len() - rest.trim_start_matches(' ').len();
        match container {
            Container::Quote if spaces < 4 && rest[spaces..].starts_with('>') => {
                pos += spaces + 1;
                pos += text[pos..].starts_with(' ') as usize;
            }
            Container::Item(indent) if spaces >= *indent => pos += indent,
            Container::Item(_) if rest.trim().is_empty() => {}
            _ => return (at, pos),
        }
    }
    (containers.len(), pos)
}

#[derive(Clone, Copy, PartialEq)]
enum Leaf {
    None,
    Paragraph,
    Fence {
        mark: u8,
        len: usize,
        depth: usize,
    },
    Html,
    Table,
    /// `[^1]: text`
    Note,
}

/// What starts at a line.
#[derive(Clone, Copy, PartialEq)]
enum Block {
    Quote,
    /// With the length of the marker.
    Item(usize),
    Heading(usize),
    Fence(u8, usize),
    Rule,
    Html,
}

const HTML_BLOCKS: &[&str] = &[
    "address",
    "article",
    "aside",
    "base",
    "blockquote",
    "body",
    "center",
    "details",
    "dialog",
    "dd",
    "dir",
    "div",
    "dl",
    "dt",
    "fieldset",
    "figcaption",
    "figure",
    "footer",
    "form",
    "h1",
    "h2",
    "h3",
    "h4",
    "h5",
    "h6",
    "head",
    "header",
    "hr",
    "html",
    "iframe",
    "li",
    "link",
    "main",
    "menu",
    "nav",
    "ol",
    "optgroup",
    "option",
    "p",
    "param",
    "pre",
    "script",
    "section",
    "style",
    "summary",
    "table",
    "tbody",
    "td",
    "textarea",
    "tfoot",
    "th",
    "thead",
    "title",
    "tr",
    "track",
    "ul",
];

impl Block {
    /// `in_paragraph`: whether it'd have to end a paragraph, which not everything does.
    /// `after_item`: whether it could follow an item of a list.
    fn of(text: &str, in_paragraph: bool, after_item: bool) -> Option<Block> {
        let trimmed = text.trim_start_matches(' ');
        if text.len() - trimmed.len() >= 4 {
            return None;
        }
        let first = trimmed.bytes().next()?;
        let run = trimmed.len() - trimmed.trim_start_matches(first as char).len();
        match first {
            b'>' => return Some(Block::Quote),
            b'#' if run <= 6 && matches!(trimmed.as_bytes().get(run), None | Some(b' ')) => {
                return Some(Block::Heading(run));
            }
            b'`' | b'~' if run >= 3 => {
                let is_fence = first == b'~' || !trimmed[run..].contains('`');
                return is_fence.then_some(Block::Fence(first, run));
            }
            b'-' | b'*' | b'_' => {
                let marks: Vec<u8> = trimmed.bytes().filter(|b| *b != b' ').collect();
                let is_underline = in_paragraph
                    && first == b'-'
                    && !trimmed.trim_end().contains(' ')
                    && !after_item;
                if marks.len() >= 3 && marks.iter().all(|&b| b == first) {
                    return (!is_underline).then_some(Block::Rule);
                }
            }
            b'<' => {
                let name = trimmed[1..].trim_start_matches('/');
                let end = name
                    .find(|c: char| !c.is_ascii_alphanumeric())
                    .unwrap_or(name.len());
                let is_block = trimmed.starts_with("<!--")
                    || HTML_BLOCKS.contains(&name[..end].to_lowercase().as_str());
                let is_alone = !in_paragraph
                    && trimmed.trim_end().ends_with('>')
                    && trimmed.matches('>').count() == 1
                    && !name[..end].is_empty()
                    && !trimmed.contains("://");
                return (is_block || is_alone).then_some(Block::Html);
            }
            _ => {}
        }
        let marker = match first {
            b'-' | b'*' | b'+' => 1,
            b'0'..=b'9' => {
                let digits = trimmed.bytes().take_while(u8::is_ascii_digit).count();
                let is_marker =
                    digits < 10 && matches!(trimmed.as_bytes().get(digits), Some(b'.' | b')'));
                let can_start = !in_paragraph || after_item || &trimmed[..digits] == "1";
                if !is_marker || !can_start {
                    return None;
                }
                digits + 1
            }
            _ => return None,
        };
        let after = &trimmed[marker..];
        let is_item = after.starts_with(' ') || after.is_empty();
        (is_item && !(in_paragraph && !after_item && after.trim().is_empty()))
            .then_some(Block::Item(marker))
    }
}
