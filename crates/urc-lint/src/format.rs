//! Calls of the macros that format, as they are written.

use crate::cx::BodyCx;
use crate::tree::SpanExt;
use urc_hir::*;
use urc_span::Span;

/// `println!("{} {x:?}", a)`
pub struct Format<'a> {
    pub args: &'a FormatArgs,
    /// The macro that was called.
    pub name: &'static str,
    /// The whole call.
    pub call: Span,
    pub is_std: bool,
    /// The format string, if it's a literal, with what surrounds it.
    pub literal: Option<Literal>,
}

pub struct Literal {
    pub span: Span,
    pub text: &'static str,
    pub is_raw: bool,
    /// As many as there are placeholders in the template.
    pub holes: Vec<Hole>,
    /// The arguments of the macro, from the one before the literal.
    pub parts: Vec<Span>,
    /// Which one is the literal.
    pub index: usize,
}

/// `{0:>5}`
pub struct Hole {
    pub span: Span,
    /// Before the colon.
    pub argument: &'static str,
    /// The colon and what's after it.
    pub spec: &'static str,
}

impl Literal {
    /// The arguments after the format string.
    pub fn after(&self) -> &[Span] {
        &self.parts[self.index + 1..]
    }
}

impl<'a> BodyCx<'a> {
    pub fn format(&self, e: ExprId) -> Option<Format<'a>> {
        let ExprKind::FormatArgs(args) = self.kind(e) else { return None };
        let mut expn = args.span.ctxt.outer_expn().data();
        if expn.call_site.is_dummy() {
            return None;
        }
        while expn.call_site.from_expansion() {
            expn = expn.call_site.ctxt.outer_expn().data();
        }
        let call = expn.call_site;
        let holes = args.template.iter().filter(|piece| matches!(piece, FormatPiece::Placeholder { .. })).count();
        Some(Format {
            args,
            name: expn.name.as_str(),
            call,
            is_std: self.inputs.std_names.is_std_crate(expn.def_crate),
            literal: literal(call, self.snippet(call)).filter(|literal| literal.holes.len() == holes),
        })
    }

    /// The arguments of a function that formats: `format_args!(…)` in what a macro made.
    pub fn formats_in(&self, e: ExprId) -> Option<ExprId> {
        let mut found = None;
        crate::tree::any(self.body, e, &mut |e| {
            if found.is_none() && matches!(self.kind(e), ExprKind::FormatArgs(_)) {
                found = Some(e);
            }
            found.is_some()
        });
        found
    }
}

fn literal(call: Span, text: &'static str) -> Option<Literal> {
    let open = text.find('!')? + 1;
    let open = open + text[open..].find(['(', '[', '{'])? + 1;
    let inside = text.get(open..text.len() - 1)?;
    let spans = parts(inside);
    let span = |(lo, hi): (usize, usize)| call.with_lo(call.lo + (open + lo) as u32).with_hi(call.lo + (open + hi) as u32);
    let index = spans.iter().position(|&(lo, hi)| string_end(&inside[lo..hi]) == Some(hi - lo))?;
    let (lo, hi) = spans[index];
    let text = &inside[lo..hi];
    let is_raw = text.starts_with('r');
    let holes = holes(text, is_raw).into_iter().map(|(from, to)| {
        let hole = &text[from + 1..to - 1];
        let at = hole.find(':').unwrap_or(hole.len());
        Hole {
            span: span((lo + from, lo + to)),
            argument: hole[..at].trim(),
            spec: &hole[at..],
        }
    });
    let holes = holes.collect();
    Some(Literal {
        span: span((lo, hi)),
        text,
        is_raw,
        holes,
        parts: spans.into_iter().map(span).collect(),
        index,
    })
}

/// Where a string literal at the start of a text ends.
fn string_end(text: &str) -> Option<usize> {
    let hashes = match text.strip_prefix('r') {
        Some(rest) => rest.len() - rest.trim_start_matches('#').len(),
        None => 0,
    };
    let is_raw = text.starts_with('r');
    let start = usize::from(is_raw) + hashes;
    if text.as_bytes().get(start) != Some(&b'"') {
        return None;
    }
    if is_raw {
        let end = format!("\"{}", "#".repeat(hashes));
        return Some(start + 1 + text[start + 1..].find(&end)? + end.len());
    }
    let mut chars = text.char_indices().skip(start + 1);
    while let Some((at, c)) = chars.next() {
        match c {
            '\\' => {
                chars.next();
            }
            '"' => return Some(at + 1),
            _ => {}
        }
    }
    None
}

/// Splits the arguments of a call at the commas between them.
pub fn parts(text: &str) -> Vec<(usize, usize)> {
    let mut parts = Vec::new();
    let mut push = |from: usize, to: usize| {
        let part = &text[from..to];
        let start = from + without_comments(part);
        let end = from + part.trim_end().len();
        if start < end {
            parts.push((start, end));
        }
    };
    let bytes = text.as_bytes();
    let (mut at, mut start, mut depth) = (0, 0, 0);
    while at < bytes.len() {
        let rest = &text[at..];
        let is_start = at == 0 || !(bytes[at - 1].is_ascii_alphanumeric() || bytes[at - 1] == b'_');
        match bytes[at] {
            b'"' => {
                at += string_end(rest).unwrap_or(1);
                continue;
            }
            b'r' if is_start && string_end(rest).is_some() => {
                at += string_end(rest).unwrap_or(1);
                continue;
            }
            // A character, not a lifetime.
            b'\'' => {
                let mut chars = rest.char_indices().skip(1);
                let end = match chars.next() {
                    Some((_, '\\')) => rest[3.min(rest.len())..].find('\'').map(|end| end + 4),
                    Some((_, _)) => match chars.next() {
                        Some((end, '\'')) => Some(end + 1),
                        _ => None,
                    },
                    None => None,
                };
                at += end.unwrap_or(1);
                continue;
            }
            b'/' if rest.starts_with("//") => {
                at += rest.find('\n').unwrap_or(rest.len());
                continue;
            }
            b'/' if rest.starts_with("/*") => {
                at += rest.find("*/").map_or(rest.len(), |end| end + 2);
                continue;
            }
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth -= 1,
            b',' if depth == 0 => {
                push(start, at);
                start = at + 1;
            }
            _ => {}
        }
        at += 1;
    }
    push(start, text.len());
    parts
}

fn without_comments(text: &str) -> usize {
    let mut at = 0;
    loop {
        let rest = &text[at..];
        let trimmed = rest.trim_start();
        at += rest.len() - trimmed.len();
        if trimmed.starts_with("//") {
            at += trimmed.find('\n').unwrap_or(trimmed.len());
        } else if trimmed.starts_with("/*") {
            at += trimmed.find("*/").map_or(trimmed.len(), |end| end + 2);
        } else {
            return at;
        }
    }
}

/// The placeholders of a format string, with their braces.
fn holes(text: &str, is_raw: bool) -> Vec<(usize, usize)> {
    let bytes = text.as_bytes();
    let mut holes = Vec::new();
    let mut at = 0;
    while at < bytes.len() {
        match bytes[at] {
            b'\\' if !is_raw => {
                at += 1;
                if bytes.get(at..at + 2) == Some(b"u{") {
                    at += text[at..].find('}').unwrap_or(0);
                }
            }
            b'{' if bytes.get(at + 1) == Some(&b'{') => at += 1,
            b'{' => {
                let Some(end) = text[at..].find('}') else { break };
                holes.push((at, at + end + 1));
                at += end;
            }
            _ => {}
        }
        at += 1;
    }
    holes
}

#[cfg(test)]
mod tests {
    use super::{holes, parts};

    fn split(text: &str) -> Vec<&str> {
        parts(text).into_iter().map(|(lo, hi)| &text[lo..hi]).collect()
    }

    #[test]
    fn splits_arguments() {
        assert_eq!(split(r#" w, "a, {}", f(1, 2), ',', x "#), ["w", r#""a, {}""#, "f(1, 2)", "','", "x"]);
        assert_eq!(split("r#\"a\", \"#, // no, really\n b::<'a>(), '\\'', /* , */ c,"), ["r#\"a\", \"#", "b::<'a>()", "'\\''", "c"]);
        assert!(split("  ").is_empty());
    }

    #[test]
    fn finds_placeholders() {
        let found = |text: &str| holes(text, false).into_iter().map(|(lo, hi)| text[lo..hi].to_owned()).collect::<Vec<_>>();
        assert_eq!(found(r#""{} {{no}} \u{61} {x:>5}""#), ["{}", "{x:>5}"]);
    }
}
