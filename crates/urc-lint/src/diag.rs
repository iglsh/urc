//! Findings, and how they are printed: like rustc's, as text and as its JSON.

use crate::lint::LintId;
use crate::lint::levels::{Resolved, Source};
use crate::lint::{Group, Level};
use serde_json::{Value, json};
use std::fmt::Write;
use urc_span::{Diag, SourceFile, Span, render_human, source_map};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Applicability {
    /// `--fix` can apply it.
    Exact,
    /// It compiles, but may mean something else.
    Maybe,
    /// It has parts to fill in.
    Placeholders,
    Unspecified,
}

impl Applicability {
    fn name(self) -> &'static str {
        match self {
            Applicability::Exact => "MachineApplicable",
            Applicability::Maybe => "MaybeIncorrect",
            Applicability::Placeholders => "HasPlaceholders",
            Applicability::Unspecified => "Unspecified",
        }
    }
}

#[derive(Clone, Debug)]
pub enum Child {
    Note(String),
    Help(String),
    SpanNote(Span, String),
    Suggestion {
        message: String,
        edits: Vec<(Span, String)>,
        applicability: Applicability,
    },
}

/// What a rule found.
#[derive(Debug)]
#[must_use = "a finding has to be reported"]
pub struct Finding {
    pub lint: LintId,
    pub span: Span,
    pub message: String,
    pub label: String,
    pub labels: Vec<(Span, String)>,
    pub children: Vec<Child>,
}

impl Finding {
    pub fn new(lint: LintId, span: Span, message: impl Into<String>) -> Finding {
        Finding {
            lint,
            span,
            message: message.into(),
            label: String::new(),
            labels: Vec::new(),
            children: Vec::new(),
        }
    }

    pub fn label(mut self, label: impl Into<String>) -> Finding {
        self.label = label.into();
        self
    }

    pub fn also(mut self, span: Span, label: impl Into<String>) -> Finding {
        self.labels.push((span, label.into()));
        self
    }

    pub fn note(mut self, note: impl Into<String>) -> Finding {
        self.children.push(Child::Note(note.into()));
        self
    }

    pub fn help(mut self, help: impl Into<String>) -> Finding {
        self.children.push(Child::Help(help.into()));
        self
    }

    pub fn note_at(mut self, span: Span, note: impl Into<String>) -> Finding {
        self.children.push(Child::SpanNote(span, note.into()));
        self
    }

    pub fn suggest(
        self,
        message: impl Into<String>,
        span: Span,
        text: impl Into<String>,
        applicability: Applicability,
    ) -> Finding {
        self.suggest_all(message, vec![(span, text.into())], applicability)
    }

    pub fn suggest_all(
        mut self,
        message: impl Into<String>,
        edits: Vec<(Span, String)>,
        applicability: Applicability,
    ) -> Finding {
        // Text of a macro's definition can't be changed for one of its uses.
        let ctxt = self.span.ctxt;
        let edits_source = |(span, _): &(Span, String)| span.ctxt == ctxt && !span.is_dummy();
        if edits.iter().all(edits_source) {
            // Nobody wants to lose what's in a comment.
            let loses_comment = |(span, text): &(Span, String)| {
                let old = source_map().snippet(*span).unwrap_or_default();
                crate::cx::comments(old)
                    .iter()
                    .any(|comment| !text.contains(comment))
            };
            let applicability = match applicability {
                Applicability::Exact if edits.iter().any(loses_comment) => Applicability::Maybe,
                applicability => applicability,
            };
            self.children.push(Child::Suggestion {
                message: message.into(),
                edits,
                applicability,
            });
        }
        self
    }
}

/// A finding with the level it's reported at.
pub struct Report {
    pub finding: Finding,
    pub level: Resolved,
}

impl Report {
    pub fn is_error(&self) -> bool {
        self.level.level >= Level::Deny
    }

    fn level_name(&self) -> &'static str {
        if self.is_error() { "error" } else { "warning" }
    }

    /// In the order in which people read the source.
    pub fn position(&self) -> (u32, u32, LintId) {
        let span = shown(self.finding.span);
        (span.lo, span.hi, self.finding.lint)
    }

    /// Says where the level comes from, as rustc does the first time it comes from there.
    pub fn explain_level(&mut self) {
        let name = self.finding.lint.full_name();
        let dashed = name.replace('_', "-");
        let level = self.level.level;
        let mut notes = Vec::new();
        match &self.level.source {
            Source::Default => notes.push(Child::Note(format!(
                "`#[{}({name})]` on by default",
                if level >= Level::Deny { "deny" } else { "warn" }
            ))),
            Source::Flag(flag, flag_level) => {
                let flag = flag.replace('_', "-");
                let option = flag_level.flag();
                if flag == dashed {
                    notes.push(Child::Note(format!(
                        "requested on the command line with `{option} {dashed}`"
                    )));
                } else {
                    notes.push(Child::Note(format!(
                        "`{option} {dashed}` implied by `{option} {flag}`"
                    )));
                    notes.push(Child::Help(format!(
                        "to override `{option} {flag}` add `#[allow({name})]`"
                    )));
                }
            }
            Source::Attribute(span, written, reason) => {
                if let Some(reason) = reason {
                    notes.push(Child::Note(reason.to_string()));
                }
                notes.push(Child::SpanNote(
                    *span,
                    "the lint level is defined here".to_owned(),
                ));
                if *written != name {
                    notes.push(Child::Note(format!(
                        "`#[{}({name})]` implied by `#[{0}({written})]`",
                        level.name()
                    )));
                }
            }
        }
        let suggestions = |child: &Child| matches!(child, Child::Suggestion { .. });
        let children = &mut self.finding.children;
        let at = children.iter().position(suggestions);
        let at = at.unwrap_or(children.len());
        children.splice(at..at, notes);
    }

    pub fn render(&self, color: bool) -> String {
        let finding = &self.finding;
        let mut diag = match self.is_error() {
            true => Diag::error(finding.message.clone()),
            false => Diag::warning(finding.message.clone()),
        };
        diag = diag.span(shown(finding.span), finding.label.clone());
        for (span, label) in &finding.labels {
            diag = diag.label(shown(*span), label.clone());
        }
        let mut later = Vec::new();
        for child in &finding.children {
            match child {
                Child::Note(note) => diag = diag.note(note.clone()),
                Child::Help(help) => diag = diag.help(help.clone()),
                child => later.push(child),
            }
        }
        let mut text = render_human(&diag, color);
        for child in later {
            let part = match child {
                Child::SpanNote(span, note) => {
                    let note = Diag::new(urc_span::Level::Note, note.clone());
                    render_human(&note.span(shown(*span), ""), color)
                }
                Child::Suggestion { message, edits, .. } => {
                    render_suggestion(message, edits, color)
                }
                _ => continue,
            };
            text.truncate(text.trim_end_matches('\n').len() + 1);
            text.push_str(&part);
        }
        text
    }

    /// rustc's `--error-format=json`.
    pub fn json(&self, color: bool) -> Value {
        let finding = &self.finding;
        let mut spans = vec![span_json(finding.span, true, Some(&finding.label), None)];
        for (span, label) in &finding.labels {
            spans.push(span_json(*span, false, Some(label), None));
        }
        let children: Vec<Value> = (finding.children.iter())
            .map(|child| {
                let (level, message, spans) = match child {
                    Child::Note(note) => ("note", note, Vec::new()),
                    Child::Help(help) => ("help", help, Vec::new()),
                    Child::SpanNote(span, note) => {
                        ("note", note, vec![span_json(*span, true, None, None)])
                    }
                    Child::Suggestion {
                        message,
                        edits,
                        applicability,
                    } => {
                        let edits = edits.iter().map(|(span, text)| {
                            span_json(*span, true, None, Some((text, *applicability)))
                        });
                        ("help", message, edits.collect())
                    }
                };
                json!({
                    "message": message, "code": null, "level": level, "spans": spans,
                    "children": [], "rendered": null,
                })
            })
            .collect();
        json!({
            "$message_type": "diagnostic",
            "message": finding.message,
            "code": { "code": finding.lint.full_name(), "explanation": null },
            "level": self.level_name(),
            "spans": spans,
            "children": children,
            "rendered": self.render(color),
        })
    }
}

/// Where a span is shown: where the macro was called, for text that isn't in a file.
fn shown(mut span: Span) -> Span {
    while let Some(file) = source_map().file_of(span.lo) {
        // Macros can put together what's from several files.
        if file.path.is_some() && (span.lo..=file.end()).contains(&span.hi) {
            break;
        }
        let origin = span.ctxt.outer_expn().data().call_site;
        if origin.is_dummy() || origin == span {
            break;
        }
        span = origin;
    }
    span
}

/// The offset in the file as it is on disk, which can have a byte order mark and `\r\n`.
fn offset_on_disk(file: &SourceFile, position: u32) -> usize {
    let offset = (position.saturating_sub(file.start) as usize).min(file.src.len());
    let Some(raw) = file
        .path
        .as_ref()
        .and_then(|path| std::fs::metadata(path).ok())
    else {
        return offset;
    };
    if raw.len() as usize == file.src.len() {
        return offset;
    }
    let Some(raw) = (file.path.as_ref()).and_then(|path| std::fs::read(path).ok()) else {
        return offset;
    };
    let mut at = if raw.starts_with(b"\xEF\xBB\xBF") {
        3
    } else {
        0
    };
    let mut left = offset;
    while left > 0 && at < raw.len() {
        if !raw[at..].starts_with(b"\r\n") {
            left -= 1;
        }
        at += 1;
    }
    at
}

fn span_json(
    span: Span,
    primary: bool,
    label: Option<&str>,
    suggestion: Option<(&str, Applicability)>,
) -> Value {
    let span = shown(span);
    let Some(file) = source_map().file_of(span.lo) else {
        return Value::Null;
    };
    let (line, column) = file.line_col(span.lo);
    let (end_line, end_column) = file.line_col(span.hi);
    let text: Vec<Value> = (line..=end_line)
        .take(20)
        .map(|at| {
            let text = file.line_text(at);
            let start = if at == line { column } else { 1 };
            let end = match at == end_line {
                true => end_column,
                false => text.chars().count() + 1,
            };
            json!({ "text": text, "highlight_start": start, "highlight_end": end })
        })
        .collect();
    json!({
        "file_name": file.name,
        "byte_start": offset_on_disk(&file, span.lo),
        "byte_end": offset_on_disk(&file, span.hi),
        "line_start": line,
        "line_end": end_line,
        "column_start": column,
        "column_end": end_column,
        "is_primary": primary,
        "text": text,
        "label": label.filter(|label| !label.is_empty()),
        "suggested_replacement": suggestion.map(|(text, _)| text),
        "suggestion_applicability": suggestion.map(|(_, applicability)| applicability.name()),
        "expansion": null,
    })
}

/// The lines before and after, as rustc shows them: those that change with `-` and `+`.
fn render_suggestion(message: &str, edits: &[(Span, String)], color: bool) -> String {
    let (bold, blue, red, green, cyan, reset) = match color {
        true => (
            "\x1b[1m",
            "\x1b[1;34m",
            "\x1b[91m",
            "\x1b[92m",
            "\x1b[1;36m",
            "\x1b[0m",
        ),
        false => ("", "", "", "", "", ""),
    };
    let mut out = format!("{cyan}help{reset}{bold}: {message}{reset}\n");
    let mut edits: Vec<_> = edits.iter().collect();
    edits.sort_by_key(|(span, _)| (span.lo, span.hi));
    let Some(file) = edits
        .first()
        .and_then(|(span, _)| source_map().file_of(span.lo))
    else {
        return out;
    };
    let first = file.line_col(edits[0].0.lo).0;
    let last = (edits.iter())
        .map(|(span, _)| file.line_col(span.hi).0)
        .max()
        .unwrap_or(first);
    let start = file.start + file.lines()[first - 1];
    let end = (file.lines().get(last)).map_or(file.end(), |&next| file.start + next - 1);
    let before = file.slice(Span::new(start, end));
    let mut after = String::new();
    let mut at = start;
    for (span, text) in edits {
        if span.lo < at {
            continue;
        }
        after.push_str(file.slice(Span::new(at, span.lo)));
        after.push_str(text);
        at = span.hi;
    }
    after.push_str(file.slice(Span::new(at, end.max(at))));
    let before: Vec<&str> = before.lines().collect();
    let after: Vec<&str> = after.lines().map(str::trim_end).collect();
    let mut same = 0;
    while same < before.len().min(after.len()) && before[same] == after[same] {
        same += 1;
    }
    let mut same_after = 0;
    while same_after < before.len().min(after.len()) - same
        && before[before.len() - 1 - same_after] == after[after.len() - 1 - same_after]
    {
        same_after += 1;
    }
    let width = last.to_string().len();
    let pad = " ".repeat(width);
    let _ = writeln!(out, "{pad} {blue}|{reset}");
    for (i, line) in before[same..before.len() - same_after].iter().enumerate() {
        let number = first + same + i;
        let _ = writeln!(out, "{blue}{number:>width$}{reset} {red}- {line}{reset}");
    }
    for (i, line) in after[same..after.len() - same_after].iter().enumerate() {
        let number = first + same + i;
        let _ = writeln!(out, "{blue}{number:>width$}{reset} {green}+ {line}{reset}");
    }
    let _ = writeln!(out, "{pad} {blue}|{reset}\n");
    out
}

/// Where to read more, for lints of clippy's.
pub fn documentation(lint: LintId) -> Option<String> {
    let lint = lint.lint();
    (lint.group < Group::RustcAllow).then(|| {
        format!(
            "for further information visit \
             https://rust-lang.github.io/rust-clippy/rust-1.98.0/index.html#{}",
            lint.name
        )
    })
}
