//! Attributes. After clippy's `attrs`.

use crate::attrs::{self, Meta};
use crate::diag::{Applicability, Finding};
use crate::early::EarlyCx;
use crate::lint::*;
use crate::tree::SpanExt;
use urc_span::{FxHashMap, Span, source_map};
use urc_syntax::ast::{AttrKind, Attribute, Item, ItemKind};
use urc_syntax::token::AttrStyle;

/// The parts of an item with the word that rustc calls it by.
pub fn kind(item: &Item) -> &'static str {
    match &item.kind {
        ItemKind::ExternCrate(..) => "extern crate",
        ItemKind::Use(..) => "`use` import",
        ItemKind::Static(..) => "static item",
        ItemKind::Const(..) => "constant item",
        ItemKind::Fn(..) => "function",
        ItemKind::Mod(..) => "module",
        ItemKind::TyAlias(..) => "type alias",
        ItemKind::Enum(..) => "enum",
        ItemKind::Struct(..) => "struct",
        ItemKind::Union(..) => "union",
        ItemKind::Trait(..) => "trait",
        ItemKind::Impl(..) => "implementation",
        _ => "item",
    }
}

/// The attributes before an item as they're written, those that `cfg_attr` holds back too,
/// and where the item itself starts.
pub fn leading(cx: &EarlyCx<'_>, span: Span) -> (Vec<Span>, Span) {
    let text = cx.text(span);
    let mut found = Vec::new();
    let mut at = 0;
    loop {
        let rest = &text[at..];
        let trimmed = rest.trim_start();
        at += rest.len() - trimmed.len();
        if trimmed.starts_with("//") {
            at += trimmed.find('\n').unwrap_or(trimmed.len());
        } else if trimmed.starts_with("/*") {
            at += crate::cx::comments(trimmed)
                .first()
                .map_or(trimmed.len(), |comment| comment.len());
        } else if trimmed.starts_with("#[") || trimmed.starts_with("#![") {
            let Some(len) = attribute_len(trimmed) else {
                break;
            };
            found.push(Span {
                lo: span.lo + at as u32,
                hi: span.lo + (at + len) as u32,
                ..span
            });
            at += len;
        } else {
            break;
        }
    }
    (found, span.with_lo(span.lo + at as u32))
}

fn attribute_len(text: &str) -> Option<usize> {
    let mut depth = 0;
    let mut in_text = false;
    let mut is_escaped = false;
    for (at, byte) in text.bytes().enumerate() {
        match byte {
            _ if is_escaped => is_escaped = false,
            b'\\' if in_text => is_escaped = true,
            b'"' => in_text = !in_text,
            b'[' if !in_text => depth += 1,
            b']' if !in_text => {
                depth -= 1;
                if depth == 0 {
                    return Some(at + 1);
                }
            }
            _ => {}
        }
    }
    None
}

/// `cfg_attr`s, which aren't there any more once they're applied.
pub fn conditional(cx: &mut EarlyCx<'_>, found: &[Span]) {
    for &span in found {
        let text = cx.text(span);
        let is_inner = text.starts_with("#!");
        let Some(inner) = text
            .trim_start_matches(['#', '!', '['])
            .trim_start()
            .strip_prefix("cfg_attr")
        else {
            continue;
        };
        let inner = inner.trim_end_matches(']').trim();
        let Some(inner) = inner
            .strip_prefix('(')
            .and_then(|inner| inner.strip_suffix(')'))
        else {
            continue;
        };
        for (at, name) in inner.match_indices("feature = \"cargo-clippy\"") {
            let lo = span.lo + (inner.as_ptr() as usize - text.as_ptr() as usize + at) as u32;
            let part = Span {
                lo,
                hi: lo + name.len() as u32,
                ..span
            };
            let message = "`feature = \"cargo-clippy\"` was replaced by `clippy`";
            cx.replace(
                DEPRECATED_CLIPPY_CFG_ATTR,
                part,
                message,
                "replace with",
                "clippy",
            );
        }
        let Some((condition, attribute)) = inner.split_once(',') else {
            continue;
        };
        let attribute = attribute.trim().trim_end_matches(',').trim();
        if condition.trim() == "rustfmt"
            && !is_inner
            && matches!(attribute, "rustfmt_skip" | "rustfmt::skip")
            && cx.msrv(1, 30)
        {
            let message =
                "`cfg_attr` is deprecated for rustfmt and got replaced by tool attributes";
            cx.replace(
                DEPRECATED_CFG_ATTR,
                span,
                message,
                "use",
                "#[rustfmt::skip]",
            );
        }
        if condition.trim() == "clippy"
            && let Some((level, lints)) = attribute.split_once('(')
            && is_level(level.trim())
            && let Some(lints) = lints.strip_suffix(')')
            && !lints.contains(['(', '"'])
        {
            let message = "no need to put clippy lints behind a `clippy` cfg";
            let mark = if is_inner { "!" } else { "" };
            let all = || {
                lints
                    .split(',')
                    .map(str::trim)
                    .filter(|lint| !lint.is_empty())
            };
            let of_clippy: Vec<&str> = all().filter(|lint| lint.starts_with("clippy::")).collect();
            if of_clippy.len() == all().count() {
                cx.replace(
                    UNNECESSARY_CLIPPY_CFG,
                    span,
                    message,
                    "replace with",
                    format!("#{mark}[{attribute}]"),
                );
            } else if let (Some(first), Some(last)) = (of_clippy.first(), of_clippy.last()) {
                let place =
                    |part: &str| span.lo + (part.as_ptr() as usize - text.as_ptr() as usize) as u32;
                let part = Span {
                    lo: place(first),
                    hi: place(last) + last.len() as u32,
                    ..span
                };
                let note = format!(
                    "write instead: `#{mark}[{}({})]`",
                    level.trim(),
                    of_clippy.join(", ")
                );
                cx.emit(Finding::new(UNNECESSARY_CLIPPY_CFG, part, message).note(note));
            }
        }
    }
}

fn is_level(name: &str) -> bool {
    matches!(name, "allow" | "expect" | "warn" | "deny" | "forbid")
}

/// For whatever has attributes.
pub fn check(cx: &mut EarlyCx<'_>, attributes: &[Attribute]) {
    if attributes
        .iter()
        .all(|a| matches!(a.kind, AttrKind::DocComment(..)))
    {
        return;
    }
    duplicates(cx, attributes);
    for attribute in attributes {
        let Some(name) = attribute.name() else {
            continue;
        };
        if attribute.span.from_expansion() {
            continue;
        }
        let name = name.as_str();
        match name {
            _ if is_level(name) => level(cx, attribute, name),
            "cfg" => {
                let parts = attrs::list(attribute);
                minimal(cx, &parts);
                parts.iter().for_each(|part| cargo_clippy(cx, part));
            }
            "inline" => {}
            "should_panic" if attrs::value(attribute).is_none() => {
                if !attrs::list(attribute)
                    .iter()
                    .any(|meta| meta.path == "expected" && meta.value.is_some())
                {
                    let finding = Finding::new(
                        SHOULD_PANIC_WITHOUT_EXPECT,
                        attribute.span,
                        "#[should_panic] attribute without a reason",
                    );
                    let text = "#[should_panic(expected = /* panic message */)]";
                    let help = "consider specifying the expected panic";
                    cx.emit(finding.suggest(
                        help,
                        attribute.span,
                        text,
                        Applicability::Placeholders,
                    ));
                }
            }
            "deprecated" => semver(cx, attribute),
            "ignore" if attrs::value(attribute).is_none() && attrs::list(attribute).is_empty() => {
                let finding = Finding::new(
                    IGNORE_WITHOUT_REASON,
                    attribute.span,
                    "`#[ignore]` without reason",
                );
                cx.emit(finding.help("add a reason with `= \"..\"`"));
            }
            _ => {}
        }
    }
}

fn level(cx: &mut EarlyCx<'_>, attribute: &Attribute, name: &str) {
    let parts = attrs::list(attribute);
    for part in &parts {
        if name != "allow" && part.path == "clippy::restriction" {
            let message = "`clippy::restriction` is not meant to be enabled as a group";
            let finding = Finding::new(BLANKET_CLIPPY_RESTRICTION_LINTS, part.span, message);
            cx.emit(finding.help("enable the restriction lints you need individually"));
        }
    }
    let is_outer = attribute.style == AttrStyle::Outer;
    if name == "allow" && is_outer && cx.msrv(1, 81) && cx.is_on(ALLOW_ATTRIBUTES) {
        // `#[allow]`: only its name.
        let start = attribute.span.lo + cx.text(attribute.span).find("allow").unwrap_or(2) as u32;
        let span = Span {
            lo: start,
            hi: start + 5,
            ..attribute.span
        };
        let help = "replace it with";
        cx.replace(
            ALLOW_ATTRIBUTES,
            span,
            "#[allow] attribute found",
            help,
            "expect",
        );
    }
    let has_reason = parts.iter().any(|part| part.path == "reason");
    if matches!(name, "allow" | "expect") && !has_reason && cx.msrv(1, 81) {
        let message = format!("`{name}` attribute without specifying a reason");
        let finding = Finding::new(ALLOW_ATTRIBUTES_WITHOUT_REASON, attribute.span, message);
        cx.emit(finding.help("try adding a reason at the end with `, reason = \"..\"`"));
    }
}

fn duplicates(cx: &mut EarlyCx<'_>, attributes: &[Attribute]) {
    if !cx.is_on(DUPLICATED_ATTRIBUTES) {
        return;
    }
    let mut seen: FxHashMap<String, Span> = FxHashMap::default();
    for attribute in attributes.iter().filter(|a| !a.span.from_expansion()) {
        let Some(level) = attribute.name().filter(|name| is_level(name.as_str())) else {
            continue;
        };
        for part in attrs::list(attribute) {
            if part.path == "reason" || part.path.is_empty() || part.span.from_expansion() {
                continue;
            }
            match seen.get(&format!("{level}:{}", part.path)) {
                Some(&first) => {
                    let finding =
                        Finding::new(DUPLICATED_ATTRIBUTES, part.span, "duplicated attribute");
                    cx.emit(
                        finding
                            .note_at(first, "first defined here")
                            .help("remove this attribute"),
                    );
                }
                None => {
                    seen.insert(format!("{level}:{}", part.path), part.span);
                }
            }
        }
    }
}

fn minimal(cx: &mut EarlyCx<'_>, parts: &[Meta<'_>]) {
    for part in parts {
        if !matches!(part.path.as_str(), "any" | "all") || part.list.is_none() {
            continue;
        }
        let inner = part.items();
        minimal(cx, &inner);
        match inner.as_slice() {
            [one] => {
                let message = "unneeded sub `cfg` when there is only one condition";
                let text = cx.text(one.span);
                let finding = Finding::new(NON_MINIMAL_CFG, part.span, message);
                cx.emit(finding.suggest("try", part.span, text, Applicability::Maybe));
            }
            [] if part.path == "all" => {
                let message = "unneeded sub `cfg` when there is no condition";
                cx.emit(Finding::new(NON_MINIMAL_CFG, part.span, message));
            }
            _ => {}
        }
    }
}

fn cargo_clippy(cx: &mut EarlyCx<'_>, part: &Meta<'_>) {
    if matches!(part.path.as_str(), "any" | "all" | "not") {
        part.items().iter().for_each(|part| cargo_clippy(cx, part));
    } else if part.path == "feature"
        && part
            .value
            .is_some_and(|value| value.as_str() == "cargo-clippy")
    {
        let message = "`feature = \"cargo-clippy\"` was replaced by `clippy`";
        cx.replace(
            DEPRECATED_CLIPPY_CFG_ATTR,
            part.span,
            message,
            "replace with",
            "clippy",
        );
    }
}

fn semver(cx: &mut EarlyCx<'_>, attribute: &Attribute) {
    let is_version = |text: &str| {
        let core = text.split(['-', '+']).next().unwrap_or("");
        let numbers: Vec<&str> = core.split('.').collect();
        let is_number = |n: &&str| {
            !n.is_empty()
                && n.bytes().all(|b| b.is_ascii_digit())
                && (*n == "0" || !n.starts_with('0'))
        };
        numbers.len() == 3 && numbers.iter().all(is_number)
    };
    for part in attrs::list(attribute) {
        let Some(since) = part.value.filter(|_| part.path == "since") else {
            continue;
        };
        if matches!(since.as_str(), "TBD" | "CURRENT_RUSTC_VERSION") || is_version(since.as_str()) {
            continue;
        }
        let text = cx.text(part.span);
        let start = text
            .find('"')
            .map_or(part.span.lo, |at| part.span.lo + at as u32);
        let message = "the since field must contain a semver-compliant version";
        cx.emit(Finding::new(
            DEPRECATED_SEMVER,
            part.span.with_lo(start),
            message,
        ));
    }
}

/// For items, those of traits and impls too.
pub fn item(cx: &mut EarlyCx<'_>, attributes: &[Attribute], span: Span, is_import: bool) {
    mixed(cx, attributes, span);
    if is_import && !span.from_expansion() {
        useless(cx, attributes);
    }
    if attributes
        .iter()
        .any(|a| a.name().is_some_and(|name| name.as_str() == "repr"))
    {
        packed(cx, attributes, span);
    }
}

pub fn inline_always(
    cx: &mut EarlyCx<'_>,
    attributes: &[Attribute],
    name: &str,
    body: Option<Span>,
) {
    // One that only panics is there for the caller.
    let is_panic = body.is_some_and(|body| {
        let mut text = cx.text(body).trim_start_matches('{').trim_start();
        while let Some(comment) = text.strip_prefix("//") {
            text = comment
                .split_once('\n')
                .map_or("", |(_, rest)| rest.trim_start());
        }
        // Nor does clippy look behind items at its start.
        [
            "panic!",
            "unreachable!",
            "return;",
            "}",
            "use ",
            "fn ",
            "const fn ",
            "unsafe fn ",
            "extern ",
            "struct ",
            "static ",
            "#[cold",
            "#[inline",
        ]
        .iter()
        .any(|start| text.starts_with(start))
    });
    if is_panic {
        return;
    }
    if let Some(attribute) = attrs::find(attributes, "inline")
        && attrs::list(attribute)
            .iter()
            .any(|meta| meta.path == "always")
        && !attribute.span.from_expansion()
    {
        let message = format!(
            "you have declared `#[inline(always)]` on `{name}`. This is usually a bad idea"
        );
        cx.emit(Finding::new(INLINE_ALWAYS, attribute.span, message));
    }
}

/// `#[inline]` on a function of a trait without a body.
pub fn inline_without_body(cx: &mut EarlyCx<'_>, attributes: &[Attribute], name: &str) {
    if let Some(attribute) = attrs::find(attributes, "inline") {
        let message = format!("use of `#[inline]` on trait method `{name}` which has no body");
        let finding = Finding::new(INLINE_FN_WITHOUT_BODY, attribute.span, message);
        cx.emit(finding.suggest("remove it", attribute.span, "", Applicability::Exact));
    }
}

fn mixed(cx: &mut EarlyCx<'_>, attributes: &[Attribute], span: Span) {
    if !cx.is_on(MIXED_ATTRIBUTES_STYLE) || !attributes.iter().any(|a| a.style == AttrStyle::Inner)
    {
        return;
    }
    let file = source_map().file_of(span.lo).map(|file| file.start);
    let here: Vec<&Attribute> = attributes
        .iter()
        .filter(|a| {
            !a.span.from_expansion()
                && source_map().file_of(a.span.lo).map(|file| file.start) == file
        })
        .collect();
    let kind = |a: &Attribute| attrs::path(a).unwrap_or_default();
    let is_mixed = here.iter().any(|a| {
        a.style == AttrStyle::Inner
            && here
                .iter()
                .any(|b| b.style == AttrStyle::Outer && kind(a) == kind(b))
    });
    let mut written = attributes.iter().filter(|a| !a.span.from_expansion());
    if is_mixed && let (Some(first), Some(last)) = (written.next(), written.next_back()) {
        let span = first.span.with_hi(last.span.hi);
        cx.emit(Finding::new(
            MIXED_ATTRIBUTES_STYLE,
            span,
            "item has both inner and outer attributes",
        ));
    }
}

/// Lints that make sense on an import.
const FOR_IMPORTS: &[&str] = &[
    "ambiguous_glob_reexports",
    "dead_code",
    "deprecated",
    "deprecated_in_future",
    "exported_private_dependencies",
    "hidden_glob_reexports",
    "unreachable_pub",
    "unused",
    "unused_braces",
    "unused_import_braces",
    "unused_imports",
    "redundant_imports",
    "unused_extern_crates",
];
const CLIPPY_FOR_IMPORTS: &[&str] = &[
    "wildcard_imports",
    "enum_glob_use",
    "redundant_pub_crate",
    "macro_use_imports",
    "unsafe_removed_from_name",
    "module_name_repetitions",
    "single_component_path_imports",
    "disallowed_types",
    "unused_trait_names",
    "allow_attributes",
];

fn useless(cx: &mut EarlyCx<'_>, attributes: &[Attribute]) {
    for attribute in attributes {
        let is_it = attribute.style == AttrStyle::Outer
            && attribute.name().is_some_and(|name| is_level(name.as_str()))
            && !attribute.span.from_expansion();
        let parts = attrs::list(attribute);
        if !is_it || parts.is_empty() {
            continue;
        }
        let is_known = |part: &Meta<'_>| match part.path.strip_prefix("clippy::") {
            Some(name) => CLIPPY_FOR_IMPORTS.contains(&name),
            None => {
                FOR_IMPORTS.contains(&part.path.as_str())
                    || part.path.contains("::")
                    || part.path == "reason"
            }
        };
        if parts.iter().any(is_known) {
            return;
        }
        let text = cx.text(attribute.span);
        if text.contains("#[") {
            let finding = Finding::new(USELESS_ATTRIBUTE, attribute.span, "useless lint attribute");
            let text = text.replacen("#[", "#![", 1);
            cx.emit(finding.suggest(
                "if you just forgot a `!`, use",
                attribute.span,
                text,
                Applicability::Maybe,
            ));
        }
    }
}

fn packed(cx: &mut EarlyCx<'_>, attributes: &[Attribute], span: Span) {
    let reprs: Vec<Meta<'_>> = attributes
        .iter()
        .filter(|a| a.name().is_some_and(|name| name.as_str() == "repr"))
        .flat_map(attrs::list)
        .collect();
    let Some(packed) = reprs.iter().find(|part| part.path == "packed") else {
        return;
    };
    if reprs
        .iter()
        .any(|part| matches!(part.path.as_str(), "C" | "Rust"))
        || !cx.msrv(1, 74)
    {
        return;
    }
    let message = "item uses `packed` representation without ABI-qualification";
    let finding = Finding::new(REPR_PACKED_WITHOUT_ABI, span, message)
        .also(packed.span, "`packed` representation set here")
        .note("unqualified `#[repr(packed)]` defaults to `#[repr(Rust, packed)]`, which has no stable ABI")
        .help("qualify the desired ABI explicitly via `#[repr(C, packed)]` or `#[repr(Rust, packed)]`");
    cx.emit(finding);
}
