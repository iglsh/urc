//! Macros that format. After clippy's `format`, `format_args`, `write`, `explicit_write`,
//! `format_impl` and `methods::expect_fun_call`.

use crate::cx::{BodyCx, Prec};
use crate::diag::{Applicability, Finding};
use crate::format::{Format, Literal};
use crate::lint::*;
use crate::tree::SpanExt;
use urc_hir::*;
use urc_span::Span;
use urc_ty::{Ty as Type, TyKind as Kind};

pub fn check(cx: &BodyCx<'_>, e: ExprId) {
    let Some(format) = cx.format(e) else { return };
    if !format.is_std || cx.snippet(format.call).is_empty() {
        return;
    }
    let name = format.name;
    let is_print = matches!(name, "print" | "println" | "eprint" | "eprintln");
    let is_write = matches!(name, "write" | "writeln");
    if let Some(literal) = &format.literal {
        if is_print || is_write {
            empty_line(cx, e, &format, literal);
            newline(cx, e, &format, literal);
            written(cx, e, &format, literal);
        }
        uninlined(cx, e, &format, literal);
        trailing_comma(cx, e, &format);
    }
    if name == "format" {
        useless(cx, e, &format);
    }
    if (is_print || is_write) && has_debug(&format) && !in_debug(cx) {
        let message = "use of `Debug`-based formatting";
        cx.lint(e, Finding::new(USE_DEBUG, debug_hole(&format), message));
    }
    arguments(cx, e, &format);
}

/// In an implementation of `Debug`, however deep.
fn in_debug(cx: &BodyCx<'_>) -> bool {
    let mut around = Some(cx.body.owner);
    while let Some(def) = around {
        if let Some(ItemKind::Impl(i)) = cx.hir.get_item(def).map(|item| &item.kind)
            && let Some(of) = i.of_trait.as_ref().and_then(|of| of.path.res.def_id())
            && cx
                .std_name(of)
                .is_some_and(|name| name.ends_with("::Debug"))
        {
            return true;
        }
        around = cx.hir.parent(def);
    }
    false
}

fn has_debug(format: &Format<'_>) -> bool {
    (format.args.template.iter()).any(|piece| {
        matches!(
            piece,
            FormatPiece::Placeholder {
                trait_: FormatTrait::Debug,
                ..
            }
        )
    })
}

fn debug_hole(format: &Format<'_>) -> Span {
    let traits = format.args.template.iter().filter_map(|piece| match piece {
        FormatPiece::Placeholder { trait_, .. } => Some(*trait_),
        FormatPiece::Literal(_) => None,
    });
    let index = traits
        .into_iter()
        .position(|trait_| trait_ == FormatTrait::Debug);
    match (index, &format.literal) {
        (Some(index), Some(literal)) => literal.holes[index].span,
        _ => format.call,
    }
}

/// `println!("")`
fn empty_line(cx: &BodyCx<'_>, e: ExprId, format: &Format<'_>, literal: &Literal) {
    if !matches!(literal.text, "\"\"" | "r\"\"") || !literal.after().is_empty() {
        return;
    }
    let (lint, start) = match format.name {
        "println" | "eprintln" => (PRINTLN_EMPTY_STRING, literal.span),
        "writeln" if literal.index == 1 => (
            WRITELN_EMPTY_STRING,
            literal.span.with_lo(literal.parts[0].hi),
        ),
        _ => return,
    };
    let message = format!("empty string literal in `{}!`", format.name);
    let removed = match cx.snippet(start.with_lo(start.hi).with_hi(start.hi + 1)) {
        "," => start.with_hi(start.hi + 1),
        _ => start,
    };
    cx.lint(
        e,
        Finding::new(lint, format.call, message).suggest(
            "remove the empty string",
            removed,
            "",
            Applicability::Exact,
        ),
    );
}

/// `print!("…\n")`
fn newline(cx: &BodyCx<'_>, e: ExprId, format: &Format<'_>, literal: &Literal) {
    let lint = match format.name {
        "print" | "eprint" => PRINT_WITH_NEWLINE,
        "write" => WRITE_WITH_NEWLINE,
        _ => return,
    };
    let texts = || {
        format.args.template.iter().filter_map(|piece| match piece {
            FormatPiece::Literal(text) => Some(text.as_str()),
            FormatPiece::Placeholder { .. } => None,
        })
    };
    let is_last = matches!(format.args.template.last(), Some(FormatPiece::Literal(last)) if last.as_str().ends_with('\n'));
    let count = texts()
        .flat_map(str::chars)
        .filter(|c| matches!(c, '\r' | '\n'))
        .count();
    if !is_last || count != 1 {
        return;
    }
    let name = format.name;
    let message = format!("using `{name}!()` with a format string that ends in a single newline");
    let mut finding = Finding::new(lint, format.call, message);
    let hashes = literal.text.len() - literal.text.trim_end_matches('#').len();
    let end = literal.span.hi - 1 - hashes as u32;
    let line_end = if literal.is_raw { "\n" } else { "\\n" };
    let text = cx.snippet(literal.span.with_hi(end));
    if text.ends_with(line_end) {
        let bang = cx.snippet(format.call).find('!').unwrap_or_default() as u32;
        let is_all = literal.text == "\"\\n\"";
        let removed = match is_all {
            true if literal.index > 0 => literal.span.with_lo(literal.parts[literal.index - 1].hi),
            true => literal.span,
            false => literal
                .span
                .with_lo(end - line_end.len() as u32)
                .with_hi(end),
        };
        let edits = vec![
            (
                format
                    .call
                    .with_lo(format.call.lo + bang)
                    .with_hi(format.call.lo + bang),
                "ln".to_owned(),
            ),
            (removed, String::new()),
        ];
        finding = finding.suggest_all(
            format!("use `{name}ln!` instead"),
            edits,
            Applicability::Exact,
        );
    }
    cx.lint(e, finding);
}

/// The arguments that placeholders take, with how often each is used.
fn placeholders<'a>(format: &Format<'a>) -> Vec<(usize, FormatTrait, &'a FormatSpec)> {
    let of_piece = |piece: &'a FormatPiece| match piece {
        FormatPiece::Placeholder { arg, trait_, spec } => Some((*arg, *trait_, spec)),
        FormatPiece::Literal(_) => None,
    };
    format.args.template.iter().filter_map(of_piece).collect()
}

fn uses(format: &Format<'_>, index: usize) -> usize {
    let counted = |count: &Option<FormatCount>| {
        usize::from(matches!(count, Some(FormatCount::Arg(at)) if *at == index))
    };
    (placeholders(format).iter())
        .map(|(arg, _, spec)| {
            usize::from(*arg == index) + counted(&spec.width) + counted(&spec.precision)
        })
        .sum()
}

/// `println!("{}", "literal")`
fn written(cx: &BodyCx<'_>, e: ExprId, format: &Format<'_>, literal: &Literal) {
    let lint = if format.name.starts_with("write") {
        WRITE_LITERAL
    } else {
        PRINT_LITERAL
    };
    if !cx.wants(lint) {
        return;
    }
    let mut around: Option<Span> = None;
    let mut edits = Vec::new();
    let mut is_simple = literal.holes.iter().all(|hole| hole.argument.is_empty());
    for (hole, (index, trait_, spec)) in literal.holes.iter().zip(placeholders(format)) {
        let arg = format.args.args[index];
        if trait_ != FormatTrait::Display
            || *spec != FormatSpec::default()
            || uses(format, index) != 1
        {
            continue;
        }
        let span = cx.span(arg);
        if literal.is_raw && cx.snippet(span).contains('\\') {
            continue;
        }
        let Some(lit) = cx.lit(arg).filter(|_| !span.from_expansion()) else {
            continue;
        };
        let text = cx.snippet(span);
        let new = match lit.kind {
            urc_syntax::token::LitKind::Str => text
                .strip_prefix('"')
                .and_then(|text| text.strip_suffix('"'))
                .map(str::to_owned),
            urc_syntax::token::LitKind::StrRaw(_) => None,
            urc_syntax::token::LitKind::Char => match text {
                "'\"'" => Some("\\\"".to_owned()),
                "'\\''" => Some("'".to_owned()),
                _ => text
                    .strip_prefix('\'')
                    .and_then(|text| text.strip_suffix('\''))
                    .map(str::to_owned),
            },
            urc_syntax::token::LitKind::Bool => Some(text.to_owned()),
            _ => continue,
        };
        around = Some(around.map_or(span, |around| around.to(span)));
        let written = literal.after().iter().position(|part| *part == span);
        match (new, written) {
            (Some(new), Some(at)) if !literal.is_raw => {
                edits.push((hole.span, new.replace('{', "{{").replace('}', "}}")));
                edits.push((
                    span.with_lo(literal.parts[literal.index + at].hi),
                    String::new(),
                ));
            }
            _ => is_simple = false,
        }
    }
    let Some(around) = around else { return };
    let mut finding = Finding::new(lint, around, "literal with an empty format string");
    if is_simple {
        finding = finding.suggest_all("try", edits, Applicability::Exact);
    }
    cx.lint(e, finding);
}

/// Whether the arguments of a macro are written there, rather than in one that calls it.
fn is_written(format: &Format<'_>, span: Span) -> bool {
    !span.from_expansion() && format.call.lo <= span.lo && span.hi <= format.call.hi
}

/// The whole expression that a call of a macro became.
fn whole(cx: &BodyCx<'_>, e: ExprId, call: Span) -> ExprId {
    let is_inside = |e: ExprId| {
        let mut span = cx.span(e);
        while span.from_expansion() {
            span = span.ctxt.outer_expn().data().call_site;
            if span == call {
                return true;
            }
        }
        false
    };
    cx.around(e)
        .take_while(|&e| is_inside(e))
        .last()
        .unwrap_or(e)
}

fn useless(cx: &BodyCx<'_>, e: ExprId, format: &Format<'_>) {
    if !cx.wants(USELESS_FORMAT) {
        return;
    }
    let Some(literal) = &format.literal else {
        return;
    };
    let outer = whole(cx, e, format.call);
    let borrowed = cx.parent(outer).filter(|&parent| {
        matches!(
            cx.kind(parent),
            ExprKind::AddrOf(BorrowKind::Ref, Mutability::Not, _)
        ) && !cx.span(parent).from_expansion()
    });
    let report = |span, what: &str, text: String| {
        let finding = Finding::new(USELESS_FORMAT, span, "useless use of `format!`");
        cx.lint(
            outer,
            finding.suggest(
                format!("consider using {what}"),
                span,
                text,
                Applicability::Exact,
            ),
        );
    };
    match (format.args.args.as_slice(), format.args.template.as_slice()) {
        ([], []) => report(format.call, "`String::new()`", "String::new()".to_owned()),
        ([], [FormatPiece::Literal(text)]) if text.as_str().is_empty() => {
            report(format.call, "`String::new()`", "String::new()".to_owned())
        }
        ([], [FormatPiece::Literal(_)]) => {
            let text = literal.text.replace("{{", "{").replace("}}", "}");
            match borrowed {
                Some(parent) => report(cx.span(parent), "the string literal directly", text),
                None => report(format.call, "`.to_string()`", format!("{text}.to_string()")),
            }
        }
        (&[arg], pieces) => {
            let mut left = pieces.iter().filter(
                |piece| !matches!(piece, FormatPiece::Literal(text) if text.as_str().is_empty()),
            );
            let (
                Some(FormatPiece::Placeholder {
                    trait_: FormatTrait::Display,
                    spec,
                    ..
                }),
                None,
            ) = (left.next(), left.next())
            else {
                return;
            };
            let ty = cx.peel_refs(cx.ty(arg));
            if *spec != FormatSpec::default() || !(*ty.kind() == Kind::Str || cx.is(ty, "String")) {
                return;
            }
            // `{name}`: what's inside of the braces is its place.
            let text = match literal.holes[0].argument {
                "" => cx.text_in(arg, format.call),
                name if name.starts_with(|c: char| c.is_ascii_digit()) => {
                    cx.text_in(arg, format.call)
                }
                name => match literal.after() {
                    [] => name,
                    _ => cx.text_in(arg, format.call),
                },
            };
            let is_new = match cx.kind(arg) {
                ExprKind::Binary(..) => true,
                ExprKind::MethodCall { segment, .. } => segment.ident.as_str() == "to_string",
                _ => false,
            };
            match borrowed {
                Some(parent) if !is_new && *ty.kind() == Kind::Str => {
                    report(cx.span(parent), "the argument directly", text.to_owned())
                }
                _ if is_new => report(format.call, "`.to_string()`", text.to_owned()),
                _ if cx.precedence(arg) < Prec::Postfix => report(
                    format.call,
                    "`.to_string()`",
                    format!("({text}).to_string()"),
                ),
                _ => report(format.call, "`.to_string()`", format!("{text}.to_string()")),
            }
        }
        _ => {}
    }
}

fn arguments(cx: &BodyCx<'_>, e: ExprId, format: &Format<'_>) {
    let hole = |at: usize| format.literal.as_ref().map(|literal| &literal.holes[at]);
    for (at, (index, trait_, spec)) in placeholders(format).into_iter().enumerate() {
        let arg = format.args.args[index];
        let ty = cx.peel_refs(cx.ty(arg));
        let place = hole(at).map_or(format.call, |hole| hole.span);
        if *spec != FormatSpec::default() && cx.is(ty, "Arguments") {
            let mut finding = Finding::new(
                UNUSED_FORMAT_SPECS,
                place,
                "format specifiers have no effect on `format_args!()`",
            );
            if let Some(hole) = hole(at).filter(|hole| !hole.spec.is_empty()) {
                let spec = hole
                    .span
                    .with_lo(hole.span.hi - 1 - hole.spec.len() as u32)
                    .with_hi(hole.span.hi - 1);
                let help = "if the current behavior is intentional, remove the format specifiers";
                finding = finding.suggest(help, spec, "", Applicability::Maybe);
            }
            cx.lint(e, finding);
        }
        let least = match trait_ {
            FormatTrait::LowerHex
            | FormatTrait::UpperHex
            | FormatTrait::Octal
            | FormatTrait::Binary
                if spec.alternate =>
            {
                4
            }
            FormatTrait::LowerExp | FormatTrait::UpperExp | FormatTrait::Pointer => 4,
            _ => 0,
        };
        if matches!(spec.width, Some(FormatCount::Literal(width)) if width < least) {
            let message = "format width has no effect on the output for this format trait";
            let help = format!("consider removing the width or increasing it to at least {least}");
            cx.lint(
                e,
                Finding::new(UNUSED_FORMAT_SPECS, place, message).help(help),
            );
        }
        borrowed(cx, format, trait_, arg);
        for count in [&spec.width, &spec.precision] {
            if let Some(FormatCount::Arg(index)) = count {
                borrowed(cx, format, FormatTrait::Display, format.args.args[*index]);
            }
        }
        if trait_ == FormatTrait::Display
            && *spec == FormatSpec::default()
            && uses(format, index) == 1
        {
            formatted(cx, format, arg);
            to_string(cx, format, arg);
        }
        if trait_ == FormatTrait::Debug
            && matches!(
                cx.std_ty(ty),
                Some("OsStr" | "OsString" | "Path" | "PathBuf")
            )
            && is_written(format, cx.span(arg))
            && cx.msrv(1, 87)
        {
            let message = format!("unnecessary `Debug` formatting in `{}!` args", format.name);
            let finding = Finding::new(UNNECESSARY_DEBUG_FORMATTING, cx.span(arg), message);
            let finding = finding.help("use `Display` formatting and change this to `.display()`");
            cx.lint(e, finding.note("switching to `Display` formatting will change how the value is shown; escaped characters will no longer be escaped and surrounding quotes will be removed"));
        }
        if trait_ == FormatTrait::Pointer
            || trait_ == FormatTrait::Debug
                && matches!(ty.kind(), Kind::RawPtr(..) | Kind::FnPtr(_))
        {
            cx.lint(
                e,
                Finding::new(POINTER_FORMAT, place, "pointer formatting detected"),
            );
        }
    }
}

fn borrowed(cx: &BodyCx<'_>, format: &Format<'_>, trait_: FormatTrait, arg: ExprId) {
    let name = match trait_ {
        FormatTrait::Display => "Display",
        FormatTrait::Debug => "Debug",
        _ => return,
    };
    if !cx.wants(USELESS_BORROWS_IN_FORMATTING) || !is_written(format, cx.span(arg)) {
        return;
    }
    let (mut peeled, mut shared, mut mutable) = (arg, false, false);
    while let ExprKind::AddrOf(BorrowKind::Ref, mutability, inner) = cx.kind(peeled)
        && cx.is_sized(cx.ty(*inner))
        && cx.implements(cx.ty(*inner), name)
    {
        match mutability {
            Mutability::Mut => mutable = true,
            Mutability::Not => shared = true,
        }
        peeled = *inner;
    }
    if peeled == arg
        || cx.span(peeled).from_expansion() && cx.text_in(peeled, format.call).is_empty()
    {
        return;
    }
    let help = match (shared, mutable) {
        (true, true) => "remove the redundant `&`/`&mut`",
        (_, true) => "remove the redundant `&mut`",
        _ => "remove the redundant `&`",
    };
    let finding = Finding::new(
        USELESS_BORROWS_IN_FORMATTING,
        cx.span(arg),
        format!("redundant reference in `{}!` argument", format.name),
    );
    cx.lint(
        arg,
        finding.suggest(
            help,
            cx.span(arg),
            cx.text_in(peeled, format.call),
            Applicability::Exact,
        ),
    );
}

fn formatted(cx: &BodyCx<'_>, format: &Format<'_>, arg: ExprId) {
    let span = cx.span(arg);
    if !cx.wants(FORMAT_IN_FORMAT_ARGS)
        || super::methods::strings::macro_name(cx, arg) != Some("format")
    {
        return;
    }
    let call = span.ctxt.outer_expn().data().call_site;
    if !is_written(format, call) {
        return;
    }
    let message = format!("`format!` in `{}!` args", format.name);
    let help = format!(
        "combine the `format!(..)` arguments with the outer `{}!(..)` call",
        format.name
    );
    let finding = Finding::new(FORMAT_IN_FORMAT_ARGS, format.call, message).help(help);
    cx.lint(
        arg,
        finding.help("or consider changing `format!` to `format_args!`"),
    );
}

/// `println!("{}", x.to_string())`
fn to_string(cx: &BodyCx<'_>, format: &Format<'_>, arg: ExprId) {
    if !cx.wants(TO_STRING_IN_FORMAT_ARGS) || !is_written(format, cx.span(arg)) {
        return;
    }
    let Some(m) = cx.std_method(arg, "ToString::to_string") else {
        return;
    };
    // The reference that's dereferenced for the call isn't always there to be shown.
    let ty = cx.ty(m.receiver);
    let peeled = cx.peel_refs(ty);
    let adjusted = cx.peel_refs(cx.ty_adjusted(m.receiver));
    if !cx.implements(adjusted, "Display") {
        return;
    }
    let message = format!(
        "`to_string` applied to a type that implements `Display` in `{}!` args",
        format.name
    );
    let from = cx.span(arg).with_lo(cx.span(m.receiver).hi);
    let finding = if peeled == adjusted || cx.implements(peeled, "Display") && peeled == adjusted {
        Finding::new(TO_STRING_IN_FORMAT_ARGS, from, message).suggest(
            "remove this",
            from,
            "",
            Applicability::Exact,
        )
    } else {
        // It's reached through `Deref`.
        let steps = cx.types.adjustments.get(&m.receiver);
        let is_deref = |step: &&urc_ty::typeck::Adjustment| {
            matches!(step.kind, urc_ty::typeck::Adjust::Deref(_))
        };
        let derefs = steps.map_or(0, |steps| steps.iter().filter(is_deref).count());
        let text = format!(
            "{}{}",
            "*".repeat(derefs),
            cx.text_at(m.receiver, Prec::Prefix, format.call)
        );
        Finding::new(TO_STRING_IN_FORMAT_ARGS, cx.span(arg), message).suggest(
            "use this",
            cx.span(arg),
            text,
            Applicability::Exact,
        )
    };
    cx.lint(arg, finding);
}

fn trailing_comma(cx: &BodyCx<'_>, e: ExprId, format: &Format<'_>) {
    let text = cx.snippet(format.call);
    let trim = |text: &'static str| text.trim_end_matches(|c: char| c.is_whitespace() && c != '\n');
    let Some(inside) = text
        .strip_suffix([')', ']', '}'])
        .map(trim)
        .and_then(|text| text.strip_suffix(','))
    else {
        return;
    };
    let inside = trim(inside);
    if !inside.ends_with('\n') {
        let span = format
            .call
            .with_lo(format.call.lo + inside.len() as u32)
            .with_hi(format.call.hi - 1);
        let finding = Finding::new(
            UNNECESSARY_TRAILING_COMMA,
            span,
            "unnecessary trailing comma",
        );
        cx.lint(
            e,
            finding.suggest("remove the trailing comma", span, "", Applicability::Exact),
        );
    }
}

/// `println!("{}", x)`
fn uninlined(cx: &BodyCx<'_>, e: ExprId, format: &Format<'_>, literal: &Literal) {
    if !cx.wants(UNINLINED_FORMAT_ARGS) || !cx.msrv(1, 58) || literal.span.from_expansion() {
        return;
    }
    let is_panic = matches!(
        format.name,
        "panic"
            | "assert"
            | "debug_assert"
            | "assert_eq"
            | "assert_ne"
            | "debug_assert_eq"
            | "debug_assert_ne"
    );
    if is_panic && cx.hir.edition_of(cx.def) < urc_span::Edition::E2021 {
        return;
    }
    let mut edits: Vec<(Span, String)> = Vec::new();
    let mut inlined = vec![false; format.args.args.len()];
    for (hole, (index, _, _)) in literal.holes.iter().zip(placeholders(format)) {
        let arg = format.args.args[index];
        let is_captured = hole.span.lo <= cx.span(arg).lo && cx.span(arg).hi <= hole.span.hi;
        let is_name = matches!(cx.kind(arg), ExprKind::Path(QPath::Resolved(None, path)) if path.segments.len() == 1 && path.segments[0].args.is_none());
        let is_plain = is_name && is_written(format, cx.span(arg)) && !is_captured;
        // Counts by other arguments are written in the specification.
        if hole.spec.contains(['$', '*']) {
            return counted(cx, e, format, literal);
        }
        if is_plain {
            let end = hole.span.lo + 1 + (hole.span.hi - hole.span.lo - 2 - hole.spec.len() as u32);
            edits.push((
                hole.span.with_lo(hole.span.lo + 1).with_hi(end),
                cx.text(arg).to_owned(),
            ));
            inlined[index] = true;
        } else if !is_captured {
            // Some that can't be, some that can: that would be mixed.
            if cx.inputs.conf.allow_mixed_uninlined_format_args || hole.argument.is_empty() {
                return;
            }
        }
    }
    if edits.is_empty() {
        return;
    }
    for (&arg, _) in format
        .args
        .args
        .iter()
        .zip(inlined)
        .filter(|(_, inlined)| *inlined)
    {
        let span = cx.span(arg);
        let part = literal
            .after()
            .iter()
            .position(|part| part.lo <= span.lo && span.hi <= part.hi);
        let Some(part) = part else { return };
        let whole = literal.after()[part];
        edits.push((
            whole.with_lo(literal.parts[literal.index + part].hi),
            String::new(),
        ));
    }
    let message = "variables can be used directly in the `format!` string";
    cx.lint(
        e,
        Finding::new(UNINLINED_FORMAT_ARGS, format.call, message).suggest_all(
            "change this to",
            edits,
            Applicability::Exact,
        ),
    );
}

/// `println!("{:1$}", x, width)`
fn counted(cx: &BodyCx<'_>, e: ExprId, format: &Format<'_>, literal: &Literal) {
    let args = &format.args.args;
    let names: Vec<_> = (args.iter())
        .map(|&arg| match cx.kind(arg) {
            ExprKind::Path(QPath::Resolved(None, path))
                if path.segments.len() == 1 && path.segments[0].args.is_none() =>
            {
                Some(path.segments[0].ident.as_str())
            }
            _ => None,
        })
        .collect();
    let captured =
        |arg: ExprId| literal.span.lo <= cx.span(arg).lo && cx.span(arg).hi <= literal.span.hi;
    let written = args.iter().filter(|&&arg| !captured(arg)).count();
    // All or none.
    if written == 0 || written != literal.after().len() || names.iter().any(Option::is_none) {
        return;
    }
    if args
        .iter()
        .any(|&arg| !captured(arg) && !is_written(format, cx.span(arg)))
    {
        return;
    }
    let mut edits = Vec::new();
    for (hole, (index, _, spec)) in literal.holes.iter().zip(placeholders(format)) {
        let name = |index: usize| names[index].unwrap_or_default();
        let mut text = hole.spec.to_owned();
        let counts = [(&spec.width, false), (&spec.precision, true)];
        for (count, is_precision) in counts {
            let Some(FormatCount::Arg(at)) = count else {
                continue;
            };
            let start = match is_precision {
                true => text.rfind('.').map(|dot| dot + 1),
                false => {
                    let end = text.find('$');
                    end.and_then(|end| {
                        Some(text[..end].rfind(|c: char| !c.is_alphanumeric() && c != '_')? + 1)
                    })
                }
            };
            let Some(start) = start else { return };
            let end = match text[start..].find(['$', '*']) {
                Some(end) => start + end + 1,
                None => return,
            };
            // `{:05$}`: the zero is a flag, not a part of the name.
            let start = start + usize::from(text[start..end].starts_with('0') && end - start > 2);
            text.replace_range(start..end, &format!("{}$", name(*at)));
        }
        let new = format!("{{{}{text}}}", name(index));
        if new != cx.snippet(hole.span) {
            edits.push((hole.span, new));
        }
    }
    let last = literal
        .after()
        .last()
        .map_or(literal.span.hi, |part| part.hi);
    edits.push((
        literal.span.with_lo(literal.span.hi).with_hi(last),
        String::new(),
    ));
    let message = "variables can be used directly in the `format!` string";
    cx.lint(
        e,
        Finding::new(UNINLINED_FORMAT_ARGS, format.call, message).suggest_all(
            "change this to",
            edits,
            Applicability::Exact,
        ),
    );
}

/// `write!(stderr(), …).unwrap()`
pub fn explicit_write(cx: &BodyCx<'_>, e: ExprId) {
    let Some(m) = cx.std_method(e, "Result::unwrap") else {
        return;
    };
    if !cx.wants(EXPLICIT_WRITE) || cx.span(e).from_expansion() {
        return;
    }
    let written = cx.peel_blocks(m.receiver);
    let Some(w) = cx
        .method(written)
        .filter(|w| w.name == "write_fmt" && w.args.len() == 1)
    else {
        return;
    };
    let to = cx.peel_refs_of(w.receiver);
    let (stream, prefix) = match cx.std_call(to) {
        Some("stdio::stdout" | "io::stdout") => ("stdout", ""),
        Some("stdio::stderr" | "io::stderr") => ("stderr", "e"),
        _ => return,
    };
    let macro_name = super::methods::strings::macro_name(cx, written);
    let (used, new) = match macro_name {
        Some(name @ ("write" | "writeln")) => {
            let new = if name == "writeln" {
                "println"
            } else {
                "print"
            };
            (
                format!("{name}!({stream}(), ...)"),
                format!("{prefix}{new}"),
            )
        }
        None => (
            format!("{stream}().write_fmt(...)"),
            format!("{prefix}print"),
        ),
        _ => return,
    };
    let mut finding = Finding::new(
        EXPLICIT_WRITE,
        cx.span(e),
        format!("use of `{used}.unwrap()`"),
    );
    if let Some(format) = cx.format(w.args[0])
        && let Some(literal) = &format.literal
    {
        let end = literal.parts.last().map_or(literal.span.hi, |part| part.hi);
        let mut new = new;
        let text = cx.snippet(literal.span.with_hi(literal.span.hi - 1));
        // `print!("…\n")` is another lint's.
        let mut inside = cx.snippet(literal.span.with_hi(end)).to_owned();
        if !new.ends_with("ln") && !literal.is_raw && text.ends_with("\\n") {
            new += "ln";
            inside = format!(
                "{}\"{}",
                &text[..text.len() - 2],
                cx.snippet(literal.span.with_lo(literal.span.hi).with_hi(end))
            );
        }
        if inside == "\"\"" {
            inside.clear();
        }
        finding = finding.suggest(
            "try",
            cx.span(e),
            format!("{new}!({inside})"),
            Applicability::Exact,
        );
    }
    cx.lint(e, finding);
}

/// `.expect(&format!(…))`
pub fn expect(cx: &BodyCx<'_>, e: ExprId) {
    let Some(m) = cx
        .method(e)
        .filter(|m| m.name == "expect" && m.args.len() == 1)
    else {
        return;
    };
    let closure = match cx.std_call(e) {
        Some("Option::expect") => "||",
        Some("Result::expect") => "|_|",
        _ => return,
    };
    if !cx.wants(EXPECT_FUN_CALL) || cx.span(e).from_expansion() {
        return;
    }
    let mut arg = m.args[0];
    loop {
        arg = match cx.kind(arg) {
            ExprKind::AddrOf(BorrowKind::Ref, _, inner) => *inner,
            ExprKind::MethodCall {
                receiver,
                segment,
                args,
            } if args.is_empty()
                && matches!(segment.ident.as_str(), "as_ref" | "as_str")
                && matches!(cx.std_ty(cx.peel_refs(cx.ty(*receiver))), Some("String")) =>
            {
                *receiver
            }
            _ => break,
        };
    }
    let from = cx.span(e).with_lo(m.name_span.lo);
    let message = |name: &str| format!("function call inside of `{name}`");
    if super::methods::strings::is_format(cx, arg) {
        let call = cx.span(arg).ctxt.outer_expn().data().call_site;
        let text = cx.snippet(call);
        let Some(inside) = text.find('!').map(|bang| &text[bang + 1..]) else {
            return;
        };
        let text = format!("unwrap_or_else({closure} panic!{inside})");
        return cx.lint(
            e,
            Finding::new(EXPECT_FUN_CALL, from, message("expect")).suggest(
                "try",
                from,
                text,
                Applicability::Exact,
            ),
        );
    }
    // A call that costs something.
    if !matches!(
        cx.kind(arg),
        ExprKind::Call(..) | ExprKind::MethodCall { .. }
    ) || cx.is_constant(arg)
    {
        return;
    }
    let calls = crate::tree::any(cx.body, arg, &mut |e| match cx.callee(e) {
        Some(def) => {
            let is_const = matches!(cx.hir.get_item(def).map(|item| &item.kind), Some(ItemKind::Fn(f)) if f.sig.is_const);
            let is_ctor = matches!(
                cx.hir.def_kind(def),
                DefKind::Ctor(..) | DefKind::Struct | DefKind::Variant
            );
            !is_const
                && !is_ctor
                && !(matches!(cx.kind(e), ExprKind::MethodCall { .. }) && cx.is_copy(cx.ty(e)))
        }
        None => matches!(cx.kind(e), ExprKind::Call(..)),
    });
    let ty = cx.peel_refs(cx.ty(arg));
    if !calls || !(cx.is(ty, "String") || *ty.kind() == Kind::Str) {
        return;
    }
    let text = cx.text_in(arg, cx.span(e));
    let is_static =
        matches!(cx.ty(arg).kind(), Kind::Ref(..)) && matches!(cx.kind(arg), ExprKind::Call(..));
    let text = if is_static {
        text.to_owned()
    } else {
        format!(
            "{text}{}",
            if cx.is(ty, "String") {
                ""
            } else {
                ".to_string()"
            }
        )
    };
    let text = format!("unwrap_or_else({closure} panic!(\"{{}}\", {text}))");
    cx.lint(
        e,
        Finding::new(EXPECT_FUN_CALL, from, message("expect")).suggest(
            "try",
            from,
            text,
            Applicability::Maybe,
        ),
    );
}

/// The trait whose `fmt` a body is.
fn formatting_impl(cx: &BodyCx<'_>) -> Option<&'static str> {
    let item = cx.hir.get_item(cx.body.owner)?;
    if item.name.as_str() != "fmt" {
        return None;
    }
    let ItemKind::Impl(i) = &cx.hir.get_item(cx.hir.parent(item.def)?)?.kind else {
        return None;
    };
    match cx
        .std_name(i.of_trait.as_ref()?.path.res.def_id()?)?
        .rsplit("::")
        .next()?
    {
        "Display" => Some("Display"),
        "Debug" => Some("Debug"),
        _ => None,
    }
}

pub fn implementation(cx: &BodyCx<'_>) {
    if cx.body.kind != BodyKind::Fn
        || !(cx.wants(PRINT_IN_FORMAT_IMPL) || cx.wants(RECURSIVE_FORMAT_IMPL))
    {
        return;
    }
    let Some(trait_) = formatting_impl(cx) else {
        return;
    };
    let formatter = cx
        .body
        .params
        .get(1)
        .and_then(|&p| cx.pat_local(p))
        .map(|local| cx.body.local(local).name);
    let this = cx.body.params.first().and_then(|&p| cx.pat_local(p));
    let mut printed = Vec::new();
    for e in (0..cx.body.exprs.len() as u32).map(ExprId) {
        if let Some(format) = cx.format(e).filter(|format| format.is_std) {
            let new = match format.name {
                "print" | "eprint" => "write",
                "println" | "eprintln" => "writeln",
                _ => "",
            };
            if !new.is_empty() && !printed.contains(&format.call) {
                printed.push(format.call);
                let message = format!("use of `{}!` in `{trait_}` impl", format.name);
                let mut finding = Finding::new(PRINT_IN_FORMAT_IMPL, format.call, message);
                finding = match formatter {
                    Some(formatter) => finding.suggest(
                        "replace with",
                        format.call,
                        format!("{new}!({formatter}, ..)"),
                        Applicability::Placeholders,
                    ),
                    None => finding,
                };
                cx.lint(e, finding);
            }
            for (index, used, _) in placeholders(&format) {
                let name = match used {
                    FormatTrait::Display => "Display",
                    FormatTrait::Debug => "Debug",
                    _ => continue,
                };
                let arg = format.args.args[index];
                if name == trait_ && this.is_some() && is_self(cx, arg, this) {
                    let message = format!(
                        "using `self` as `{trait_}` in `impl {trait_}` will cause infinite recursion"
                    );
                    cx.lint(e, Finding::new(RECURSIVE_FORMAT_IMPL, format.call, message));
                }
            }
        }
        if trait_ == "Display"
            && let Some(m) = cx.std_method(e, "ToString::to_string")
            && is_self(cx, m.receiver, this)
        {
            let message = "using `self.to_string` in `fmt::Display` implementation will cause infinite recursion";
            cx.lint(e, Finding::new(RECURSIVE_FORMAT_IMPL, cx.span(e), message));
        }
    }
}

/// `self`, `&self` and `*self`, of the type itself.
fn is_self(cx: &BodyCx<'_>, e: ExprId, this: Option<LocalId>) -> bool {
    let mut inner = e;
    while let ExprKind::AddrOf(_, _, next) | ExprKind::Unary(UnOp::Deref, next) = cx.kind(inner) {
        inner = *next;
    }
    let Some(this) = this.filter(|&this| cx.local(inner) == Some(this)) else {
        return false;
    };
    let of: Type = cx.peel_refs(cx.types.local_tys[this.index()]);
    // `*self` can be what the implementing type refers to.
    cx.peel_refs(cx.ty(e)) == of
        && !matches!(cx.types.local_tys[this.index()].kind(), Kind::Ref(to, _) if matches!(to.kind(), Kind::Ref(..)))
}
