//! How code is written: patterns, parentheses, spaces, names of fields and types. Ported from
//! clippy's `misc_early`, `double_parens`, `formatting`, `needless_else`, `precedence`,
//! `redundant_static_lifetimes`, `redundant_field_names`, `multiple_bound_locations`,
//! `needless_arbitrary_self_type`, `single_component_path_imports`, `unsafe_removed_from_name`,
//! `items_after_test_module` and `else_if_without_else`.

use super::units;
use crate::attrs;
use crate::diag::{Applicability, Finding};
use crate::early::EarlyCx;
use crate::lint;
use crate::tree::SpanExt;
use urc_span::{Span, kw};
use urc_syntax::ast::*;

fn between(a: Span, b: Span) -> Span {
    Span {
        lo: a.hi,
        hi: b.lo,
        ..a
    }
}

// ---------------------------------------------------------------------------------------------
// Items

pub fn item(cx: &mut EarlyCx<'_>, item: &Item) {
    if item.span.from_expansion() {
        return;
    }
    match &item.kind {
        ItemKind::Const(c) => static_lifetimes(cx, &c.ty, "constants"),
        ItemKind::Static(s) => static_lifetimes(cx, &s.ty, "statics"),
        ItemKind::Use(tree) => {
            unsafe_removed(cx, tree, item.span);
            if !matches!(item.vis.kind, VisibilityKind::Public) {
                single_component_import(cx, tree, item.span);
            }
        }
        ItemKind::Mod(_, ModKind::Loaded { .. }) => items_after_tests(cx),
        _ => {}
    }
}

fn static_lifetimes(cx: &mut EarlyCx<'_>, ty: &Ty, what: &str) {
    match &ty.kind {
        TyKind::Array(ty, _) | TyKind::Slice(ty) => static_lifetimes(cx, ty, what),
        TyKind::Tup(types) => types.iter().for_each(|ty| static_lifetimes(cx, ty, what)),
        TyKind::Ref(lifetime, inner) => {
            let is_simple = matches!(
                inner.ty.kind,
                TyKind::Path(..) | TyKind::Slice(_) | TyKind::Array(..) | TyKind::Tup(_)
            );
            if let Some(lifetime) = lifetime
                && is_simple
                && lifetime.ident.as_str() == "'static"
                && cx.msrv(1, 17)
            {
                let message = format!("{what} have by default a `'static` lifetime");
                let mutable = if inner.mutbl == Mutability::Mut {
                    "mut "
                } else {
                    ""
                };
                let text = format!("&{mutable}{}", cx.text(inner.ty.span));
                let finding = Finding::new(
                    lint::REDUNDANT_STATIC_LIFETIMES,
                    lifetime.ident.span,
                    message,
                );
                let help = "consider removing `'static`";
                cx.emit(finding.suggest(help, ty.span, text, Applicability::Exact));
            }
            static_lifetimes(cx, &inner.ty, what);
        }
        _ => {}
    }
}

fn unsafe_removed(cx: &mut EarlyCx<'_>, tree: &UseTree, span: Span) {
    match &tree.kind {
        UseTreeKind::Simple(Some(new)) => {
            let Some(old) = tree.prefix.segments.last() else {
                return;
            };
            let (old, new) = (old.ident.as_str(), new.as_str());
            let is_unsafe = |name: &str| name.contains("Unsafe") || name.contains("unsafe");
            if new != "_" && is_unsafe(old) && !is_unsafe(new) {
                let message =
                    format!("removed `unsafe` from the name of `{old}` in use as `{new}`");
                cx.emit(Finding::new(lint::UNSAFE_REMOVED_FROM_NAME, span, message));
            }
        }
        UseTreeKind::Nested { items, .. } => {
            items
                .iter()
                .for_each(|(tree, _)| unsafe_removed(cx, tree, span));
        }
        _ => {}
    }
}

/// `use regex;`, which does nothing since the 2018 edition.
fn single_component_import(cx: &mut EarlyCx<'_>, tree: &UseTree, span: Span) {
    if !cx.inputs.tcx.hir.edition_of(cx.inputs.root).at_least_2018() {
        return;
    }
    // As in clippy, modules others see aren't looked into.
    let mut module = Some(cx.def);
    while let Some(def) = module.filter(|def| *def != cx.inputs.root) {
        if cx
            .item_of(def)
            .is_some_and(|item| matches!(item.vis.kind, VisibilityKind::Public))
        {
            return;
        }
        module = cx.r.def(def).parent;
    }
    let name_of = |tree: &UseTree| match (&tree.prefix.segments[..], &tree.kind) {
        ([segment], UseTreeKind::Simple(None)) => Some(segment.ident.name),
        _ => None,
    };
    let message = "this import is redundant";
    let mut found = Vec::new();
    match &tree.kind {
        UseTreeKind::Nested { items, .. } if tree.prefix.segments.is_empty() => {
            for (tree, _) in items {
                found.extend(name_of(tree).map(|name| (name, tree.span, false)));
            }
        }
        _ => found.extend(name_of(tree).map(|name| (name, span, true))),
    }
    for (name, span, is_whole) in found {
        // `self::name` and `use self::{name, …}` can need it.
        let file = urc_span::source_map().file_of(span.lo);
        let source = file.map_or("", |file| {
            cx.text(span.with_lo(file.start).with_hi(file.end()))
        });
        if source.contains(&format!("self::{name}")) || source.contains("self::{") {
            continue;
        }
        if source.contains(&format!("macro_rules! {name}")) {
            continue;
        }
        let finding = Finding::new(lint::SINGLE_COMPONENT_PATH_IMPORTS, span, message);
        cx.emit(match is_whole {
            true => finding.suggest("remove it entirely", span, "", Applicability::Exact),
            false => finding.help("remove this import"),
        });
    }
}

/// For the items next to the one being looked at, if that's a module for tests.
fn items_after_tests(cx: &mut EarlyCx<'_>) {
    let is_tests = |item: &Item| {
        matches!(
            &item.kind,
            ItemKind::Mod(_, ModKind::Loaded { inline: true, .. })
        ) && !item.span.from_expansion()
            && attrs::find(&item.attrs, "cfg").is_some_and(|cfg| {
                attrs::list(cfg)
                    .first()
                    .is_some_and(|meta| meta.path == "test")
            })
    };
    let Some(module) = cx.item_of(cx.def).filter(|item| is_tests(item)) else {
        return;
    };
    let parent = cx.r.def(cx.def).parent.unwrap_or(cx.inputs.root);
    let around: Vec<&Item> = (cx.r.children(parent).iter())
        .filter_map(|&def| cx.item_of(def))
        // What procedural macros make is in files of its own.
        .filter(|item| item.span.from_expansion() || crate::is_reportable(cx.inputs, item.span))
        .collect();
    if around
        .iter()
        .any(|item| is_tests(item) && item.span.lo < module.span.lo)
    {
        return;
    }
    let position = |span: Span| {
        let mut span = span;
        while span.from_expansion() {
            span = span.ctxt.outer_expn().data().call_site;
        }
        span.lo
    };
    let mut after = (around.iter())
        .filter(|item| position(item.span) > module.span.lo)
        .peekable();
    if after.peek().is_none() {
        return;
    }
    let mut is_allowed = false;
    if after.all(|item| {
        is_allowed |= item.attrs.iter().any(|attribute| {
            attribute
                .name()
                .is_some_and(|name| matches!(name.as_str(), "allow" | "expect"))
                && attrs::list(attribute)
                    .iter()
                    .any(|m| m.path == "clippy::items_after_test_module")
        });
        !matches!(item.kind, ItemKind::Mod(..)) && !item.span.from_expansion()
    }) && !is_allowed
    {
        let message = "items after a test module";
        cx.emit(
            Finding::new(lint::ITEMS_AFTER_TEST_MODULE, module.span, message)
                .help("move the items to before the test module was defined"),
        );
    }
}

pub fn generics(cx: &mut EarlyCx<'_>, generics: &Generics) {
    for param in &generics.params {
        let name = param.ident.as_str();
        let is_builtin = matches!(
            name,
            "bool"
                | "char"
                | "str"
                | "f16"
                | "f32"
                | "f64"
                | "f128"
                | "i8"
                | "i16"
                | "i32"
                | "i64"
                | "i128"
                | "isize"
                | "u8"
                | "u16"
                | "u32"
                | "u64"
                | "u128"
                | "usize"
        );
        if is_builtin && matches!(param.kind, GenericParamKind::Type { .. }) {
            let message = format!("this generic shadows the built-in type `{name}`");
            cx.emit(Finding::new(
                lint::BUILTIN_TYPE_SHADOW,
                param.ident.span,
                message,
            ));
        }
    }
}

pub fn function(cx: &mut EarlyCx<'_>, f: &Fn) {
    units::function(cx, f);
    let bounded: Vec<&GenericParam> = (f.generics.params.iter())
        .filter(|param| !param.bounds.is_empty())
        .collect();
    for predicate in &f.generics.where_clause.predicates {
        let (name, span) = match &predicate.kind {
            WherePredicateKind::Bound { bounded_ty, .. } => {
                (cx.text(bounded_ty.span), bounded_ty.span)
            }
            WherePredicateKind::Region { lifetime, bounds } if !bounds.is_empty() => {
                (lifetime.ident.as_str(), lifetime.ident.span)
            }
            _ => continue,
        };
        if let Some(param) = bounded.iter().find(|param| param.ident.as_str() == name) {
            let message = "bound is defined in more than one place";
            cx.emit(
                Finding::new(lint::MULTIPLE_BOUND_LOCATIONS, param.ident.span, message)
                    .also(span, ""),
            );
        }
    }
    if let Some(param) = f.sig.decl.inputs.first().filter(|param| param.is_self()) {
        self_type(cx, param);
    }
}

/// `self: &Self`
fn self_type(cx: &mut EarlyCx<'_>, param: &Param) {
    let PatKind::Ident(mode, name, _) = &param.pat.kind else {
        return;
    };
    let is_self =
        |ty: &Ty| matches!(&ty.kind, TyKind::Path(None, path) if path.is_ident(kw::SelfUpper));
    let prefix = match &param.ty.kind {
        TyKind::Path(..) if is_self(&param.ty) && mode.by_ref == ByRef::No => String::new(),
        TyKind::Ref(lifetime, inner) if is_self(&inner.ty) && *mode == BindingMode::NONE => {
            let lifetime = lifetime
                .as_ref()
                .map_or(String::new(), |l| format!("{} ", l.ident));
            let mutable = if inner.mutbl == Mutability::Mut {
                "mut "
            } else {
                ""
            };
            format!("&{lifetime}{mutable}")
        }
        _ => return,
    };
    let span = param.pat.span.to(param.ty.span);
    // `self` alone is given a type that nobody wrote.
    if param.span.from_expansion()
        || param.ty.span.lo <= name.span.hi
        || !cx
            .text(between(name.span, param.ty.span))
            .trim_start()
            .starts_with(':')
    {
        return;
    }
    let message = "the type of the `self` parameter does not need to be arbitrary";
    let mut edits = vec![(param.ty.span.with_lo(name.span.hi), String::new())];
    if !prefix.is_empty() {
        edits.push((param.pat.span.with_hi(param.pat.span.lo), prefix));
    }
    cx.emit(
        Finding::new(lint::NEEDLESS_ARBITRARY_SELF_TYPE, span, message).suggest_all(
            "remove the type",
            edits,
            Applicability::Exact,
        ),
    );
}

// ---------------------------------------------------------------------------------------------
// Patterns

fn prefix(mode: BindingMode) -> &'static str {
    match (mode.by_ref, mode.mutbl) {
        (ByRef::Yes(Mutability::Not), Mutability::Not) => "ref ",
        (ByRef::Yes(Mutability::Mut), Mutability::Not) => "ref mut ",
        (ByRef::Yes(Mutability::Not), Mutability::Mut) => "mut ref ",
        (ByRef::Yes(Mutability::Mut), Mutability::Mut) => "mut ref mut ",
        (ByRef::No, Mutability::Mut) => "mut ",
        (ByRef::No, Mutability::Not) => "",
    }
}

fn is_wild(pat: &Pat) -> bool {
    matches!(pat.kind, PatKind::Wild)
}

pub fn pattern(cx: &mut EarlyCx<'_>, pat: &Pat) {
    match &pat.kind {
        PatKind::Ident(mode, name, Some(inner)) if is_wild(inner) => cx.replace(
            lint::REDUNDANT_PATTERN,
            pat.span,
            &format!("the `{name} @ _` pattern can be written as just `{name}`"),
            "try",
            format!("{}{name}", prefix(*mode)),
        ),
        PatKind::Slice(pats) => {
            if let [one] = &pats[..]
                && let PatKind::Ident(mode, name, Some(rest)) = &one.kind
                && matches!(rest.kind, PatKind::Rest)
            {
                cx.replace(
                    lint::REDUNDANT_AT_REST_PATTERN,
                    pat.span,
                    "using a rest pattern to bind an entire slice to a local",
                    "this is better represented with just the binding",
                    format!("{}{name}", prefix(*mode)),
                );
            }
        }
        PatKind::TupleStruct(_, _, pats) | PatKind::Tuple(pats) => {
            let Some(rest) = pats
                .iter()
                .position(|pat| matches!(pat.kind, PatKind::Rest))
            else {
                return;
            };
            let before = pats[..rest]
                .iter()
                .rev()
                .take_while(|pat| is_wild(pat))
                .count();
            if before > 0 {
                let first = pats[rest - before].span;
                unneeded_wildcards(cx, first.with_hi(pats[rest].span.lo), before);
            }
            let after = pats[rest + 1..]
                .iter()
                .take_while(|pat| is_wild(pat))
                .count();
            if after > 0 {
                let last = pats[rest + after].span;
                unneeded_wildcards(cx, last.with_lo(pats[rest].span.hi), after);
            }
        }
        PatKind::Struct(_, path, fields, rest) => {
            fields_pattern(cx, pat, path, fields);
            let wild = fields
                .iter()
                .rev()
                .take_while(|field| is_wild(&field.pat))
                .count();
            if *rest == PatFieldsRest::Rest
                && wild > 0
                && !cx.is_on(lint::REST_PATTERN_ACCESSIBLE_FIELD)
            {
                let first = fields[fields.len() - wild].span;
                let last = fields[fields.len() - 1].span;
                let to_rest = first.with_lo(last.hi).with_hi(pat.span.hi);
                if let Some(at) = cx.text(to_rest).rfind("..") {
                    unneeded_wildcards(cx, first.with_hi(last.hi + at as u32), wild);
                }
            }
        }
        _ => {}
    }
}

fn unneeded_wildcards(cx: &mut EarlyCx<'_>, span: Span, count: usize) {
    let (message, help) = match count {
        1 => (
            "this pattern is unneeded as the `..` pattern can match that element",
            "remove it",
        ),
        _ => (
            "these patterns are unneeded as the `..` pattern can match those elements",
            "remove them",
        ),
    };
    cx.replace(lint::UNNEEDED_WILDCARD_PATTERN, span, message, help, "");
}

fn fields_pattern(cx: &mut EarlyCx<'_>, pat: &Pat, path: &Path, fields: &[PatField]) {
    let wild = fields.iter().filter(|field| is_wild(&field.pat)).count();
    let Some(name) = path.segments.last().map(|segment| segment.ident) else {
        return;
    };
    if wild == 0 {
        return;
    }
    if wild == fields.len() {
        let message =
            "all the struct fields are matched to a wildcard pattern, consider using `..`";
        cx.emit(
            Finding::new(lint::UNNEEDED_FIELD_PATTERN, pat.span, message)
                .help(format!("try with `{name} {{ .. }}` instead")),
        );
        return;
    }
    let rest: Vec<&str> = (fields.iter())
        .filter(|field| !is_wild(&field.pat))
        .map(|field| cx.text(field.span))
        .collect();
    let rest = rest.join(", ");
    for (index, field) in fields
        .iter()
        .filter(|field| is_wild(&field.pat))
        .enumerate()
    {
        let message = "you matched a field with a wildcard pattern, consider using `..` instead";
        let mut finding = Finding::new(lint::UNNEEDED_FIELD_PATTERN, field.span, message);
        if index + 1 == wild {
            finding = finding.help(format!("try with `{name} {{ {rest}, .. }}`"));
        }
        cx.emit(finding);
    }
}

// ---------------------------------------------------------------------------------------------
// Expressions

pub fn expression(cx: &mut EarlyCx<'_>, e: &Expr) {
    units::expression(cx, e);
    double_parens(cx, e);
    match &e.kind {
        ExprKind::Struct(s) => field_names(cx, s),
        ExprKind::Assign(a, b, _) => assignment_spaces(cx, a, b),
        ExprKind::Binary(op, a, b) => {
            unary_spaces(cx, *op, a, b);
            precedence(cx, e, *op, a, b);
        }
        ExprKind::MethodCall(call) => {
            if let ExprKind::Closure(closure) = &call.receiver.kind
                && !e.span.from_expansion()
            {
                let body = closure.body.span;
                let start = closure.fn_decl_span;
                let edits = vec![
                    (start.with_hi(start.lo), "(".to_owned()),
                    (body.with_lo(body.hi), ")".to_owned()),
                ];
                cx.emit(
                    Finding::new(lint::PRECEDENCE, e.span, "precedence might not be obvious")
                        .suggest_all(
                            "consider parenthesizing the closure",
                            edits,
                            Applicability::Exact,
                        ),
                );
            }
        }
        ExprKind::If(_, then, els) => {
            if let Some(els) = els {
                else_spaces(cx, e, then, els);
                needless_else(cx, e, then, els);
                if let ExprKind::If(_, _, None) = &els.kind
                    && !e.span.from_expansion()
                {
                    let message = "`if` expression with an `else if`, but without a final `else`";
                    cx.emit(
                        Finding::new(lint::ELSE_IF_WITHOUT_ELSE, els.span, message)
                            .help("add an `else` block here"),
                    );
                }
            }
        }
        ExprKind::Array(elements) => missing_commas(cx, elements),
        _ => {}
    }
}

fn is_in_parens(cx: &EarlyCx<'_>, span: Span) -> bool {
    let text = cx.text(span);
    if !text.starts_with('(') || !text.ends_with(')') {
        return false;
    }
    let Some(file) = urc_span::source_map().file_of(span.lo) else {
        return false;
    };
    let before = cx.text(span.with_lo(file.start).with_hi(span.lo));
    let after = cx.text(span.with_lo(span.hi).with_hi(file.end()));
    let before = before.trim_end();
    before.ends_with('(')
        && !before.ends_with("!(")
        && after.trim_start().starts_with(')')
        && !text.trim_start_matches('(').trim_start().starts_with("$(")
}

fn double_parens(cx: &mut EarlyCx<'_>, e: &Expr) {
    let (whole, inner) = match &e.kind {
        ExprKind::Paren(inner)
            if matches!(inner.kind, ExprKind::Paren(_) | ExprKind::Tup(_))
                && e.span.ctxt == inner.span.ctxt
                && is_in_parens(cx, inner.span) =>
        {
            (e.span, inner.span)
        }
        ExprKind::Call(..) | ExprKind::MethodCall(_) => match arguments(e) {
            [arg] if e.span.ctxt == arg.span.ctxt => match &arg.kind {
                ExprKind::Paren(inner) if is_in_parens(cx, arg.span) => (arg.span, inner.span),
                _ => return,
            },
            _ => return,
        },
        _ => return,
    };
    if inner.ctxt != whole.ctxt {
        return;
    }
    let text = cx.text(inner);
    cx.replace(
        lint::DOUBLE_PARENS,
        whole,
        "unnecessary parentheses",
        "remove them",
        text,
    );
}

fn field_names(cx: &mut EarlyCx<'_>, s: &StructExpr) {
    for field in &s.fields {
        if !field.is_shorthand
            && let ExprKind::Path(None, path) = &field.expr.kind
            && path.is_ident(field.ident.name)
            && path.span.ctxt == field.ident.span.ctxt
            && field.span.ctxt == field.ident.span.ctxt
            // Not `$name: $name`.
            && cx.text(field.span).starts_with(field.ident.as_str())
            && cx.text(field.span).contains(':')
            && cx.msrv(1, 17)
        {
            let message = "redundant field names in struct initialization";
            let name = field.ident.to_string();
            cx.replace(
                lint::REDUNDANT_FIELD_NAMES,
                field.span,
                message,
                "replace it with",
                name,
            );
        }
    }
}

fn op_name(op: UnOp) -> &'static str {
    match op {
        UnOp::Deref => "*",
        UnOp::Not => "!",
        UnOp::Neg => "-",
    }
}

/// `a =- 1`
fn assignment_spaces(cx: &mut EarlyCx<'_>, a: &Expr, b: &Expr) {
    if let ExprKind::Unary(op, inner) = &b.kind
        && !a.span.from_expansion()
        && !b.span.from_expansion()
        && cx.text(between(a.span, b.span)).ends_with('=')
    {
        let op = op_name(*op);
        let message = format!(
            "this looks like you are trying to use `.. {op}= ..`, but you really are doing `.. = ({op} ..)`"
        );
        let span = between(a.span, inner.span);
        cx.emit(
            Finding::new(lint::SUSPICIOUS_ASSIGNMENT_FORMATTING, span, message).note(format!(
                "to remove this lint, use either `{op}=` or `= {op}`"
            )),
        );
    }
}

/// `a &&! b`
fn unary_spaces(cx: &mut EarlyCx<'_>, op: BinOp, a: &Expr, b: &Expr) {
    if let ExprKind::Unary(unary, inner) = &b.kind
        && !a.span.from_expansion()
        && !b.span.from_expansion()
        && cx.text(between(a.span, b.span)).ends_with(op.kind.as_str())
        && cx.text(b.span.with_hi(inner.span.lo)).ends_with(' ')
    {
        let (op, unary) = (op.kind.as_str(), op_name(*unary));
        let message = format!(
            "by not having a space between `{op}` and `{unary}` it looks like `{op}{unary}` is a single operator"
        );
        let span = between(a.span, inner.span);
        cx.emit(
            Finding::new(lint::SUSPICIOUS_UNARY_OP_FORMATTING, span, message).help(format!(
                "put a space between `{op}` and `{unary}` and remove the space after `{unary}`"
            )),
        );
    }
}

fn is_block(e: &Expr) -> bool {
    matches!(e.kind, ExprKind::Block(..))
}

fn is_if(e: &Expr) -> bool {
    matches!(e.kind, ExprKind::If(..))
}

fn else_spaces(cx: &mut EarlyCx<'_>, e: &Expr, then: &Block, els: &Expr) {
    if !is_block(els) && !is_if(els) || then.span.from_expansion() || els.span.from_expansion() {
        return;
    }
    let span = between(then.span, els.span);
    if e.span.ctxt != then.span.ctxt || els.span.lo <= then.span.hi {
        return;
    }
    let text = cx.text(span);
    let Some((before, after)) = text.split_once("else") else {
        return;
    };
    let Some((_, after)) = after.split_once('\n') else {
        return;
    };
    if text.contains('/') {
        return;
    }
    // `}⏎else⏎{` is a style that people use.
    if is_block(els) && before.matches('\n').count() == 1 && !after.contains('\n') {
        return;
    }
    let what = if is_if(els) { "if" } else { "{..}" };
    let message = format!("this is an `else {what}` but the formatting might hide it");
    cx.emit(Finding::new(lint::SUSPICIOUS_ELSE_FORMATTING, span, message).note(format!(
        "to remove this lint, remove the `else` or remove the new line between `else` and `{what}`"
    )));
}

fn needless_else(cx: &mut EarlyCx<'_>, e: &Expr, then: &Block, els: &Expr) {
    if let ExprKind::Block(block, _) = &els.kind
        && block.stmts.is_empty()
        && !e.span.from_expansion()
        && !els.span.from_expansion()
    {
        let span = e.span.with_lo(then.span.hi);
        let text = cx.text(span);
        // Something may be configured away in it.
        if text.contains(['/', '#']) || text.trim().is_empty() {
            return;
        }
        let blank = text.len() - text.trim_start().len();
        let shown = span.with_lo(span.lo + blank as u32);
        let finding = Finding::new(lint::NEEDLESS_ELSE, shown, "this `else` branch is empty");
        cx.emit(finding.suggest("you can remove it", span, "", Applicability::Exact));
    }
}

fn column(span: Span) -> Option<u32> {
    let file = urc_span::source_map().file_of(span.lo)?;
    let before = urc_span::source_map().snippet(span.with_lo(file.start).with_hi(span.lo))?;
    Some((before.len() - before.rfind('\n').map_or(0, |at| at + 1)) as u32)
}

/// Elements like `1⏎-2`.
fn missing_commas(cx: &mut EarlyCx<'_>, elements: &[P<Expr>]) {
    for element in elements {
        if let ExprKind::Binary(op, a, _) = &element.kind
            && matches!(op.kind, BinOpKind::And | BinOpKind::Mul | BinOpKind::Sub)
            && a.span.ctxt == op.span.ctxt
            && cx.text(between(a.span, op.span)).contains('\n')
            && column(op.span) <= column(a.span)
        {
            let span = a.span.with_lo(a.span.hi);
            cx.emit(
                Finding::new(
                    lint::POSSIBLE_MISSING_COMMA,
                    span,
                    "possibly missing a comma here",
                )
                .note("to remove this lint, add a comma or write the expr in a single line"),
            );
        }
    }
}

pub fn block(cx: &mut EarlyCx<'_>, block: &Block) {
    units::block(cx, block);
    for pair in block.stmts.windows(2) {
        if let (StmtKind::Expr(first), StmtKind::Expr(second) | StmtKind::Semi(second)) =
            (&pair[0].kind, &pair[1].kind)
        {
            missing_else(cx, first, second);
        }
    }
}

fn missing_else(cx: &mut EarlyCx<'_>, first: &Expr, second: &Expr) {
    if !is_if(first)
        || !is_if(second) && !is_block(second)
        || first.span.from_expansion()
        || second.span.from_expansion()
        || !cx.text(first.span).starts_with("if")
    {
        return;
    }
    let span = between(first.span, second.span);
    if cx
        .text(span)
        .chars()
        .any(|c| c == '\n' || !c.is_whitespace())
    {
        return;
    }
    let (like, next) = match is_if(second) {
        true => ("an `else if`", "the second `if`"),
        false => ("an `else {..}`", "the next block"),
    };
    let message = format!("this looks like {like} but the `else` is missing");
    cx.emit(
        Finding::new(lint::POSSIBLE_MISSING_ELSE, span, message).note(format!(
            "to remove this lint, add the missing `else` or add a new line before {next}"
        )),
    );
}

fn precedence(cx: &mut EarlyCx<'_>, e: &Expr, op: BinOp, a: &Expr, b: &Expr) {
    use BinOpKind::*;
    let is_shift = |op: BinOpKind| matches!(op, Shl | Shr);
    let is_bit = |op: BinOpKind| matches!(op, BitXor | BitAnd | BitOr) || is_shift(op);
    if !is_bit(op.kind) || e.span.from_expansion() {
        return;
    }
    let unclear = |e: &Expr| match &e.kind {
        ExprKind::Binary(inner, ..)
            if matches!(inner.kind, Add | Sub | Mul | Div | Rem)
                || is_shift(inner.kind) && !is_shift(op.kind) =>
        {
            Some(inner.kind)
        }
        _ => None,
    };
    let sides = [(a, unclear(a)), (b, unclear(b))];
    if sides.iter().all(|(_, op)| op.is_none()) {
        return;
    }
    let lint = match sides.iter().filter_map(|(_, op)| *op).all(is_bit) {
        true => lint::PRECEDENCE_BITS,
        false => lint::PRECEDENCE,
    };
    let [a, b] = sides.map(|(e, op)| match op {
        Some(_) => format!("({})", cx.text(e.span)),
        None => cx.text(e.span).to_owned(),
    });
    cx.replace(
        lint,
        e.span,
        "operator precedence might not be obvious",
        "consider parenthesizing your expression",
        format!("{a} {} {b}", op.kind.as_str()),
    );
}

fn arguments(e: &Expr) -> &[P<Expr>] {
    match &e.kind {
        ExprKind::Call(_, args) => args,
        ExprKind::MethodCall(call) => &call.args,
        _ => &[],
    }
}
