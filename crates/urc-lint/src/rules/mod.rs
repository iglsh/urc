//! The rules, a module per family. These functions say what is looked at by which.

mod arithmetic;
mod attributes;
mod borrows;
mod casts;
mod chains;
mod closures;
mod conversions;
mod dead;
mod delimiters;
mod deprecated;
mod docs;
mod formatting;
mod functions;
mod ifs;
mod imports;
mod io;
mod len;
mod literals;
mod liveness;
mod loops;
mod matches;
mod memory;
mod methods;
mod must_use;
mod mutability;
mod naming;
mod numbers;
pub mod operators;
mod options;
mod plain;
mod pointers;
mod question;
mod reachability;
mod returns;
mod signatures;
mod style;
mod text;
mod transmutes;
mod types;
mod units;
mod useless;
mod vectors;

pub use plain::{Scope, enter, jump, leave};

use crate::cx::{BodyCx, Cx};
use crate::early::{EarlyCx, FnPlace};
use urc_hir as hir;
use urc_span::{Ident, Span};
use urc_syntax::ast::*;

pub fn early_crate(cx: &mut EarlyCx<'_>, attributes: &[Attribute]) {
    docs::check(cx, attributes);
    attributes::check(cx, attributes);
    if let Some(file) = cx.root_file() {
        let (written, _) = attributes::leading(cx, file);
        let inner: Vec<Span> = (written.into_iter())
            .filter(|&span| cx.text(span).starts_with("#!"))
            .collect();
        attributes::conditional(cx, &inner);
    }
}

pub fn early_attributes(cx: &mut EarlyCx<'_>, attributes: &[Attribute], _span: Span) {
    docs::check(cx, attributes);
    attributes::check(cx, attributes);
}

pub fn early_item(cx: &mut EarlyCx<'_>, item: &Item) {
    style::item(cx, item);
    delimiters::item(cx, item);
    naming::item(cx, item);
    plain::item(cx, item);
    let is_import = matches!(item.kind, ItemKind::Use(..) | ItemKind::ExternCrate(..));
    let (written, start) = attributes::leading(cx, item.span);
    attributes::conditional(cx, &written);
    attributes::item(cx, &item.attrs, start, is_import);
    let placed = docs::Placed {
        kind: attributes::kind(item),
        start,
        is_free: true,
    };
    docs::around(cx, &item.attrs, &placed);
    if let ItemKind::Fn(f) = &item.kind {
        attributes::inline_always(
            cx,
            &item.attrs,
            item.ident.as_str(),
            f.body.as_ref().map(|body| body.span),
        );
    }
    if let ItemKind::Use(tree) = &item.kind {
        casts::legacy_import(cx, tree, &[]);
    }
}

pub fn early_fn(cx: &mut EarlyCx<'_>, f: &Fn, _name: Ident, span: Span, place: FnPlace) {
    delimiters::function(cx, f);
    plain::function(cx, f, span, !matches!(place, FnPlace::Free));
    if place == FnPlace::Trait {
        plain::anonymous(cx, f);
    }
    if place == FnPlace::Trait && f.body.is_none() {
        naming::params(cx, &f.sig.decl);
    }
    style::function(cx, f);
    functions::early(cx, f, span, place);
}

pub fn early_variant(cx: &mut EarlyCx<'_>, variant: &Variant) {
    naming::variant(cx, variant);
}

pub fn early_field(cx: &mut EarlyCx<'_>, field: &FieldDef) {
    naming::field(cx, field);
}

pub fn early_assoc_item(cx: &mut EarlyCx<'_>, item: &AssocItem, place: FnPlace) {
    naming::assoc_item(cx, item, place);
    let (written, start) = attributes::leading(cx, item.span);
    attributes::conditional(cx, &written);
    attributes::item(cx, &item.attrs, start, false);
    let kind = match &item.kind {
        AssocItemKind::Const(_) => "constant item",
        AssocItemKind::Fn(f) => {
            if f.body.is_none() {
                attributes::inline_without_body(cx, &item.attrs, item.ident.as_str());
            }
            attributes::inline_always(
                cx,
                &item.attrs,
                item.ident.as_str(),
                f.body.as_ref().map(|body| body.span),
            );
            "function"
        }
        AssocItemKind::Type(_) => "type alias",
        AssocItemKind::MacCall(_) => "item macro invocation",
    };
    let placed = docs::Placed {
        kind,
        start,
        is_free: false,
    };
    docs::around(cx, &item.attrs, &placed);
}

pub fn early_generics(cx: &mut EarlyCx<'_>, generics: &Generics) {
    style::generics(cx, generics);
    naming::generics(cx, generics);
    generics
        .params
        .iter()
        .for_each(|param| units::bounds(cx, &param.bounds));
    for predicate in &generics.where_clause.predicates {
        if let WherePredicateKind::Bound { bounds, .. } = &predicate.kind {
            units::bounds(cx, bounds);
        }
    }
}

pub fn early_ty(cx: &mut EarlyCx<'_>, ty: &Ty) {
    delimiters::ty(cx, ty);
    plain::ty(cx, ty);
    if let TyKind::BareFn(f) = &ty.kind {
        naming::params(cx, &f.decl);
    }
    if let TyKind::ImplTrait(_, bounds) | TyKind::TraitObject(bounds, _) = &ty.kind {
        units::bounds(cx, bounds);
    }
}

pub fn early_pat(cx: &mut EarlyCx<'_>, pat: &Pat) {
    literals::pattern(cx, pat);
    style::pattern(cx, pat);
    delimiters::pattern(cx, pat);
    plain::pattern(cx, pat);
}

pub fn early_block(cx: &mut EarlyCx<'_>, block: &Block) {
    style::block(cx, block);
    delimiters::block(cx, block);
    plain::block(cx, block);
}

pub fn early_local(cx: &mut EarlyCx<'_>, local: &Local) {
    delimiters::local(cx, local);
    plain::local(cx, local);
}

pub fn early_expr(cx: &mut EarlyCx<'_>, e: &Expr) {
    literals::check(cx, e);
    style::expression(cx, e);
    delimiters::expression(cx, e);
    plain::expression(cx, e);
}

pub fn late_crate(cx: &Cx<'_>) {
    dead::check(cx);
    imports::check(cx);
    deprecated::imports(cx);
}

pub fn late_item(cx: &Cx<'_>, item: &hir::Item) {
    len::item(cx, item);
    docs::sections(cx, item);
    types::item(cx, item);
    signatures::item(cx, item);
    deprecated::item(cx, item);
    match &item.kind {
        hir::ItemKind::Fn(f) => functions::item(cx, item, f),
        hir::ItemKind::Impl(i) => functions::implementation(cx, item, i),
        _ => {}
    }
}

pub fn late_body(cx: &BodyCx<'_>) {
    returns::body(cx);
    let dead = reachability::check(cx);
    liveness::check(cx, &dead);
    mutability::check(cx);
    naming::variables(cx);
    functions::body(cx);
    useless::idle_unsafe(cx);
    formatting::implementation(cx);
    options::body(cx);
    memory::parameters(cx);
    useless::unreachable_patterns(cx);
}

pub fn late_expr(cx: &BodyCx<'_>, e: hir::ExprId) {
    use hir::{BorrowKind, ExprKind};
    borrows::check(cx, e);
    deprecated::expression(cx, e);
    pointers::adjusted(cx, e);
    vectors::expression(cx, e);
    match cx.kind(e) {
        ExprKind::Block(block, _) => {
            returns::block(cx, e, block);
            io::amounts(cx, block);
            memory::block(cx, block);
            vectors::block(cx, block);
            ifs::needless_bool_end(cx, e, block);
            closures::called_once(cx, e, &block.stmts);
            units::late(cx, &block.stmts, block.tail);
            block.stmts.iter().for_each(|stmt| statement(cx, stmt, e));
        }
        ExprKind::Loop { body, .. } => {
            units::late(cx, &body.stmts, body.tail);
            io::amounts(cx, body);
            memory::block(cx, body);
            vectors::block(cx, body);
            body.stmts.iter().for_each(|stmt| statement(cx, stmt, e));
            loops::check(cx, e);
        }
        ExprKind::Binary(op, a, b) => {
            operators::binary(cx, e, *op, *a, *b);
            numbers::binary(cx, e, *op, *a, *b);
            numbers::nan(cx, e, *op, *a, *b);
            pointers::compared(cx, e, *op, *a, *b);
            units::compared(cx, e, *op, *a);
            text::compared(cx, e, *op, *a, *b);
            arithmetic::binary(cx, e, *op, *a, *b);
            if !cx.span(e).from_expansion() {
                ifs::bool_comparison(cx, e, *op, *a, *b);
                len::compared(cx, e, *op, *a, *b);
            }
        }
        ExprKind::Let { pat, init } => {
            len::let_empty(cx, e, *pat, *init);
            useless::irrefutable(cx, e, *pat);
            matches::let_(cx, e, *pat, *init);
            options::let_ok(cx, e, *pat, *init);
        }
        ExprKind::If { cond, then, els } => {
            ifs::check(cx, e, *cond, *then, *els);
            matches::if_let(cx, e, *cond, *then, *els);
            text::strip(cx, e, *cond, *then);
            options::unwraps(cx, e, *cond, *then, *els);
            memory::take(cx, e, *cond, *then, *els);
            arithmetic::if_(cx, e, *cond, *then, *els);
            arithmetic::assertion(cx, e, *cond);
            if let Some(els) = els {
                question::if_let_else(cx, e, *cond, *then, *els);
            }
        }
        ExprKind::Unary(op, inner) => {
            operators::unary(cx, e, *op, *inner);
            if *op == hir::UnOp::Deref {
                borrows::deref_of_borrow(cx, e, *inner);
                pointers::deref(cx, e, *inner);
            } else if *op == hir::UnOp::Neg {
                numbers::negated(cx, e, *inner);
            }
        }
        ExprKind::Assign(a, b) => {
            operators::assign(cx, e, *a, *b);
            pointers::assign(cx, e, *a);
            chains::retain(cx, e, *a, *b);
            memory::assign(cx, e, *a, *b);
            vectors::assign(cx, e, *a, *b);
        }
        ExprKind::AssignOp(op, a, b) => {
            operators::assign_op(cx, e, *op, *a, *b);
            numbers::fails(cx, e, *op, *a, *b);
            pointers::assign(cx, e, *a);
        }
        ExprKind::FormatArgs(_) => formatting::check(cx, e),
        ExprKind::Lit(lit) => {
            numbers::literal(cx, e, lit);
            arithmetic::literal(cx, e, lit);
        }
        ExprKind::Index(base, at, _) => numbers::index(cx, e, *base, *at),
        ExprKind::MethodCall { .. } => {
            methods::check(cx, e);
            formatting::expect(cx, e);
            formatting::explicit_write(cx, e);
            io::method(cx, e);
            chains::method(cx, e);
            options::method(cx, e);
            methods::option::or_insert(cx, e);
            arithmetic::method(cx, e);
            memory::method(cx, e);
            vectors::method(cx, e);
            if let ExprKind::MethodCall { receiver, args, .. } = cx.kind(e) {
                memory::method_counts(cx, e, *receiver, args);
            }
            text::method(cx, e);
            closures::arguments(cx, e);
            units::arguments(cx, e);
            conversions::method(cx, e);
            pointers::method(cx, e);
            useless::method(cx, e);
            useless::invalid_value(cx, e);
            casts::call(cx, e);
        }
        ExprKind::Call(f, args) => {
            casts::call(cx, e);
            casts::legacy_method(cx, e, *f);
            transmutes::call(cx, e, *f, args);
            closures::arguments(cx, e);
            units::arguments(cx, e);
            closures::called(cx, e, *f);
            conversions::call(cx, e, *f, args);
            pointers::call(cx, e, args);
            io::call(cx, e, args);
            chains::call(cx, e, *f);
            options::call(cx, e);
            arithmetic::call(cx, e, args);
            memory::call(cx, e, *f, args);
            vectors::call(cx, e, args);
            chains::range(cx, e);
            text::call(cx, e, args);
            useless::call(cx, e, *f, args);
            useless::invalid_value(cx, e);
        }
        ExprKind::AddrOf(BorrowKind::Ref, mutability, place) => {
            pointers::borrow(cx, e, *mutability, *place);
            io::separator(cx, e, *place);
            text::borrow(cx, e, *mutability, *place);
            vectors::borrow(cx, e, *mutability, *place);
            casts::borrow(cx, e, *place);
            borrows::generic_arg(cx, e, *place);
            borrows::borrow_of_deref(cx, e, *place);
        }
        ExprKind::Path(_) => casts::legacy_constant(cx, e),
        ExprKind::Await(future) => memory::pinned(cx, *future),
        ExprKind::Cast(inner, ty) => {
            casts::check(cx, e, *inner, ty);
            pointers::cast(cx, e, *inner);
            casts::slices(cx, e);
        }
        ExprKind::Match {
            scrutinee,
            arms,
            source,
        } => {
            question::used(cx, e);
            operators::assertion(cx, e, *scrutinee);
            if *source == hir::MatchSource::ForLoop {
                loops::check(cx, e);
                chains::unbounded(cx, e);
                useless::for_loop(cx, e);
            }
            if *source == hir::MatchSource::Normal {
                question::match_(cx, e, *scrutinee, arms);
                matches::check(cx, e, *scrutinee, arms);
                text::matched(cx, e, *scrutinee, arms);
            }
        }
        ExprKind::Return(Some(value)) => options::returned(cx, *value),
        ExprKind::Struct { .. } => chains::range(cx, e),
        ExprKind::Closure(id) => returns::closure(cx, &cx.body.closures[id.index()]),
        _ => {}
    }
}

fn statement(cx: &BodyCx<'_>, stmt: &hir::Stmt, block: hir::ExprId) {
    must_use::statement(cx, stmt);
    units::binding(cx, stmt);
    useless::ignored(cx, stmt);
    useless::irrefutable_else(cx, stmt);
    pointers::let_ref(cx, stmt);
    deprecated::local(cx, stmt);
    units::statement(cx, stmt, block);
    units::unused(cx, stmt);
    question::let_else(cx, stmt);
    options::statement(cx, stmt);
    memory::ignored(cx, stmt);
    if let hir::StmtKind::Let { ty: Some(ty), .. } = &stmt.kind {
        types::local(cx, ty, cx.levels.of_node(stmt.span).unwrap_or(cx.set));
    }
}

pub fn late_pat(cx: &BodyCx<'_>, p: hir::PatId) {
    borrows::pattern(cx, p);
    units::pattern(cx, p);
    naming::constant_pattern(cx, p);
    useless::shorthand(cx, p);
    deprecated::pattern(cx, p);
}
