//! Uses of what's deprecated.

use crate::attrs;
use crate::cx::{BodyCx, Cx};
use crate::diag::Finding;
use crate::lint::levels::SetId;
use crate::lint::*;
use urc_hir::*;
use urc_resolve::ItemNode;
use urc_span::Span;
use urc_syntax::ast::{self, Attribute};
use urc_ty::TyKind as Kind;

struct Deprecation {
    note: Option<String>,
}

/// What the item, variant or field says.
fn deprecation(cx: &Cx<'_>, def: DefId) -> Option<Deprecation> {
    if let Some(item) = cx.hir.get_item(def) {
        let Deprecated { since, note } = item.attrs.deprecated?;
        // One of the standard library's can be for later.
        let is_later = || {
            let minor =
                since.and_then(|since| since.as_str().split('.').nth(1)?.parse::<u32>().ok());
            minor.is_none_or(|minor| minor > 98)
        };
        if cx.inputs.std_names.is_std(cx.tcx, def) && is_later() {
            return None;
        }
        return Some(Deprecation {
            note: note.map(|note| note.as_str().replace("\\\"", "\"")),
        });
    }
    let parent = cx
        .hir
        .parent(def)
        .filter(|_| cx.hir.def_kind(def) == DefKind::Variant)?;
    let ItemNode::Item(item) = &cx.inputs.resolver.nodes[parent.0 as usize] else {
        return None;
    };
    let ast::ItemKind::Enum(e, ..) = &item.kind else {
        return None;
    };
    let variant = e
        .variants
        .iter()
        .find(|variant| variant.ident.name == cx.hir.name(def))?;
    written(&variant.attrs)
}

fn written(attributes: &[Attribute]) -> Option<Deprecation> {
    let attribute = attrs::find(attributes, "deprecated")?;
    let in_list = attrs::list(attribute)
        .into_iter()
        .find(|meta| meta.path == "note")
        .and_then(|meta| meta.value);
    let note = attrs::value(attribute).or(in_list);
    Some(Deprecation {
        note: note.map(|note| note.as_str().to_owned()),
    })
}

/// Whether it's inside of something deprecated itself.
fn is_exempt(cx: &Cx<'_>, def: DefId) -> bool {
    std::iter::successors(Some(def), |&def| cx.hir.parent(def))
        .any(|def| cx.is_local(def) && attrs::has(cx.inputs.attributes_of(def), "deprecated"))
}

fn report(cx: &Cx<'_>, set: SetId, def: DefId, span: Span) {
    let Some(Deprecation { note }) = deprecation(cx, def) else {
        return;
    };
    if is_exempt(cx, cx.def) {
        return;
    }
    emit(cx, set, kind(cx, def), &path(cx, def), span, note);
}

fn emit(cx: &Cx<'_>, set: SetId, kind: &str, path: &str, span: Span, note: Option<String>) {
    let note = note.map_or(String::new(), |note| format!(": {note}"));
    let message = format!("use of deprecated {kind} `{path}`{note}");
    cx.emit_at(set, Finding::new(DEPRECATED, span, message));
}

fn path(cx: &Cx<'_>, def: DefId) -> String {
    let path = cx.tcx.def_path(def).to_string();
    match cx.is_local(def) {
        true => path
            .split_once("::")
            .map_or(path.clone(), |(_, path)| path.to_owned()),
        false => path,
    }
}

fn kind(cx: &Cx<'_>, def: DefId) -> &'static str {
    match cx.hir.def_kind(def) {
        DefKind::Fn => "function",
        DefKind::AssocFn => match cx.hir.get_item(def).map(|item| &item.kind) {
            Some(ItemKind::Fn(f)) if f.sig.has_self => "method",
            _ => "associated function",
        },
        DefKind::Struct => "struct",
        DefKind::Enum => "enum",
        DefKind::Union => "union",
        DefKind::Trait => "trait",
        DefKind::Mod => "module",
        DefKind::TyAlias => "type alias",
        DefKind::Const => "constant",
        DefKind::AssocConst => "associated constant",
        DefKind::Static { .. } => "static",
        DefKind::Variant => "variant",
        DefKind::Macro(..) => "macro",
        _ => "item",
    }
}

pub fn expression(cx: &BodyCx<'_>, e: ExprId) {
    if !cx.wants(DEPRECATED) {
        return;
    }
    let set = |span| cx.levels.of_node(span).unwrap_or(cx.set);
    let span = cx.span(e);
    let set_of = || {
        (cx.around(e).chain([e]))
            .find_map(|e| cx.levels.of_node(cx.span(e)))
            .unwrap_or(cx.set)
    };
    match cx.kind(e) {
        ExprKind::MethodCall { segment, .. } => {
            if let Some(def) = cx.callee(e) {
                report(cx, set_of(), def, segment.ident.span);
            }
        }
        ExprKind::Path(path) => {
            let written = match path {
                QPath::Resolved(..) => span,
                QPath::TypeRelative(_, segment) => segment.ident.span,
                QPath::LangItem(..) => return,
            };
            if let Some(def) = cx.path_def(e) {
                report(cx, set_of(), def, written);
            }
            types_in_path(cx, set_of(), path);
        }
        ExprKind::Struct { path, .. } => {
            if let QPath::Resolved(_, path) = path
                && let Some(def) = path.res.def_id()
            {
                report(cx, set_of(), def, path.span);
            }
        }
        ExprKind::Cast(_, ty) | ExprKind::Type(_, ty) => types(cx, set(span), ty),
        ExprKind::Field(base, name) => {
            if let Kind::Adt(def, _) = *cx.peel_refs(cx.ty_adjusted(*base)).kind() {
                field(cx, set_of(), def, *name);
            }
        }
        _ => {}
    }
}

fn field(cx: &Cx<'_>, set: SetId, def: DefId, name: urc_span::Ident) {
    let ItemNode::Item(item) = &cx.inputs.resolver.nodes[def.0 as usize] else {
        return;
    };
    let ast::ItemKind::Struct(data, ..) = &item.kind else {
        return;
    };
    let ast::VariantData::Struct { fields, .. } = data else {
        return;
    };
    let Some(field) = fields
        .iter()
        .find(|field| field.ident.is_some_and(|ident| ident.name == name.name))
    else {
        return;
    };
    if let Some(Deprecation { note }) = written(&field.attrs)
        && !is_exempt(cx, cx.def)
    {
        emit(
            cx,
            set,
            "field",
            &format!("{}::{}", path(cx, def), name),
            name.span,
            note,
        );
    }
}

pub fn pattern(cx: &BodyCx<'_>, p: PatId) {
    let (PatKind::Path(path) | PatKind::TupleStruct { path, .. } | PatKind::Struct { path, .. }) =
        cx.pat(p)
    else {
        return;
    };
    if let QPath::Resolved(_, path) = path
        && cx.wants(DEPRECATED)
        && let Some(def) = path.res.def_id()
    {
        report(cx, cx.set, def, path.span);
    }
}

/// The types that a type is written with.
pub fn types(cx: &Cx<'_>, set: SetId, ty: &Ty) {
    match &ty.kind {
        TyKind::Path(path) => {
            if let QPath::Resolved(_, path) = path
                && let Some(def) = path.res.def_id()
            {
                report(cx, set, def, path.span);
            }
            types_in_path(cx, set, path);
        }
        TyKind::Ref(_, _, ty) | TyKind::Ptr(_, ty) | TyKind::Slice(ty) | TyKind::Array(ty, _) => {
            types(cx, set, ty)
        }
        TyKind::Tup(all) => all.iter().for_each(|ty| types(cx, set, ty)),
        TyKind::TraitObject(all) | TyKind::Opaque { bounds: all, .. } => bounds(cx, set, all),
        TyKind::FnPtr(f) => f
            .inputs
            .iter()
            .chain(&f.output)
            .for_each(|ty| types(cx, set, ty)),
        _ => {}
    }
}

fn types_in_path(cx: &Cx<'_>, set: SetId, path: &QPath) {
    let segments = match path {
        QPath::Resolved(of, path) => {
            of.iter().for_each(|ty| types(cx, set, ty));
            &path.segments[..]
        }
        QPath::TypeRelative(of, segment) => {
            types(cx, set, of);
            std::slice::from_ref(segment)
        }
        QPath::LangItem(..) => return,
    };
    for segment in segments {
        for arg in segment.args.iter().flat_map(|args| &args.args) {
            if let GenericArg::Type(ty) = arg {
                types(cx, set, ty);
            }
        }
    }
}

fn bounds(cx: &Cx<'_>, set: SetId, bounds: &[GenericBound]) {
    for bound in bounds {
        if let GenericBound::Trait { trait_ref, .. } = bound
            && let Some(def) = trait_ref.path.res.def_id()
        {
            report(cx, set, def, trait_ref.path.span);
        }
    }
}

pub fn item(cx: &Cx<'_>, item: &Item) {
    if !cx.wants(DEPRECATED) {
        return;
    }
    let one = |ty: &Ty| types(cx, cx.set, ty);
    let fields = |data: &VariantData| {
        for field in &data.fields {
            types(
                cx,
                cx.levels.of_node(field.span).unwrap_or(cx.set),
                &field.ty,
            );
        }
    };
    match &item.kind {
        ItemKind::Fn(f) => f.sig.inputs.iter().chain(&f.sig.output).for_each(one),
        ItemKind::Const { ty, .. } | ItemKind::Static { ty, .. } => one(ty),
        ItemKind::Struct { data, .. } | ItemKind::Union { data, .. } => fields(data),
        ItemKind::Enum { variants, .. } => {
            variants.iter().for_each(|variant| fields(&variant.data))
        }
        ItemKind::TyAlias { ty: Some(ty), .. } => one(ty),
        ItemKind::Impl(i) => {
            one(&i.self_ty);
            if let Some(of) = &i.of_trait
                && let Some(def) = of.path.res.def_id()
            {
                report(cx, cx.set, def, of.path.span);
            }
        }
        ItemKind::Trait(t) => bounds(cx, cx.set, &t.supertraits),
        _ => {}
    }
}

pub fn local(cx: &BodyCx<'_>, stmt: &Stmt) {
    if let StmtKind::Let { ty: Some(ty), .. } = &stmt.kind
        && cx.wants(DEPRECATED)
    {
        types(cx, cx.levels.of_node(stmt.span).unwrap_or(cx.set), ty);
    }
}

pub fn imports(cx: &Cx<'_>) {
    if !cx.wants(DEPRECATED) {
        return;
    }
    let r = cx.inputs.resolver;
    let imported = r.imported();
    for (module, item) in &r.uses {
        if !cx.is_local(*module) || is_exempt(cx, *module) {
            continue;
        }
        let is_inside = |span: Span| {
            span.ctxt == item.span.ctxt && item.span.lo <= span.lo && span.hi <= item.span.hi
        };
        for import in imported
            .iter()
            .filter(|import| import.module == *module && is_inside(import.span))
        {
            let Some(&def) = import
                .defs
                .iter()
                .find(|&&def| deprecation(cx, def).is_some())
            else {
                continue;
            };
            let set = (cx.levels.of_node(item.span))
                .or_else(|| super::imports::set_of(cx, *module))
                .unwrap_or(cx.set);
            report(cx, set, def, import.span);
        }
    }
    for (def, call) in r.deprecated_macros(cx.inputs.krate) {
        let ItemNode::Item(item) = &r.nodes[def.0 as usize] else {
            continue;
        };
        if let Some(Deprecation { note }) = written(&item.attrs) {
            let name = item.ident;
            let span = Span {
                hi: call.lo + name.as_str().len() as u32,
                ..call
            };
            emit(cx, cx.set_around(span), "macro", &path(cx, def), span, note);
        }
    }
}
