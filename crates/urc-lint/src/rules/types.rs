//! Types as they are written. Ported from clippy's `types`.

use crate::cx::Cx;
use crate::diag::{Applicability, Finding};
use crate::lint::levels::SetId;
use crate::lint::*;
use crate::tree::SpanExt;
use urc_hir::*;
use urc_ty::lower_ty::TyLowerer;

#[derive(Clone, Copy)]
struct Place {
    in_body: bool,
    is_exported: bool,
    is_nested: bool,
    set: SetId,
}

pub fn item(cx: &Cx<'_>, item: &Item) {
    let place = Place {
        in_body: false,
        is_exported: cx.is_exported(item.def),
        is_nested: false,
        set: cx.set,
    };
    let of_trait = |def: Option<DefId>| {
        def.and_then(|def| cx.hir.get_item(def))
            .is_some_and(|item| matches!(&item.kind, ItemKind::Impl(i) if i.of_trait.is_some()))
    };
    if of_trait(cx.hir.parent(item.def)) {
        return;
    }
    match &item.kind {
        ItemKind::Fn(f) if !f.foreign => {
            f.sig
                .inputs
                .iter()
                .chain(&f.sig.output)
                .for_each(|ty| check(cx, ty, place));
        }
        ItemKind::Const { ty, .. }
        | ItemKind::Static {
            ty, foreign: false, ..
        } => check(cx, ty, place),
        ItemKind::Struct { data, .. } | ItemKind::Union { data, .. } => {
            fields(cx, data, place, false)
        }
        ItemKind::Enum { variants, .. } => {
            variants
                .iter()
                .for_each(|variant| fields(cx, &variant.data, place, true));
        }
        ItemKind::TyAlias { ty: Some(ty), .. }
            if (cx.hir.parent(item.def).and_then(|def| cx.hir.get_item(def)))
                .is_some_and(|parent| matches!(parent.kind, ItemKind::Trait(_))) =>
        {
            check(cx, ty, place)
        }
        _ => {}
    }
}

fn fields(cx: &Cx<'_>, data: &VariantData, place: Place, is_variant: bool) {
    for field in &data.fields {
        if field.span.from_expansion() {
            continue;
        }
        let is_public = is_variant || matches!(field.vis, Vis::Public);
        let set = cx.levels.of_node(field.span).unwrap_or(place.set);
        check(
            cx,
            &field.ty,
            Place {
                is_exported: place.is_exported && is_public,
                set,
                ..place
            },
        );
    }
}

/// The type of a `let`.
pub fn local(cx: &Cx<'_>, ty: &Ty, set: SetId) {
    check(
        cx,
        ty,
        Place {
            in_body: true,
            is_exported: false,
            is_nested: false,
            set,
        },
    );
}

fn check(cx: &Cx<'_>, ty: &Ty, place: Place) {
    if ty.span.from_expansion() {
        return;
    }
    if !place.is_nested && cx.wants(TYPE_COMPLEXITY) {
        let mut score = 0;
        complexity(ty, 1, &mut score);
        if score > cx.inputs.conf.type_complexity_threshold {
            let message =
                "very complex type used. Consider factoring parts into `type` definitions";
            cx.emit_at(place.set, Finding::new(TYPE_COMPLEXITY, ty.span, message));
            return;
        }
    }
    let nested = Place {
        is_nested: true,
        ..place
    };
    bare_object(cx, ty, place);
    match &ty.kind {
        TyKind::Path(path) => {
            let may_change = !place.is_exported || !cx.inputs.conf.avoid_breaking_exported_api;
            if may_change
                && let Some(name) = std_name(cx, ty)
                && (owned_cow(cx, name, ty, place) || !place.in_body && known(cx, name, ty, place))
            {
                return;
            }
            if place.in_body && is_dyn_needed(cx) {
                return;
            }
            let segments = match path {
                QPath::Resolved(of, path) => {
                    if let Some(ty) = of {
                        check(cx, ty, nested);
                    }
                    &path.segments[..]
                }
                QPath::TypeRelative(ty, segment) => {
                    check(cx, ty, nested);
                    std::slice::from_ref(segment)
                }
                QPath::LangItem(..) => &[],
            };
            for args in segments.iter().filter_map(|segment| segment.args.as_ref()) {
                for arg in &args.args {
                    if let GenericArg::Type(ty) = arg {
                        check(cx, ty, nested);
                    }
                }
            }
        }
        TyKind::Ref(_, mutability, inner) => {
            if *mutability == Mutability::Mut || !borrowed_box(cx, ty, inner, place) {
                check(cx, inner, nested);
            }
        }
        TyKind::Slice(ty) | TyKind::Array(ty, _) | TyKind::Ptr(_, ty) => check(cx, ty, nested),
        TyKind::Tup(types) => types.iter().for_each(|ty| check(cx, ty, nested)),
        _ => {}
    }
}

fn is_dyn_needed(cx: &Cx<'_>) -> bool {
    cx.hir.edition_of(cx.inputs.root) >= urc_span::Edition::E2021
}

/// `&Trait`, before the edition that took it away
fn bare_object(cx: &Cx<'_>, ty: &Ty, place: Place) {
    if !matches!(ty.kind, TyKind::TraitObject(_)) || is_dyn_needed(cx) {
        return;
    }
    let text = cx.snippet(ty.span);
    if text.is_empty() || text.starts_with("dyn") || text.starts_with('(') {
        return;
    }
    let start = ty.span.with_hi(ty.span.lo);
    let finding = Finding::new(
        BARE_TRAIT_OBJECTS,
        ty.span,
        "trait objects without an explicit `dyn` are deprecated",
    )
    .suggest(
        "if this is a dyn-compatible trait, use `dyn`",
        start,
        "dyn ",
        Applicability::Maybe,
    );
    cx.emit_at(place.set, finding);
}

fn complexity(ty: &Ty, nest: u64, score: &mut u64) {
    let (add, deeper) = match &ty.kind {
        TyKind::Infer => (1, 0),
        TyKind::Ptr(..) | TyKind::Ref(..) => (1, 0),
        TyKind::Path(_) | TyKind::Slice(_) | TyKind::Tup(_) | TyKind::Array(..) => (10 * nest, 1),
        TyKind::FnPtr(f) if f.abi == Abi::Rust => (50 * nest, 1),
        TyKind::TraitObject(_) => (20 * nest, 0),
        _ => (0, 0),
    };
    *score += add;
    let nest = nest + deeper;
    let of_args = |args: &GenericArgs, score: &mut u64| {
        for arg in &args.args {
            match arg {
                GenericArg::Type(ty) => complexity(ty, nest, score),
                GenericArg::Infer => *score += 1,
                GenericArg::Const(_) => {}
            }
        }
        for constraint in &args.constraints {
            if let AssocConstraintKind::Equality(ty) = &constraint.kind {
                complexity(ty, nest, score);
            }
        }
    };
    let of_segments = |segments: &[PathSegment], score: &mut u64| {
        segments
            .iter()
            .filter_map(|s| s.args.as_ref())
            .for_each(|args| of_args(args, score));
    };
    match &ty.kind {
        TyKind::Ptr(_, ty) | TyKind::Ref(_, _, ty) | TyKind::Slice(ty) | TyKind::Array(ty, _) => {
            complexity(ty, nest, score)
        }
        TyKind::Tup(types) => types.iter().for_each(|ty| complexity(ty, nest, score)),
        TyKind::FnPtr(f) => {
            f.inputs
                .iter()
                .chain(&f.output)
                .for_each(|ty| complexity(ty, nest, score));
        }
        TyKind::Path(QPath::Resolved(of, path)) => {
            if let Some(ty) = of {
                complexity(ty, nest, score);
            }
            of_segments(&path.segments, score);
        }
        TyKind::Path(QPath::TypeRelative(ty, segment)) => {
            complexity(ty, nest, score);
            of_segments(std::slice::from_ref(segment), score);
        }
        TyKind::TraitObject(bounds) | TyKind::Opaque { bounds, .. } => {
            for bound in bounds {
                if let GenericBound::Trait { trait_ref, .. } = bound {
                    of_segments(&trait_ref.path.segments, score);
                }
            }
        }
        _ => {}
    }
}

fn path_of(ty: &Ty) -> Option<&Path> {
    match &ty.kind {
        TyKind::Path(QPath::Resolved(None, path)) => Some(path),
        _ => None,
    }
}

/// The name of the standard library's type that a path means.
fn std_name(cx: &Cx<'_>, ty: &Ty) -> Option<&'static str> {
    let Res::Def(DefKind::Struct | DefKind::Enum, def) = path_of(ty)?.res else {
        return None;
    };
    cx.inputs.std_names.ty(cx.tcx, def)
}

fn args_of(ty: &Ty) -> impl Iterator<Item = &Ty> {
    let args = path_of(ty)
        .and_then(|path| path.segments.last())
        .and_then(|s| s.args.as_ref());
    args.into_iter()
        .flat_map(|args| &args.args)
        .filter_map(|arg| match arg {
            GenericArg::Type(ty) => Some(ty),
            _ => None,
        })
}

fn known(cx: &Cx<'_>, name: &str, ty: &Ty, place: Place) -> bool {
    let emit = |finding| {
        cx.emit_at(place.set, finding);
        true
    };
    if name == "LinkedList" {
        let message =
            "you seem to be using a `LinkedList`! Perhaps you meant some other data structure?";
        return emit(Finding::new(LINKEDLIST, ty.span, message).help("a `VecDeque` might work"));
    }
    let Some(arg) = args_of(ty).next() else {
        return false;
    };
    let inner = std_name(cx, arg);
    let mut found = false;
    if name == "Box"
        && let Some(
            inner @ ("HashMap" | "Vec" | "HashSet" | "VecDeque" | "LinkedList" | "BTreeMap"
            | "BTreeSet" | "BinaryHeap" | "String"),
        ) = inner
    {
        let content = if inner == "String" {
            inner.to_owned()
        } else {
            format!("{inner}<..>")
        };
        let message = format!(
            "you seem to be trying to use `Box<{content}>`. Consider using just `{content}`"
        );
        found |= emit(Finding::new(BOX_COLLECTION, ty.span, message).help(format!(
            "`{content}` is already on the heap, `Box<{content}>` makes an extra allocation"
        )));
    }
    if matches!(name, "Box" | "Rc" | "Arc") {
        found |= allocation(cx, name, ty, arg, inner, place);
    }
    if let ("Rc" | "Arc", Some(buffer @ ("String" | "OsString" | "PathBuf" | "Vec"))) =
        (name, inner)
    {
        let better = match buffer {
            "String" => "str".to_owned(),
            "OsString" => "std::ffi::OsStr".to_owned(),
            "PathBuf" => "std::path::Path".to_owned(),
            _ => format!(
                "[{}]",
                args_of(arg).next().map_or("_", |ty| cx.snippet(ty.span))
            ),
        };
        let message = format!("usage of `{name}<T>` when `T` is a buffer type");
        let finding = Finding::new(RC_BUFFER, ty.span, message);
        found |= emit(finding.suggest("try", arg.span, better, Applicability::Maybe));
    }
    if name == "Vec" && inner == Some("Box") && args_of(ty).count() == 1 {
        found |= vec_box(cx, ty, arg, place);
    }
    if name == "Option" && inner == Some("Option") {
        let text = cx.snippet(arg.span);
        let finding = Finding::new(OPTION_OPTION, ty.span, "use of `Option<Option<T>>`");
        found |= emit(finding.help(format!(
            "consider using `{text}`, or a custom enum if you need to distinguish all 3 cases"
        )));
    }
    if name == "Rc" && inner == Some("Mutex") {
        found |= emit(
            Finding::new(RC_MUTEX, ty.span, "usage of `Rc<Mutex<_>>`")
                .help("consider using `Rc<RefCell<_>>` or `Arc<Mutex<_>>` instead"),
        );
    }
    found
}

/// Whether the type is known to be sized: written without parameters that may not be.
fn is_sized(cx: &Cx<'_>, ty: &Ty) -> bool {
    let ty = TyLowerer::new(cx.tcx, cx.def).lower(ty);
    cx.implements(ty, "Sized")
}

fn allocation(
    cx: &Cx<'_>,
    outer: &str,
    ty: &Ty,
    arg: &Ty,
    inner: Option<&str>,
    place: Place,
) -> bool {
    if matches!(arg.kind, TyKind::Ref(..)) {
        let text = cx.snippet(arg.span);
        let message = format!("usage of `{outer}<{text}>`");
        cx.emit_at(
            place.set,
            Finding::new(REDUNDANT_ALLOCATION, ty.span, message)
                .suggest("try", ty.span, text, Applicability::Maybe)
                .note(format!(
                    "`{text}` is already a pointer, `{outer}<{text}>` allocates a pointer on the heap"
                )),
        );
        return true;
    }
    let Some(inner @ ("Box" | "Rc" | "Arc")) = inner else {
        return false;
    };
    let Some(pointee) = args_of(arg).next().filter(|ty| is_sized(cx, ty)) else {
        return false;
    };
    let text = cx.snippet(pointee.span);
    let whole = format!("{outer}<{inner}<{text}>>");
    let finding = Finding::new(REDUNDANT_ALLOCATION, ty.span, format!("usage of `{whole}`"));
    let note =
        format!("`{inner}<{text}>` is already on the heap, `{whole}` makes an extra allocation");
    cx.emit_at(
        place.set,
        match inner == outer {
            true => finding
                .suggest(
                    "try",
                    ty.span,
                    format!("{outer}<{text}>"),
                    Applicability::Maybe,
                )
                .note(note),
            false => finding.note(note).help(format!(
                "consider using just `{outer}<{text}>` or `{inner}<{text}>`"
            )),
        },
    );
    true
}

fn vec_box(cx: &Cx<'_>, ty: &Ty, boxed: &Ty, place: Place) -> bool {
    let mut args = args_of(boxed);
    let (Some(element), None) = (args.next(), args.next()) else {
        return false;
    };
    let lowered = TyLowerer::new(cx.tcx, cx.def).lower(element);
    let limit = cx.inputs.conf.vec_box_size_threshold;
    if !cx.implements(lowered, "Sized") || cx.size_of(lowered).is_none_or(|size| size >= limit) {
        return false;
    }
    let message = "`Vec<T>` is already on the heap, the boxing is unnecessary";
    let text = format!("Vec<{}>", cx.snippet(element.span));
    let finding = Finding::new(VEC_BOX, ty.span, message);
    cx.emit_at(
        place.set,
        finding.suggest("try", ty.span, text, Applicability::Maybe),
    );
    true
}

fn owned_cow(cx: &Cx<'_>, name: &str, ty: &Ty, place: Place) -> bool {
    if name != "Cow" {
        return false;
    }
    let Some(owned) = args_of(ty).next() else {
        return false;
    };
    let better = match std_name(cx, owned) {
        Some("String") => "str".to_owned(),
        Some("CString") => "std::ffi::CStr".to_owned(),
        Some("OsString") => "std::ffi::OsStr".to_owned(),
        Some("PathBuf") => "std::path::Path".to_owned(),
        Some("Vec") => {
            let text = cx.snippet(owned.span);
            match text
                .split_once('<')
                .and_then(|(_, args)| args.strip_suffix('>'))
            {
                Some(element) => format!("[{element}]"),
                None => return false,
            }
        }
        _ => return false,
    };
    let finding = Finding::new(OWNED_COW, owned.span, "needlessly owned Cow type");
    cx.emit_at(
        place.set,
        finding.suggest("use", owned.span, better, Applicability::Maybe),
    );
    true
}

fn borrowed_box(cx: &Cx<'_>, ty: &Ty, inner: &Ty, place: Place) -> bool {
    if std_name(cx, inner) != Some("Box") || path_of(inner).is_none_or(|p| p.segments.len() != 1) {
        return false;
    }
    let Some(boxed) = args_of(inner).next() else {
        return false;
    };
    let is_object = matches!(boxed.kind, TyKind::TraitObject(_));
    if let TyKind::TraitObject(bounds) = &boxed.kind
        && bounds.iter().any(|bound| match bound {
            GenericBound::Trait { trait_ref, .. } => trait_ref
                .path
                .segments
                .last()
                .is_some_and(|s| s.ident.as_str() == "Any"),
            _ => false,
        })
    {
        return true;
    }
    let text = cx.snippet(boxed.span);
    let whole = cx.snippet(ty.span);
    let before = whole
        .split_once(cx.snippet(inner.span))
        .map_or("&", |(before, _)| before);
    let better = match is_object && text.contains(" + ") {
        true => format!("{before}({text})"),
        false => format!("{before}{text}"),
    };
    let mut finding = Finding::new(
        BORROWED_BOX,
        ty.span,
        "you seem to be trying to use `&Box<T>`",
    )
    .suggest(
        "consider using just `&T`",
        ty.span,
        better,
        Applicability::Maybe,
    );
    if is_object {
        finding =
            finding.help("call `.as_ref()` to convert the `&Box<dyn Trait>` to a `&dyn Trait`");
    }
    cx.emit_at(place.set, finding);
    true
}
