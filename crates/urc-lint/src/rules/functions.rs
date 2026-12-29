//! What functions take and return, and what they are called. Ported from clippy's `functions`,
//! `ptr`, `new_without_default`, `inherent_to_string`, `self_named_constructors`,
//! `from_over_into` and the parts of `methods` about their declarations.

use crate::attrs;
use crate::cx::{BodyCx, Cx};
use crate::diag::{Applicability, Finding};
use crate::early::{EarlyCx, FnPlace};
use crate::lint::*;
use crate::tree::{Role, SpanExt};
use urc_hir::*;
use urc_span::{Edition, Span};
use urc_syntax::ast;
use urc_ty::{Predicate, Ty as Type, TyKind as Kind};

// ---------------------------------------------------------------------------------------------
// As they are written

pub fn early(cx: &mut EarlyCx<'_>, f: &ast::Fn, span: Span, place: FnPlace) {
    let is_rust = match &f.sig.header.ext {
        ast::Extern::None => true,
        ast::Extern::Explicit(abi, _) => abi.symbol.as_str() == "Rust",
        ast::Extern::Implicit(_) => false,
    };
    let inputs = &f.sig.decl.inputs;
    let limit = cx.inputs.conf.too_many_arguments_threshold as usize;
    if is_rust
        && inputs.len() > limit
        && !matches!(place, FnPlace::Foreign | FnPlace::Impl { of_trait: true })
    {
        let message = format!(
            "this function has too many arguments ({}/{limit})",
            inputs.len()
        );
        cx.emit(Finding::new(TOO_MANY_ARGUMENTS, header(f, span), message));
    }
    if f.body.is_some() {
        underscore_arguments(cx, inputs);
        too_many_lines(cx, f, span);
    }
}

fn header(f: &ast::Fn, span: Span) -> Span {
    let hi = match &f.sig.decl.output {
        ast::FnRetTy::Ty(ty) => ty.span.hi,
        ast::FnRetTy::Default(_) => f.sig.span.hi,
    };
    match f.sig.span.ctxt == span.ctxt {
        true => f.sig.span.with_hi(hi.max(f.sig.span.lo)),
        false => span,
    }
}

fn underscore_arguments(cx: &mut EarlyCx<'_>, inputs: &[ast::Param]) {
    let names: Vec<(&str, Span)> = (inputs.iter())
        .filter_map(|param| match &param.pat.kind {
            ast::PatKind::Ident(_, name, None) => Some((name.as_str(), param.pat.span)),
            _ => None,
        })
        .collect();
    for (at, (name, _)) in names.iter().enumerate() {
        if let Some(name) = name.strip_prefix('_')
            && let Some((_, span)) = names[..at].iter().find(|(other, _)| *other == name)
        {
            let message = format!(
                "`{name}` already exists, having another argument having almost the same name makes code comprehension and documentation more difficult"
            );
            cx.emit(Finding::new(DUPLICATE_UNDERSCORE_ARGUMENT, *span, message));
        }
    }
}

fn too_many_lines(cx: &mut EarlyCx<'_>, f: &ast::Fn, span: Span) {
    let limit = cx.inputs.conf.too_many_lines_threshold as usize;
    let Some(body) = &f.body else { return };
    if !cx.is_on(TOO_MANY_LINES) || body.span.from_expansion() {
        return;
    }
    let text = cx.text(body.span);
    if text.matches('\n').count() < limit {
        return;
    }
    let comments = crate::cx::comments(text);
    let mut code = text.to_owned();
    for comment in comments {
        code = code.replacen(comment, &"\n".repeat(comment.matches('\n').count()), 1);
    }
    let inside = code.trim().trim_start_matches('{').trim_end_matches('}');
    let lines = inside
        .lines()
        .filter(|line| !line.trim().is_empty())
        .count();
    if lines > limit {
        let message = format!("this function has too many lines ({lines}/{limit})");
        cx.emit(Finding::new(TOO_MANY_LINES, header(f, span), message));
    }
}

// ---------------------------------------------------------------------------------------------
// As they are typed

/// A function and where it is.
struct Decl<'a> {
    item: &'a Item,
    f: &'a FnItem,
    /// The impl or trait around it.
    container: Option<&'a Item>,
    is_exported: bool,
    attributes: &'a [ast::Attribute],
}

impl Decl<'_> {
    fn in_trait(&self) -> bool {
        self.container
            .is_some_and(|item| matches!(item.kind, ItemKind::Trait(_)))
    }

    fn of_trait(&self) -> bool {
        self.container
            .is_some_and(|item| matches!(&item.kind, ItemKind::Impl(i) if i.of_trait.is_some()))
    }

    fn header(&self) -> Span {
        let span = self.f.sig_span;
        match &self.f.sig.output {
            Some(ty) if ty.span.ctxt == span.ctxt => span.with_hi(ty.span.hi),
            _ => span,
        }
    }
}

pub fn item<'a>(cx: &Cx<'a>, item: &'a Item, f: &'a FnItem) {
    if f.foreign {
        return;
    }
    let decl = Decl {
        item,
        f,
        container: f.container.and_then(|def| cx.hir.get_item(def)),
        is_exported: cx.is_exported(item.def),
        attributes: cx.inputs.attributes_of(item.def),
    };
    let sig = cx.tcx.fn_sig(item.def);
    errors(cx, &decl, awaited(cx, &decl, sig.output()));
    must_use(cx, &decl, sig.output());
    mut_from_ref(cx, &decl);
    if let Some(container) = decl.container {
        methods(
            cx,
            &decl,
            container,
            sig.inputs().first().copied(),
            sig.output(),
        );
    }
    if f.body.is_none() && f.sig.abi == Abi::Rust {
        for (ty, input) in sig.inputs().iter().zip(&f.sig.inputs) {
            if let Some(arg) = Owned::new(cx, *ty, input)
                && !arg.mutable
            {
                cx.emit(arg.finding(cx, Vec::new()));
            }
        }
    }
}

/// What the function gives in the end: for an `async fn`, the type it's written with.
fn awaited(cx: &Cx<'_>, decl: &Decl<'_>, output: Type) -> Type {
    match &decl.f.sig.output {
        Some(ty) if decl.f.sig.is_async => {
            urc_ty::lower_ty::TyLowerer::new(cx.tcx, decl.item.def).lower(ty)
        }
        _ => output,
    }
}

fn errors(cx: &Cx<'_>, decl: &Decl<'_>, output: Type) {
    let (Some(written), Kind::Adt(_, args)) = (&decl.f.sig.output, output.kind()) else {
        return;
    };
    if !cx.is(output, "Result") || args.as_slice().len() != 2 || decl.of_trait() {
        return;
    }
    let error = args.ty(1);
    if error.is_unit() && decl.is_exported && (!cx.inputs.is_no_std() || cx.msrv(1, 81)) {
        let message = "this returns a `Result<_, ()>`";
        cx.emit(
            Finding::new(RESULT_UNIT_ERR, decl.header(), message)
                .help("use a custom `Error` type instead"),
        );
    }
    let limit = cx.inputs.conf.large_error_threshold;
    if !cx.wants(RESULT_LARGE_ERR) {
        return;
    }
    let message = "the `Err`-variant returned from this function is very large";
    let name = urc_ty::print::ty_to_string(error);
    let help = format!(
        "try reducing the size of `{name}`, for example by boxing large elements or replacing it with `Box<{name}>`"
    );
    if let Kind::Adt(def, args) = *error.kind()
        && cx.is_local(def)
        && cx.tcx.adt_def(def).is_enum()
    {
        let adt = cx.tcx.adt_def(def);
        let largest = (adt.variants.iter())
            .map(|variant| {
                let sizes = variant
                    .fields
                    .iter()
                    .map(|field| cx.approximate_size(field.ty.subst(args)));
                (sizes.sum::<u64>(), variant)
            })
            .max_by_key(|(size, _)| *size);
        if let Some((size, variant)) = largest
            && size >= limit
        {
            let mut finding = Finding::new(RESULT_LARGE_ERR, written.span, message);
            if let Some(Variant { span, .. }) = variant_item(cx, def, variant.def) {
                finding = finding.also(
                    *span,
                    format!("the largest variant contains at least {size} bytes"),
                );
            }
            cx.emit(finding.help(help));
        }
        return;
    }
    let size = cx.approximate_size(error);
    if size >= limit {
        cx.emit(
            Finding::new(RESULT_LARGE_ERR, written.span, message)
                .label(format!("the `Err`-variant is at least {size} bytes"))
                .help(help),
        );
    }
}

fn variant_item<'a>(cx: &Cx<'a>, of: DefId, variant: DefId) -> Option<&'a Variant> {
    match &cx.hir.get_item(of)?.kind {
        ItemKind::Enum { variants, .. } => variants.iter().find(|v| v.def == variant),
        _ => None,
    }
}

fn returns_unit(f: &FnItem) -> bool {
    match f.sig.output.as_ref().map(|ty| &ty.kind) {
        None | Some(TyKind::Never) => true,
        Some(TyKind::Tup(types)) => types.is_empty(),
        _ => false,
    }
}

fn must_use(cx: &Cx<'_>, decl: &Decl<'_>, output: Type) {
    let attribute = attrs::find(decl.attributes, "must_use");
    let Some(attribute) = attribute else {
        must_use_candidate(cx, decl, output);
        return;
    };
    if attribute.span.from_expansion() {
        return;
    }
    let remove = |finding: Finding| match decl.attributes {
        [_] => finding.suggest(
            "remove the attribute",
            attribute.span,
            "",
            Applicability::Exact,
        ),
        _ => finding.help("remove `must_use`"),
    };
    let has_reason = attrs::value(attribute).is_some();
    if returns_unit(decl.f) {
        let message = "this unit-returning function has a `#[must_use]` attribute";
        cx.emit(remove(Finding::new(MUST_USE_UNIT, decl.header(), message)));
    } else if !has_reason && cx.is_must_use(output) {
        if decl.f.sig.is_async && !cx.is_must_use(awaited(cx, decl, output)) {
            return;
        }
        let message = "this function has a `#[must_use]` attribute with no message, but returns a type already considered as `#[must_use]`";
        let finding = remove(Finding::new(DOUBLE_MUST_USE, decl.header(), message));
        cx.emit(
            finding
                .note("alternatively, you may add an explicit reason to the `must_use` attribute"),
        );
    } else if !has_reason {
        let message = "`#[must_use]` attribute without a reason";
        let help = "add a reason why the value must be used";
        cx.emit(
            Finding::new(MUST_USE_WITHOUT_REASON, attribute.span, message).suggest(
                help,
                attribute.span,
                "#[must_use = \"<REASON>\"]",
                Applicability::Placeholders,
            ),
        );
    }
}

fn must_use_candidate(cx: &Cx<'_>, decl: &Decl<'_>, output: Type) {
    let Some(body) = decl.f.body else { return };
    let is_macro = ["proc_macro", "proc_macro_derive", "proc_macro_attribute"]
        .iter()
        .any(|name| attrs::has(decl.attributes, name));
    if !cx.wants(MUST_USE_CANDIDATE)
        || !decl.is_exported
        || decl.of_trait()
        || decl.f.sig.is_async
        || is_macro
        || decl.f.container.is_none() && attrs::has(decl.attributes, "no_mangle")
        || returns_unit(decl.f)
        || cx.is_must_use(output)
        || decl.item.span.from_expansion()
        || decl.f.container.is_none() && decl.item.name.as_str() == "main"
    {
        return;
    }
    let types = cx.tcx.typeck(body);
    let body = cx.hir.body(body);
    let takes_mutable = body.params.iter().any(|&param| {
        !matches!(body.pat(param).kind, PatKind::Wild) && is_mutable(cx, types.pat_ty(param))
    });
    if takes_mutable || changes_static(cx, body, &types) {
        return;
    }
    let what = if decl.container.is_some() {
        "method"
    } else {
        "function"
    };
    let message = format!("this {what} could have a `#[must_use]` attribute");
    let start = decl.f.sig_span;
    let indent = cx.indent(start);
    cx.emit(
        Finding::new(MUST_USE_CANDIDATE, decl.item.name_span, message).suggest(
            "add the attribute",
            start.with_hi(start.lo),
            format!("#[must_use]\n{indent}"),
            Applicability::Exact,
        ),
    );
}

fn is_mutable(cx: &Cx<'_>, ty: Type) -> bool {
    match *ty.kind() {
        Kind::Bool | Kind::Char | Kind::Int(_) | Kind::Uint(_) | Kind::Float(_) | Kind::Str => {
            false
        }
        Kind::Adt(_, args) => {
            !cx.is_freeze(ty)
                || matches!(cx.std_ty(ty), Some("Rc" | "Arc"))
                    && args
                        .as_slice()
                        .iter()
                        .filter_map(|a| a.as_ty())
                        .any(|ty| is_mutable(cx, ty))
        }
        Kind::Tuple(types) => types.as_slice().iter().any(|&ty| is_mutable(cx, ty)),
        Kind::Array(ty, _) | Kind::Slice(ty) => is_mutable(cx, ty),
        Kind::RawPtr(ty, mutability) | Kind::Ref(ty, mutability) => {
            mutability == Mutability::Mut || is_mutable(cx, ty)
        }
        _ => true,
    }
}

fn changes_static(cx: &Cx<'_>, body: &Body, types: &urc_ty::typeck::TypeckResults) -> bool {
    fn is_static(body: &Body, e: ExprId) -> bool {
        match &body.expr(e).kind {
            ExprKind::Path(QPath::Resolved(_, path)) => !matches!(path.res, Res::Local(_)),
            ExprKind::Path(_) => true,
            ExprKind::Field(inner, _) | ExprKind::Index(inner, ..) => is_static(body, *inner),
            _ => false,
        }
    }
    let changes = |e: ExprId| is_static(body, e) && is_mutable(cx, types.expr_ty(e));
    crate::tree::any(body, body.value, &mut |e| match &body.expr(e).kind {
        ExprKind::Call(_, args) => args.iter().any(|&e| changes(e)),
        ExprKind::MethodCall { receiver, args, .. } => {
            changes(*receiver) || args.iter().any(|&e| changes(e))
        }
        ExprKind::Assign(target, _) | ExprKind::AssignOp(_, target, _) => is_static(body, *target),
        ExprKind::AddrOf(_, Mutability::Mut, target) => is_static(body, *target),
        _ => false,
    })
}

/// The lifetimes in a type, with the mutability of the reference that has it, if it's one.
fn lifetimes(ty: &Ty, found: &mut Vec<(Lifetime, Option<Mutability>, Span)>) {
    let of_args = |args: &GenericArgs, found: &mut Vec<_>| {
        found.extend(
            args.lifetimes
                .iter()
                .map(|lifetime| (lifetime.clone(), None, args.span)),
        );
        for arg in &args.args {
            if let GenericArg::Type(ty) = arg {
                lifetimes(ty, found);
            }
        }
        for constraint in &args.constraints {
            if let AssocConstraintKind::Equality(ty) = &constraint.kind {
                lifetimes(ty, found);
            }
        }
    };
    let of_path = |path: &Path, found: &mut Vec<_>| {
        if let Some(left_out) = &path.left_out {
            found.extend(
                left_out
                    .iter()
                    .map(|lifetime| (lifetime.clone(), None, path.span)),
            );
        }
        for args in path
            .segments
            .iter()
            .filter_map(|segment| segment.args.as_ref())
        {
            of_args(args, found);
        }
    };
    match &ty.kind {
        TyKind::Ref(lifetime, mutability, inner) => {
            found.push((lifetime.clone(), Some(*mutability), ty.span));
            lifetimes(inner, found);
        }
        TyKind::Ptr(_, ty) | TyKind::Slice(ty) | TyKind::Array(ty, _) | TyKind::Pat(ty, _) => {
            lifetimes(ty, found)
        }
        TyKind::Tup(types) => types.iter().for_each(|ty| lifetimes(ty, found)),
        TyKind::Path(QPath::Resolved(of, path)) => {
            if let Some(ty) = of {
                lifetimes(ty, found);
            }
            of_path(path, found);
        }
        TyKind::Path(QPath::TypeRelative(ty, segment)) => {
            lifetimes(ty, found);
            if let Some(args) = &segment.args {
                of_args(args, found);
            }
        }
        TyKind::TraitObject(bounds) | TyKind::Opaque { bounds, .. } => {
            for bound in bounds {
                match bound {
                    GenericBound::Trait { trait_ref, .. } => of_path(&trait_ref.path, found),
                    GenericBound::Outlives(lifetime) => {
                        found.push((lifetime.clone(), None, ty.span))
                    }
                    GenericBound::Captures(_) => {}
                }
            }
        }
        _ => {}
    }
}

fn mut_from_ref(cx: &Cx<'_>, decl: &Decl<'_>) {
    let Some(output) = &decl.f.sig.output else {
        return;
    };
    if !cx.wants(MUT_FROM_REF) || decl.of_trait() {
        return;
    }
    let mut outputs = Vec::new();
    lifetimes(output, &mut outputs);
    outputs.retain(|(_, mutability, _)| *mutability == Some(Mutability::Mut));
    if outputs.is_empty() {
        return;
    }
    let mut inputs = Vec::new();
    decl.f
        .sig
        .inputs
        .iter()
        .for_each(|ty| lifetimes(ty, &mut inputs));
    let is_unsafe = || {
        decl.f.sig.safety_unsafe || decl.f.body.is_none_or(|body| {
            let body = cx.hir.body(body);
            crate::tree::any(
                body,
                body.value,
                &mut |e| matches!(&body.expr(e).kind, ExprKind::Block(block, _) if block.unsafe_),
            )
        })
    };
    for (lifetime, _, span) in outputs {
        let from: Vec<_> = inputs
            .iter()
            .filter(|(input, ..)| *input == lifetime)
            .collect();
        if matches!(lifetime, Lifetime::Inferred)
            || from.is_empty()
            || from
                .iter()
                .any(|(_, mutability, _)| *mutability != Some(Mutability::Not))
            || !is_unsafe()
        {
            continue;
        }
        cx.emit(
            Finding::new(MUT_FROM_REF, span, "mutable borrow from immutable input(s)")
                .note_at(from[0].2, "immutable borrow here"),
        );
    }
}

// ---------------------------------------------------------------------------------------------
// Methods

#[derive(Clone, Copy, PartialEq)]
enum SelfKind {
    Value,
    Ref,
    RefMut,
    No,
}

impl SelfKind {
    fn matches(self, cx: &Cx<'_>, of: Type, ty: Type) -> bool {
        match self {
            SelfKind::Value => {
                let inner = match ty.kind() {
                    Kind::Adt(_, args) if matches!(cx.std_ty(ty), Some("Box" | "Rc" | "Arc")) => {
                        args.as_slice().first().and_then(|arg| arg.as_ty())
                    }
                    _ => None,
                };
                ty == of || inner == Some(of)
            }
            SelfKind::Ref | SelfKind::RefMut => {
                let (mutability, name) = match self {
                    SelfKind::Ref => (Mutability::Not, "AsRef"),
                    _ => (Mutability::Mut, "AsMut"),
                };
                match *ty.kind() {
                    _ if self == SelfKind::Ref && ty == of && cx.is_copy(ty) => true,
                    Kind::Ref(inner, m) => m == mutability && inner == of,
                    _ => cx
                        .std_trait(name)
                        .is_some_and(|name| cx.holds(name, ty, &[of])),
                }
            }
            SelfKind::No => [SelfKind::Value, SelfKind::Ref, SelfKind::RefMut]
                .iter()
                .all(|kind| !kind.matches(cx, of, ty)),
        }
    }

    fn describe(self) -> &'static str {
        match self {
            SelfKind::Value => "`self` by value",
            SelfKind::Ref => "`self` by reference",
            SelfKind::RefMut => "`self` by mutable reference",
            SelfKind::No => "no `self`",
        }
    }
}

fn self_ty(cx: &Cx<'_>, container: &Item) -> Type {
    match container.kind {
        ItemKind::Trait(_) => Type::param(0, urc_span::kw::SelfUpper),
        _ => cx.tcx.type_of(container.def),
    }
}

/// Whether what's returned has the type in it, also as what an `impl Trait` gives.
fn gives(cx: &Cx<'_>, output: Type, of: Type) -> bool {
    let mut found = false;
    output.walk(&mut |ty| {
        found |= ty == of;
        match (ty.kind(), of.kind()) {
            (Kind::Adt(a, _), Kind::Adt(b, _)) => found |= a == b,
            (Kind::Alias(urc_ty::AliasKind::Opaque, alias), _) => {
                for bound in cx.tcx.opaque_bounds(alias.def, alias.index) {
                    match bound {
                        Predicate::Projection(_, ty) => found |= gives(cx, ty, of),
                        Predicate::Trait(bound) => {
                            let args = bound.args.as_slice().iter().skip(1);
                            found |= args.filter_map(|a| a.as_ty()).any(|ty| gives(cx, ty, of));
                        }
                        _ => {}
                    }
                }
            }
            (Kind::Alias(..), _) => found = true,
            _ => {}
        }
    });
    found
}

fn methods(cx: &Cx<'_>, decl: &Decl<'_>, container: &Item, first: Option<Type>, output: Type) {
    let of = self_ty(cx, container);
    let name = decl.item.name.as_str();
    let span = decl.item.span.with_lo(decl.f.sig_span.lo);
    let sig = &decl.f.sig;
    if sig.has_self
        && let Some(first) = first
        && !(cx.inputs.conf.avoid_breaking_exported_api && decl.is_exported)
    {
        convention(cx, decl, of, first);
    }
    if decl.of_trait() {
        return;
    }
    if name == "new" && !gives(cx, awaited(cx, decl, output), of) {
        let message = "methods called `new` usually return `Self`";
        cx.emit(Finding::new(NEW_RET_NO_SELF, span, message));
    }
    if decl.in_trait() {
        return;
    }
    if decl.is_exported {
        like_trait(cx, decl, of, first, span);
        without_default(cx, decl, container, of, output, span);
    }
    let Kind::Adt(adt, _) = *of.kind() else {
        return;
    };
    let lower = cx.hir.name(adt).as_str().to_lowercase();
    if !sig.has_self
        && cx.is_local(adt)
        && (name == lower || name.replace('_', "") == lower)
        && gives(cx, output, of)
        && !matches!(output.kind(), Kind::Alias(..))
    {
        let message = format!("constructor `{name}` has the same name as the type");
        cx.emit(Finding::new(SELF_NAMED_CONSTRUCTORS, span, message));
    }
    if name == "to_string"
        && sig.has_self
        && sig.inputs.len() == 1
        && !sig.safety_unsafe
        && sig.abi == Abi::Rust
        && decl.f.generics.params.is_empty()
        && !decl.item.span.from_expansion()
        && cx.is(output, "String")
    {
        let ty = urc_ty::print::ty_to_string(first.map_or(of, |ty| cx.peel_refs(ty)));
        cx.emit(if cx.implements(of, "Display") {
            let message = format!(
                "type `{ty}` implements inherent method `to_string(&self) -> String` which shadows the implementation of `Display`"
            );
            Finding::new(INHERENT_TO_STRING_SHADOW_DISPLAY, span, message)
                .help(format!("remove the inherent method from type `{ty}`"))
        } else {
            let message = format!(
                "implementation of inherent method `to_string(&self) -> String` for type `{ty}`"
            );
            Finding::new(INHERENT_TO_STRING, span, message)
                .help(format!("implement trait `Display` for type `{ty}` instead"))
        });
    }
}

fn convention(cx: &Cx<'_>, decl: &Decl<'_>, of: Type, first: Type) {
    use SelfKind::*;
    let name = decl.item.name.as_str();
    let is_copy = || cx.is_copy(of);
    let of_trait = decl.of_trait();
    let (called, kinds): (String, &[SelfKind]) = if name == "new" {
        ("methods called `new`".into(), &[No])
    } else if name.starts_with("as_") {
        ("methods called `as_*`".into(), &[Ref, RefMut])
    } else if name.starts_with("from_") {
        ("methods called `from_*`".into(), &[No])
    } else if name.starts_with("into_") {
        ("methods called `into_*`".into(), &[Value])
    } else if name.starts_with("is_") {
        ("methods called `is_*`".into(), &[RefMut, Ref, No])
    } else if name == "to_mut" {
        ("methods called `to_mut`".into(), &[RefMut])
    } else if name.starts_with("to_") && name.ends_with("_mut") {
        let what = "methods with the following characteristics: (`to_*` and `*_mut`)";
        (what.into(), &[RefMut])
    } else if name.starts_with("to_") && !decl.in_trait() && !of_trait {
        let (not, kinds): (_, &[SelfKind]) = match is_copy() {
            true => ("", &[Value]),
            false => (" not", &[Ref]),
        };
        let what = "methods with the following characteristics";
        (
            format!("{what}: (`to_*` and `self` type is{not} `Copy`)"),
            kinds,
        )
    } else {
        return;
    };
    // Those of a trait have the names that it gives them.
    if of_trait || ["as_", "from_", "into_", "is_", "to_"].contains(&name) {
        return;
    }
    if cx.is(first, "Pin") || kinds.iter().any(|kind| kind.matches(cx, of, first)) {
        return;
    }
    let usual: Vec<&str> = kinds.iter().map(|kind| kind.describe()).collect();
    let message = format!("{called} usually take {}", usual.join(" or "));
    let span = match decl.f.body.map(|body| cx.hir.body(body)) {
        Some(body) => body.pat(body.params[0]).span,
        None => decl.f.sig.inputs[0].span,
    };
    cx.emit(
        Finding::new(WRONG_SELF_CONVENTION, span, message)
            .help("consider choosing a less ambiguous name"),
    );
}

enum Output {
    Unit,
    Bool,
    Any,
    Ref,
}

/// The methods of well-known traits: the trait, the method, the number of parameters, and how
/// it takes `self` and what it returns.
const TRAIT_METHODS: &[(&str, &str, usize, SelfKind, Output)] = &[
    ("std::ops::Add", "add", 2, SelfKind::Value, Output::Any),
    (
        "std::convert::AsMut",
        "as_mut",
        1,
        SelfKind::RefMut,
        Output::Ref,
    ),
    (
        "std::convert::AsRef",
        "as_ref",
        1,
        SelfKind::Ref,
        Output::Ref,
    ),
    (
        "std::ops::BitAnd",
        "bitand",
        2,
        SelfKind::Value,
        Output::Any,
    ),
    ("std::ops::BitOr", "bitor", 2, SelfKind::Value, Output::Any),
    (
        "std::ops::BitXor",
        "bitxor",
        2,
        SelfKind::Value,
        Output::Any,
    ),
    (
        "std::borrow::Borrow",
        "borrow",
        1,
        SelfKind::Ref,
        Output::Ref,
    ),
    (
        "std::borrow::BorrowMut",
        "borrow_mut",
        1,
        SelfKind::RefMut,
        Output::Ref,
    ),
    ("std::clone::Clone", "clone", 1, SelfKind::Ref, Output::Any),
    ("std::cmp::Ord", "cmp", 2, SelfKind::Ref, Output::Any),
    (
        "std::default::Default",
        "default",
        0,
        SelfKind::No,
        Output::Any,
    ),
    ("std::ops::Deref", "deref", 1, SelfKind::Ref, Output::Ref),
    (
        "std::ops::DerefMut",
        "deref_mut",
        1,
        SelfKind::RefMut,
        Output::Ref,
    ),
    ("std::ops::Div", "div", 2, SelfKind::Value, Output::Any),
    ("std::ops::Drop", "drop", 1, SelfKind::RefMut, Output::Unit),
    ("std::cmp::PartialEq", "eq", 2, SelfKind::Ref, Output::Bool),
    (
        "std::iter::FromIterator",
        "from_iter",
        1,
        SelfKind::No,
        Output::Any,
    ),
    (
        "std::str::FromStr",
        "from_str",
        1,
        SelfKind::No,
        Output::Any,
    ),
    ("std::hash::Hash", "hash", 2, SelfKind::Ref, Output::Unit),
    ("std::ops::Index", "index", 2, SelfKind::Ref, Output::Ref),
    (
        "std::ops::IndexMut",
        "index_mut",
        2,
        SelfKind::RefMut,
        Output::Ref,
    ),
    (
        "std::iter::IntoIterator",
        "into_iter",
        1,
        SelfKind::Value,
        Output::Any,
    ),
    ("std::ops::Mul", "mul", 2, SelfKind::Value, Output::Any),
    ("std::ops::Neg", "neg", 1, SelfKind::Value, Output::Any),
    (
        "std::iter::Iterator",
        "next",
        1,
        SelfKind::RefMut,
        Output::Any,
    ),
    ("std::ops::Not", "not", 1, SelfKind::Value, Output::Any),
    ("std::ops::Rem", "rem", 2, SelfKind::Value, Output::Any),
    ("std::ops::Shl", "shl", 2, SelfKind::Value, Output::Any),
    ("std::ops::Shr", "shr", 2, SelfKind::Value, Output::Any),
    ("std::ops::Sub", "sub", 2, SelfKind::Value, Output::Any),
];

fn like_trait(cx: &Cx<'_>, decl: &Decl<'_>, of: Type, first: Option<Type>, span: Span) {
    let sig = &decl.f.sig;
    let name = decl.item.name.as_str();
    let Some((trait_, _, _, _, _)) =
        TRAIT_METHODS
            .iter()
            .find(|(_, method, count, kind, output)| {
                let is_unit = |ty: &Ty| matches!(&ty.kind, TyKind::Tup(types) if types.is_empty());
                *method == name
                    && sig.inputs.len() == *count
                    && first.is_none_or(|first| kind.matches(cx, of, first))
                    && match (output, &sig.output) {
                        (Output::Unit, None) => true,
                        (Output::Unit, Some(ty)) => is_unit(ty),
                        (Output::Any, Some(ty)) => !is_unit(ty),
                        (Output::Ref, Some(ty)) => matches!(ty.kind, TyKind::Ref(..)),
                        (Output::Bool, Some(ty)) => cx.snippet(ty.span) == "bool",
                        _ => false,
                    }
            })
    else {
        return;
    };
    let is_plain = !sig.safety_unsafe && !sig.is_const && !sig.is_async && sig.abi == Abi::Rust;
    let is_known = name != "from_iter" || cx.hir.edition_of(decl.item.def) >= Edition::E2021;
    let has_lifetime = name == "next" && !decl.f.generics.lifetimes.is_empty();
    if !is_plain || !is_known || has_lifetime {
        return;
    }
    let message =
        format!("method `{name}` can be confused for the standard trait method `{trait_}::{name}`");
    cx.emit(
        Finding::new(SHOULD_IMPLEMENT_TRAIT, span, message).help(format!(
            "consider implementing the trait `{trait_}` or choosing a less ambiguous method name"
        )),
    );
}

fn without_default(
    cx: &Cx<'_>,
    decl: &Decl<'_>,
    container: &Item,
    of: Type,
    output: Type,
    span: Span,
) {
    let (sig, generics) = (&decl.f.sig, &decl.f.generics);
    let Kind::Adt(adt, _) = *of.kind() else {
        return;
    };
    if decl.item.name.as_str() != "new"
        || !sig.inputs.is_empty()
        || sig.safety_unsafe
        || !generics.params.is_empty()
        || !generics.lifetimes.is_empty()
        || output != of
        || decl.item.attrs.doc_hidden
        || container.attrs.doc_hidden
        || !cx.is_local(adt)
    {
        return;
    }
    let Some(default) = cx.std_trait("Default") else {
        return;
    };
    let is_for_it = |&imp: &DefId| {
        cx.tcx
            .impl_trait_ref(imp)
            .is_some_and(|of| matches!(*of.self_ty().kind(), Kind::Adt(def, _) if def == adt))
    };
    if cx.tcx.trait_impls(default).iter().any(is_for_it) {
        return;
    }
    let ItemKind::Impl(implementation) = &container.kind else {
        return;
    };
    let ty = cx.snippet(implementation.self_ty.span);
    let message = format!("you should consider adding a `Default` implementation for `{ty}`");
    let end = container.span.with_lo(container.span.hi);
    let head = cx.snippet(container.span);
    let written = head.split_once("impl").map_or("", |(_, rest)| rest);
    let params = match written.starts_with('<') {
        true => written
            .split_once(ty)
            .map_or("", |(params, _)| params.trim_end()),
        false => "",
    };
    let has_where = head
        .split('{')
        .next()
        .is_some_and(|head| head.contains("where"));
    let text = format!(
        "\n\nimpl{params} Default for {ty} {{\n    fn default() -> Self {{\n        Self::new()\n    }}\n}}"
    );
    let is_sure = decl.attributes.is_empty() && !has_where;
    let applicability = if is_sure {
        Applicability::Exact
    } else {
        Applicability::Maybe
    };
    cx.emit(Finding::new(NEW_WITHOUT_DEFAULT, span, message).suggest(
        "try adding this",
        end,
        text,
        applicability,
    ));
}

/// `impl Into<T> for S`
pub fn implementation(cx: &Cx<'_>, item: &Item, i: &ImplItem) {
    let Some(of_trait) = cx.tcx.impl_trait_ref(item.def) else {
        return;
    };
    if cx.std_trait("Into") != Some(of_trait.def)
        || item.span.from_expansion()
        || i.items.len() != 1
        || !cx.msrv(1, 41)
    {
        return;
    }
    let target = of_trait.args.ty(1);
    if matches!(target.kind(), Kind::Alias(urc_ty::AliasKind::Opaque, _)) {
        return;
    }
    let has_blanket = cx.std_trait("From").is_some_and(|from| {
        cx.tcx.trait_impls(from).iter().any(|&imp| {
            cx.tcx.impl_trait_ref(imp).is_some_and(|from| {
                from.self_ty() == of_trait.self_ty()
                    && matches!(from.args.ty(1).kind(), Kind::Param(..))
            })
        })
    });
    if has_blanket {
        return;
    }
    let text = cx.snippet(item.span);
    let head = item
        .span
        .with_hi(item.span.lo + text.find('{').unwrap_or(text.len()) as u32);
    let message = "an implementation of `From` is preferred since it gives you `Into<_>` for free where the reverse isn't true";
    let ty = urc_ty::print::ty_to_string(of_trait.self_ty());
    cx.emit(
        Finding::new(FROM_OVER_INTO, cx.trimmed(head), message).help(format!(
            "replace the `Into` implementation with `From<{ty}>`"
        )),
    );
}

// ---------------------------------------------------------------------------------------------
// With their bodies

pub fn body(cx: &BodyCx<'_>) {
    let Some(ItemKind::Fn(f)) = cx.hir.get_item(cx.body.owner).map(|item| &item.kind) else {
        return;
    };
    if f.body != Some(cx.id) {
        return;
    }
    raw_pointers(cx, f);
    misnamed_getter(cx, f);
    owned_arguments(cx, f);
}

fn raw_pointers(cx: &BodyCx<'_>, f: &FnItem) {
    if f.sig.safety_unsafe || !cx.wants(NOT_UNSAFE_PTR_ARG_DEREF) || !cx.is_exported(cx.def) {
        return;
    }
    let pointers: Vec<LocalId> = (cx.body.params.iter())
        .filter(|&&param| matches!(cx.types.pat_ty(param).kind(), Kind::RawPtr(..)))
        .filter_map(|&param| cx.binding(param).map(|(local, _)| local))
        .collect();
    if pointers.is_empty() {
        return;
    }
    let report = |e: ExprId| {
        if cx.local(e).is_some_and(|local| pointers.contains(&local)) {
            let message =
                "this public function might dereference a raw pointer but is not marked `unsafe`";
            cx.lint(
                e,
                Finding::new(NOT_UNSAFE_PTR_ARG_DEREF, cx.span(e), message),
            );
        }
    };
    crate::tree::any(cx.body, cx.body.value, &mut |e| {
        match cx.kind(e) {
            ExprKind::Call(callee, args) if cx.is_unsafe_fn(*callee) => {
                args.iter().for_each(|&arg| report(arg))
            }
            ExprKind::MethodCall { receiver, args, .. }
                if cx.callee(e).is_some_and(|def| cx.tcx.fn_sig(def).unsafe_) =>
            {
                report(*receiver);
                args.iter().for_each(|&arg| report(arg));
            }
            ExprKind::Unary(UnOp::Deref, pointer) => report(*pointer),
            _ => {}
        }
        false
    });
}

/// `fn a(&self) -> &T { &self.b }`, when there's an `a`.
fn misnamed_getter(cx: &BodyCx<'_>, f: &FnItem) {
    let sig = &f.sig;
    if !sig.has_self || sig.inputs.len() != 1 || !cx.wants(MISNAMED_GETTERS) {
        return;
    }
    let mut name = cx.hir.name(cx.def).as_str();
    if matches!(sig.inputs[0].kind, TyKind::Ref(_, Mutability::Mut, _)) {
        match name.strip_suffix("_mut") {
            Some(rest) => name = rest,
            None => return,
        }
    }
    if sig.safety_unsafe {
        name = name.strip_suffix("_unchecked").unwrap_or(name);
    }
    let mut value = cx.peel_blocks(cx.body.value);
    if let ExprKind::Block(block, _) = cx.kind(value)
        && let ([], Some(tail), true) = (&block.stmts[..], block.tail, block.unsafe_)
    {
        value = tail;
    }
    let field = match cx.kind(value) {
        ExprKind::AddrOf(_, _, inner) => *inner,
        _ => value,
    };
    let ExprKind::Field(of, used) = cx.kind(field) else {
        return;
    };
    if used.as_str() == name {
        return;
    }
    let ty = cx.peel_refs(cx.ty_adjusted(*of));
    let Kind::Adt(def, _) = *ty.kind() else {
        return;
    };
    let adt = cx.tcx.adt_def(def);
    let find = |name: &str| {
        adt.variants
            .iter()
            .flat_map(|v| &v.fields)
            .find(|field| field.name.as_str() == name)
    };
    let (Some(wrong), Some(right)) = (find(used.as_str()), find(name)) else {
        return;
    };
    if wrong.ty != right.ty || value == cx.body.value {
        return;
    }
    let span = cx.span(value);
    let text = cx.snippet(span.with_hi(used.span.lo.max(span.lo)));
    let message = "getter function appears to return the wrong field";
    cx.emit(Finding::new(MISNAMED_GETTERS, f.sig_span, message).suggest(
        "consider using",
        span,
        format!("{text}{name}"),
        Applicability::Maybe,
    ));
}

/// A parameter like `&Vec<T>` or `&String`.
struct Owned {
    span: Span,
    name: &'static str,
    mutable: bool,
    /// As what it borrows is written, and without arguments.
    better: String,
    brief: &'static str,
    deref: Option<Type>,
}

impl Owned {
    fn new(cx: &Cx<'_>, ty: Type, written: &Ty) -> Option<Owned> {
        let Kind::Ref(inner, mutability) = *ty.kind() else {
            return None;
        };
        let (TyKind::Ref(_, _, path), Kind::Adt(_, args)) = (&written.kind, inner.kind()) else {
            return None;
        };
        let TyKind::Path(QPath::Resolved(None, path)) = &path.kind else {
            return None;
        };
        let segment = path.segments.last()?;
        let name = cx.std_ty(inner)?;
        if segment.ident.as_str() != name {
            return None;
        }
        let (better, brief, deref) = match name {
            "Vec" => {
                let element = args.as_slice().first()?.as_ty()?;
                let text = match segment.args.as_ref().and_then(|args| args.args.first()) {
                    Some(GenericArg::Type(ty)) => cx.snippet(ty.span).to_owned(),
                    _ => urc_ty::print::ty_to_string(element),
                };
                (format!("[{text}]"), "[_]", Some(Type::slice(element)))
            }
            "String" => ("str".to_owned(), "str", Some(Type::STR)),
            "PathBuf" => ("Path".to_owned(), "Path", None),
            _ => return None,
        };
        let text = cx.snippet(written.span);
        let before = text
            .split_once(cx.snippet(path.span))
            .map_or("&", |(before, _)| before);
        Some(Owned {
            span: written.span,
            name,
            mutable: mutability == Mutability::Mut,
            better: format!("{before}{better}"),
            brief,
            deref,
        })
    }

    fn finding(&self, _cx: &Cx<'_>, mut edits: Vec<(Span, String)>) -> Finding {
        let mutable = if self.mutable { "mut " } else { "" };
        let message = format!(
            "writing `&{mutable}{}` instead of `&{mutable}{}` involves a new object where a slice will do",
            self.name, self.brief
        );
        edits.insert(0, (self.span, self.better.clone()));
        Finding::new(PTR_ARG, self.span, message).suggest_all(
            "change this to",
            edits,
            Applicability::Maybe,
        )
    }
}

fn owned_arguments(cx: &BodyCx<'_>, f: &FnItem) {
    let container = f
        .container
        .and_then(|def| cx.hir.get_item(def))
        .map(|item| &item.kind);
    let of_trait = matches!(container, Some(ItemKind::Impl(i)) if i.of_trait.is_some());
    if f.sig.abi != Abi::Rust || of_trait || !cx.wants(PTR_ARG) {
        return;
    }
    let sig = cx.tcx.fn_sig(cx.def);
    for ((ty, written), &param) in sig.inputs().iter().zip(&f.sig.inputs).zip(&cx.body.params) {
        ref_to_cow(cx, f, *ty, written, param);
        let Some(arg) = Owned::new(cx, *ty, written) else {
            continue;
        };
        if arg.mutable && matches!(container, Some(ItemKind::Trait(_))) {
            continue;
        }
        let Some((local, BindingMode::Value { mutable: false })) = cx.binding(param) else {
            continue;
        };
        if cx.body.local(local).name.as_str().starts_with('_') {
            continue;
        }
        if let Some(edits) = fits_slice(cx, &arg, local) {
            cx.lint_pat(param, arg.finding(cx, edits));
        }
    }
}

/// Whether everything done with the local could be done with a slice, and what to change.
fn fits_slice(cx: &BodyCx<'_>, arg: &Owned, local: LocalId) -> Option<Vec<(Span, String)>> {
    let mut edits = Vec::new();
    let mut locals = vec![local];
    let mut at = 0;
    while at < locals.len() {
        let mut fits = true;
        for index in 0..cx.body.exprs.len() {
            let e = ExprId(index as u32);
            if cx.local(e) == Some(locals[at]) {
                fits &= use_fits(cx, arg, e, &mut edits, &mut locals);
            }
        }
        if !fits {
            return None;
        }
        at += 1;
    }
    Some(edits)
}

fn use_fits(
    cx: &BodyCx<'_>,
    arg: &Owned,
    e: ExprId,
    edits: &mut Vec<(Span, String)>,
    locals: &mut Vec<LocalId>,
) -> bool {
    match cx.role(e) {
        Role::Stmt { .. } => return true,
        Role::Init => {
            let Some((pat, None)) = cx.let_of(e) else {
                return false;
            };
            return match cx.binding(pat) {
                Some((local, BindingMode::Value { mutable: false }))
                    if !cx.body.local(local).name.as_str().starts_with('_') =>
                {
                    locals.push(local);
                    true
                }
                _ => false,
            };
        }
        _ => {}
    }
    if let Some(parent) = cx.parent(e) {
        match cx.kind(parent) {
            ExprKind::Index(value, ..) if *value == e => return true,
            ExprKind::MethodCall { .. } if cx.role(e) == Role::Receiver => {
                let name = cx.method(parent).map_or("", |m| m.name);
                let better = match (arg.name, name) {
                    (_, "is_empty" | "len" | "as_ptr") if arg.name != "PathBuf" => return true,
                    ("PathBuf", "clone") => ".to_path_buf()",
                    (_, "clone") => ".to_owned()",
                    ("String", "as_str") | ("PathBuf", "as_path") => "",
                    _ => "-",
                };
                if better != "-" {
                    let span = cx.span(parent).with_lo(cx.span(e).hi);
                    edits.push((span, better.to_owned()));
                    return true;
                }
            }
            _ => {}
        }
    }
    let adjusted = cx.peel_refs(cx.ty_adjusted(e));
    match arg.deref {
        Some(deref) => adjusted == deref,
        None => cx.is(adjusted, "Path"),
    }
}

fn ref_to_cow(cx: &BodyCx<'_>, f: &FnItem, ty: Type, written: &Ty, param: PatId) {
    let Kind::Ref(inner, Mutability::Not) = *ty.kind() else {
        return;
    };
    let (true, TyKind::Ref(_, _, path)) = (cx.is(inner, "Cow"), &written.kind) else {
        return;
    };
    let TyKind::Path(QPath::Resolved(None, path)) = &path.kind else {
        return;
    };
    let Some(segment) = path.segments.last().filter(|s| s.ident.as_str() == "Cow") else {
        return;
    };
    let Some(args) = &segment.args else { return };
    let left_out = path.left_out.as_deref().unwrap_or_default();
    let lifetime = args.lifetimes.first().or(left_out.first());
    let (Some(lifetime), [GenericArg::Type(borrowed)]) = (lifetime, &args.args[..]) else {
        return;
    };
    let mut outputs = Vec::new();
    if let Some(output) = &f.sig.output {
        lifetimes(output, &mut outputs);
    }
    if outputs.iter().any(|(output, ..)| output == lifetime) {
        return;
    }
    let message = "using a reference to `Cow` is not recommended";
    cx.lint_pat(
        param,
        Finding::new(PTR_ARG, written.span, message).suggest(
            "change this to",
            written.span,
            format!("&{}", cx.snippet(borrowed.span)),
            Applicability::Maybe,
        ),
    );
}
