//! Whether the lifetimes a program names are declared, and those it leaves out are clear.
//!
//! This follows them by what is around a type, in ribs like those of names. The type checker
//! does without them; what's found here is for the borrow checker.

use super::LowerCtx;
use crate::hir::{Item, ItemKind, Lifetime};
use urc_resolve::{DefId, DefKind, ItemNode, Ns, PathResult, Res};
use urc_span::{Diag, Ident, Span, Symbol, kw};
use urc_syntax::ast;

/// What a lifetime is found to be.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Found {
    Static,
    /// Left for the type checker.
    Inferred,
    /// A parameter of its own, for one that was left out.
    Fresh(u32),
    /// The same in the type of a function, whose parameter it is.
    Bound(u32),
    /// Declared by the rib with this number, and the item it's a parameter of.
    Named(usize, Symbol, Option<DefId>),
    Wrong,
}

impl Found {
    fn lower(self) -> Lifetime {
        match self {
            Found::Static => Lifetime::Static,
            Found::Inferred | Found::Wrong => Lifetime::Inferred,
            Found::Fresh(number) => Lifetime::Fresh(number),
            Found::Named(_, name, Some(owner)) => Lifetime::Param(owner, name),
            Found::Named(_, _, None) | Found::Bound(_) => Lifetime::Bound,
        }
    }
}

pub(crate) enum Rib {
    /// And the item they are parameters of, unless it's a `for<…>`.
    Names(Vec<Ident>, Option<DefId>),
    /// One that's left out is a new parameter. `strict`: not in a path that doesn't show it.
    /// `bound`: of the type of a function.
    Fresh { strict: bool, bound: bool },
    /// One that's left out is this.
    Elided { lifetime: Found, strict: bool },
    /// None can be left out here.
    Refused,
    /// The output of a function whose inputs don't tell what one that's left out is.
    Unclear { reported: bool },
}

/// The types in a body: the type checker finds what is left out.
pub(super) const IN_BODY: Rib = Rib::Elided {
    lifetime: Found::Inferred,
    strict: false,
};

#[derive(Default)]
pub(crate) struct Lifetimes {
    ribs: Vec<Rib>,
    fresh: u32,
    /// The lifetimes seen in an input of a function.
    seen: Option<Vec<Found>>,
    /// Those of references to `Self`, in the type of `self`.
    of_self: Option<Vec<Found>>,
    /// Whether it's an associated type of an impl, without parameters.
    plain_type: bool,
}

/// What a function's inputs say about the lifetimes its output leaves out.
enum Elision {
    None,
    Receiver(Found),
    Input(Found),
    Unclear,
}

pub(crate) struct Signature {
    ribs: usize,
    /// What was seen around it. Its own lifetimes don't count there.
    seen: Option<Vec<Found>>,
    elision: Elision,
}

impl LowerCtx<'_, '_> {
    /// Lowers something with a rib around it.
    pub(super) fn in_rib<T>(&mut self, rib: Rib, f: impl FnOnce(&mut Self) -> T) -> T {
        self.lifetimes.ribs.push(rib);
        let result = f(self);
        self.pop_rib_of_lifetimes();
        result
    }

    /// Lowers something a `for<…>` is around.
    pub(super) fn in_binder<T>(
        &mut self,
        params: &[ast::GenericParam],
        f: impl FnOnce(&mut Self) -> T,
    ) -> T {
        self.declare(params, None);
        self.check_param_bounds(params);
        let result = f(self);
        self.pop_rib_of_lifetimes();
        result
    }

    /// The bounds of a binder's lifetimes: `for<'a: 'b>`.
    fn check_param_bounds(&mut self, params: &[ast::GenericParam]) {
        if !self.validate {
            return;
        }
        self.lifetimes.ribs.push(Rib::Refused);
        for bound in params.iter().flat_map(|param| &param.bounds) {
            if let ast::GenericBound::Outlives(lifetime) = bound {
                self.check_lifetime(lifetime);
            }
        }
        self.lifetimes.ribs.pop();
    }

    pub(super) fn pop_ribs_of_lifetimes(&mut self, count: usize) {
        (0..count).for_each(|_| self.pop_rib_of_lifetimes());
    }

    pub(super) fn pop_rib_of_lifetimes(&mut self) {
        let depth = self.lifetimes.ribs.len() - 1;
        self.lifetimes.ribs.pop();
        if let Some(seen) = &mut self.lifetimes.seen {
            seen.retain(|lifetime| !matches!(lifetime, Found::Named(at, ..) if *at == depth));
        }
    }

    pub(super) fn push_rib_of_lifetimes(&mut self, rib: Rib) {
        self.lifetimes.ribs.push(rib);
    }

    pub(super) fn enter_body(&mut self) {
        self.lifetimes.ribs.push(IN_BODY);
    }

    pub(super) fn leave_body(&mut self) {
        self.pop_rib_of_lifetimes();
    }

    /// The parameters of the item around this one: they were checked with it.
    pub(super) fn declare_around(&mut self, def: DefId, item: &ast::Item) {
        let (generics, is_impl) = match &item.kind {
            ast::ItemKind::Impl(imp) => (&imp.generics, true),
            ast::ItemKind::Trait(t) => (&t.generics, false),
            _ => return,
        };
        let names = generics.params.iter().filter(|param| is_lifetime(param));
        let names = names.map(|param| param.ident).collect();
        self.lifetimes.ribs.push(Rib::Names(names, Some(def)));
        if is_impl {
            self.lifetimes.ribs.push(Rib::Fresh {
                strict: true,
                bound: false,
            });
        }
    }

    /// Notes that the associated type about to be lowered has no parameters.
    pub(super) fn plain_associated_type(&mut self, plain: bool) {
        self.lifetimes.plain_type = plain;
    }

    /// The item whose generic parameters are being lowered.
    pub(super) fn owner_of_lifetimes(&self) -> DefId {
        self.generics.last().map_or(self.owner, |scope| scope.owner)
    }

    /// Declares the lifetimes among some parameters, of an item or a `for<…>`.
    pub(super) fn declare(&mut self, params: &[ast::GenericParam], owner: Option<DefId>) {
        let mut names: Vec<Ident> = Vec::new();
        if !self.validate {
            let lifetimes = params.iter().filter(|param| is_lifetime(param));
            names.extend(lifetimes.map(|param| param.ident));
        } else {
            let key = |ident: Ident| (ident.name, ident.span.ctxt.normalize_to_macros_2_0());
            for (i, param) in params.iter().enumerate() {
                let ident = param.ident;
                if !is_lifetime(param) {
                    continue;
                }
                let twice = params[..i]
                    .iter()
                    .any(|other| key(other.ident) == key(ident));
                let around = self.lifetimes.ribs.iter().any(|rib| {
                    matches!(rib, Rib::Names(names, _)
                        if names.iter().any(|&other| key(other) == key(ident)))
                });
                if around {
                    self.wrong(
                        "E0496",
                        ident.span,
                        format!(
                            "lifetime name `{ident}` shadows a lifetime name that is already \
                             in scope"
                        ),
                        format!("lifetime `{ident}` already in scope"),
                    );
                    continue;
                }
                if twice {
                    self.wrong(
                        "E0403",
                        ident.span,
                        format!(
                            "the name `{ident}` is already used for a generic parameter in \
                             this item's generic parameters"
                        ),
                        "already used",
                    );
                    continue;
                }
                if ident.name == kw::UnderscoreLifetime {
                    self.wrong(
                        "E0637",
                        ident.span,
                        "`'_` cannot be used here",
                        "`'_` is a reserved lifetime name",
                    );
                } else if ident.name == kw::StaticLifetime {
                    self.wrong(
                        "E0262",
                        ident.span,
                        format!("invalid lifetime parameter name: `{ident}`"),
                        format!("{ident} is a reserved lifetime name"),
                    );
                } else {
                    names.push(ident);
                }
            }
        }
        self.lifetimes.ribs.push(Rib::Names(names, owner));
    }

    fn wrong(
        &self,
        code: &'static str,
        span: Span,
        message: impl Into<String>,
        label: impl Into<String>,
    ) {
        if self.validate {
            self.emit(Diag::error(message).code(code).span(span, label));
        }
    }

    fn see(&mut self, lifetime: Found) -> Found {
        if !matches!(lifetime, Found::Inferred | Found::Wrong)
            && let Some(seen) = &mut self.lifetimes.seen
        {
            seen.push(lifetime);
        }
        lifetime
    }

    // ---------------------------------------------------------------------------------------
    // Uses

    /// Checks a lifetime the program names.
    pub(super) fn check_lifetime(&mut self, lifetime: &ast::Lifetime) -> Lifetime {
        self.find_lifetime(lifetime).lower()
    }

    fn find_lifetime(&mut self, lifetime: &ast::Lifetime) -> Found {
        let ident = lifetime.ident;
        if ident.name == kw::StaticLifetime {
            return self.see(Found::Static);
        }
        if ident.name == kw::UnderscoreLifetime {
            return self.left_out(ident.span, false);
        }
        for (depth, rib) in self.lifetimes.ribs.iter().enumerate().rev() {
            if let Rib::Names(names, owner) = rib
                && names.iter().any(|name| name.name == ident.name)
            {
                return self.see(Found::Named(depth, ident.name, *owner));
            }
        }
        self.wrong(
            "E0261",
            ident.span,
            format!("use of undeclared lifetime name `{ident}`"),
            "undeclared lifetime",
        );
        Found::Wrong
    }

    /// The lifetime of a reference, whose `&` is at the start of `span`.
    pub(super) fn check_reference(
        &mut self,
        lifetime: Option<&ast::Lifetime>,
        ty: &ast::Ty,
    ) -> Lifetime {
        let found = match lifetime {
            Some(lifetime) => self.find_lifetime(lifetime),
            None => self.left_out(first_byte(ty.span), true),
        };
        if self.lifetimes.of_self.is_some() && self.mentions_self(ty) {
            self.lifetimes.of_self.as_mut().unwrap().push(found);
        }
        found.lower()
    }

    /// Checks a `'_`, or an `&` without a lifetime.
    fn left_out(&mut self, span: Span, reference: bool) -> Found {
        for rib in self.lifetimes.ribs.iter_mut().rev() {
            match rib {
                Rib::Names(..) => {}
                Rib::Fresh { bound, .. } => {
                    let bound = *bound;
                    return self.see_fresh(bound);
                }
                Rib::Elided { lifetime, .. } => {
                    let lifetime = *lifetime;
                    return self.see(lifetime);
                }
                Rib::Unclear { reported } => {
                    if !std::mem::replace(reported, true) {
                        self.missing(span);
                    }
                    return Found::Wrong;
                }
                Rib::Refused => {
                    if reference && self.lifetimes.plain_type && self.validate {
                        let diag = Diag::error("missing lifetime in associated type");
                        self.emit(
                            diag.span(span, "this lifetime must come from the implemented type"),
                        );
                        return Found::Wrong;
                    }
                    let (message, label) = match reference {
                        true => (
                            "`&` without an explicit lifetime name cannot be used here",
                            "explicit lifetime name needed here",
                        ),
                        false => (
                            "`'_` cannot be used here",
                            "`'_` is a reserved lifetime name",
                        ),
                    };
                    self.wrong("E0637", span, message, label);
                    return Found::Wrong;
                }
            }
        }
        self.missing(span);
        Found::Wrong
    }

    fn missing(&self, span: Span) {
        self.wrong(
            "E0106",
            span,
            "missing lifetime specifier",
            "expected named lifetime parameter",
        );
    }

    fn see_fresh(&mut self, bound: bool) -> Found {
        self.lifetimes.fresh += 1;
        let number = self.lifetimes.fresh;
        self.see(match bound {
            true => Found::Bound(number),
            false => Found::Fresh(number),
        })
    }

    /// Checks the lifetimes given to a type or trait. Returns those that are left out.
    pub(super) fn check_lifetimes_of(
        &mut self,
        res: Res,
        path: &ast::Path,
        count: usize,
    ) -> Option<Box<[Lifetime]>> {
        let Res::Def(kind, def) = res else {
            return None;
        };
        // The segment that's a type or trait.
        let (def, index) = match kind {
            DefKind::Struct
            | DefKind::Union
            | DefKind::Enum
            | DefKind::TyAlias
            | DefKind::Trait => (def, count - 1),
            DefKind::AssocTy if count > 1 => match self.r.def(def).parent {
                Some(parent) => (parent, count - 2),
                None => return None,
            },
            _ => return None,
        };
        let expected = self.lifetimes_declared(def);
        let segment = &path.segments[index];
        let given = match segment.args.as_deref() {
            Some(ast::GenericArgs::AngleBracketed { args, .. }) => (args.iter())
                .filter(|arg| {
                    matches!(
                        arg,
                        ast::AngleBracketedArg::Arg(ast::GenericArg::Lifetime(_))
                    )
                })
                .count(),
            _ => 0,
        };
        if given == expected {
            return None;
        }
        if given > 0 {
            let what = match self.r.def_kind(def) {
                DefKind::Struct => "struct",
                DefKind::Union => "union",
                DefKind::Enum => "enum",
                DefKind::Trait => "trait",
                _ => "type alias",
            };
            let plural = |count: usize| if count == 1 { "" } else { "s" };
            self.wrong(
                "E0107",
                segment.ident.span,
                format!(
                    "{what} takes {expected} lifetime argument{} but {given} lifetime \
                     argument{} {} supplied",
                    plural(expected),
                    plural(given),
                    if given == 1 { "was" } else { "were" },
                ),
                format!("expected {expected} lifetime argument{}", plural(expected)),
            );
            return None;
        }
        let span = match segment.args.as_deref() {
            Some(ast::GenericArgs::AngleBracketed { span, .. }) => first_byte(*span),
            _ => segment.ident.span,
        };
        for rib in self.lifetimes.ribs.iter_mut().rev() {
            match rib {
                Rib::Names(..) => {}
                Rib::Fresh { strict: true, .. } | Rib::Elided { strict: true, .. } => {
                    self.wrong(
                        "E0726",
                        path.span,
                        "implicit elided lifetime not allowed here",
                        "expected lifetime parameter",
                    );
                    return None;
                }
                Rib::Fresh { bound, .. } => {
                    let bound = *bound;
                    let fresh = (0..expected).map(|_| self.see_fresh(bound).lower());
                    return Some(fresh.collect());
                }
                Rib::Elided { lifetime, .. } => {
                    let lifetime = *lifetime;
                    self.see(lifetime);
                    return Some(vec![lifetime.lower(); expected].into());
                }
                Rib::Unclear { reported } => {
                    if !std::mem::replace(reported, true) {
                        self.missing(span);
                    }
                    return None;
                }
                Rib::Refused => break,
            }
        }
        self.missing(span);
        None
    }

    /// How many lifetimes a type or trait has as parameters.
    fn lifetimes_declared(&self, def: DefId) -> usize {
        if let ItemNode::Item(item) = &self.r.nodes[def.0 as usize] {
            let generics = match &item.kind {
                ast::ItemKind::Struct(_, generics)
                | ast::ItemKind::Union(_, generics)
                | ast::ItemKind::Enum(_, generics) => generics,
                ast::ItemKind::TyAlias(alias) => &alias.generics,
                ast::ItemKind::Trait(t) => &t.generics,
                _ => return 0,
            };
            return generics.params.iter().filter(|p| is_lifetime(p)).count();
        }
        let generics = match self.known.get(def.0 as usize) {
            Some(Some(Item {
                kind:
                    ItemKind::Struct { generics, .. }
                    | ItemKind::Union { generics, .. }
                    | ItemKind::Enum { generics, .. }
                    | ItemKind::TyAlias { generics, .. },
                ..
            })) => generics,
            Some(Some(Item {
                kind: ItemKind::Trait(t),
                ..
            })) => &t.generics,
            _ => return 0,
        };
        generics.lifetimes.len()
    }

    // ---------------------------------------------------------------------------------------
    // Functions

    /// Starts on the types of a function. `strict`: a path has to show its lifetimes. `bound`:
    /// it's the type of a function, not one itself.
    pub(super) fn start_signature(&mut self, strict: bool, bound: bool) -> Signature {
        self.lifetimes.ribs.push(Rib::Fresh { strict, bound });
        Signature {
            ribs: self.lifetimes.ribs.len(),
            seen: self.lifetimes.seen.take(),
            elision: Elision::None,
        }
    }

    pub(super) fn start_input(&mut self, receiver: bool) {
        self.lifetimes.seen = Some(Vec::new());
        self.lifetimes.of_self = receiver.then(Vec::new);
    }

    pub(super) fn end_input(&mut self, signature: &mut Signature) {
        let single = |found: &[Found]| match found {
            [] => None,
            [first, rest @ ..] => Some(rest.iter().all(|l| l == first).then_some(*first)),
        };
        let seen = self.lifetimes.seen.take().unwrap_or_default();
        if let Some(of_self) = self.lifetimes.of_self.take() {
            signature.elision = match single(&of_self) {
                None => Elision::None,
                Some(None) => Elision::Unclear,
                Some(Some(lifetime)) => Elision::Receiver(lifetime),
            };
        } else if let Some(only) = single(&seen) {
            signature.elision = match (&signature.elision, only) {
                (Elision::None, Some(lifetime)) => Elision::Input(lifetime),
                (Elision::Receiver(lifetime), _) => Elision::Receiver(*lifetime),
                _ => Elision::Unclear,
            };
        }
    }

    pub(super) fn start_output(&mut self, signature: &Signature) {
        self.lifetimes.ribs.push(match signature.elision {
            Elision::Receiver(lifetime) | Elision::Input(lifetime) => Rib::Elided {
                lifetime,
                strict: false,
            },
            Elision::None | Elision::Unclear => Rib::Unclear { reported: false },
        });
    }

    pub(super) fn end_signature(&mut self, signature: Signature) {
        self.lifetimes.ribs.truncate(signature.ribs - 1);
        self.lifetimes.seen = signature.seen;
    }

    /// Lowers `impl Trait`, whose lifetimes don't count for what is left out elsewhere.
    pub(super) fn apart<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let seen = self.lifetimes.seen.take();
        let result = f(self);
        self.lifetimes.seen = seen;
        result
    }

    /// Whether a type has `Self`, or the type the impl is for, in it.
    fn mentions_self(&self, ty: &ast::Ty) -> bool {
        use ast::TyKind as K;
        match &ty.kind {
            K::ImplicitSelf => true,
            K::Slice(ty) | K::Array(ty, _) | K::Paren(ty) => self.mentions_self(ty),
            K::Ptr(to) | K::Ref(_, to) | K::PinnedRef(_, to) => self.mentions_self(&to.ty),
            K::Tup(types) => types.iter().any(|ty| self.mentions_self(ty)),
            K::Path(None, path) => {
                let last = path.segments.last().unwrap();
                let named = path.segments.len() == 1 && last.ident.name == kw::SelfUpper
                    || self.implementing() == Some(last.ident.name);
                named
                    || path.segments.iter().any(|segment| {
                        let Some(ast::GenericArgs::AngleBracketed { args, .. }) =
                            segment.args.as_deref()
                        else {
                            return false;
                        };
                        args.iter().any(|arg| {
                            matches!(arg, ast::AngleBracketedArg::Arg(ast::GenericArg::Type(ty))
                                if self.mentions_self(ty))
                        })
                    })
            }
            _ => false,
        }
    }

    /// The name of the type the impl around this item is for.
    fn implementing(&self) -> Option<Symbol> {
        let parent = self.r.def(self.owner).parent?;
        let ItemNode::Item(item) = &self.r.nodes[parent.0 as usize] else {
            return None;
        };
        let ast::ItemKind::Impl(imp) = &item.kind else {
            return None;
        };
        let ast::TyKind::Path(None, path) = &imp.self_ty.kind else {
            return None;
        };
        // An alias isn't looked through.
        let names: Vec<_> = path.segments.iter().map(|segment| segment.ident).collect();
        let found = self.r.resolve_path(&names, Ns::Type, self.scope(), false);
        let is_alias = matches!(
            found,
            PathResult::NonModule {
                res: Res::Def(DefKind::TyAlias, _),
                ..
            }
        );
        (!is_alias).then_some(path.segments.last()?.ident.name)
    }
}

fn is_lifetime(param: &ast::GenericParam) -> bool {
    matches!(param.kind, ast::GenericParamKind::Lifetime)
}

fn first_byte(span: Span) -> Span {
    Span {
        hi: span.lo + 1,
        ..span
    }
}
