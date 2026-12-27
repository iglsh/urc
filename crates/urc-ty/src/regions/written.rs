//! The lifetimes that a body writes in its types and in the paths of what it calls.

use super::*;

/// How a body writes a type.
#[derive(Clone, Copy)]
pub enum Written<'h> {
    Ty(&'h hir::Ty),
    /// In the path of a struct or variant that a value is made of.
    Path(&'h hir::QPath),
}

/// How a body writes what it calls.
#[derive(Clone, Copy)]
pub enum Callee<'h> {
    Path(&'h hir::QPath),
    Method(&'h hir::PathSegment),
}

/// What a region is, by the numbers of a body or of a call in it.
pub type Given<'a> = dyn FnMut(Region, &mut dyn Sink) -> u32 + 'a;

impl Regions<'_, '_> {
    /// What a body in `owner` says of the regions in `ty`, or `None` if that's nothing.
    pub fn written(&self, owner: DefId, written: Written<'_>, ty: Ty) -> Option<Template> {
        if self.count(ty) == 0 {
            return None;
        }
        let mut regions = Vec::new();
        let outside = self.in_body.replace(true);
        match written {
            Written::Ty(written) => self.read(owner, written, ty, Region::Unknown, &mut regions),
            Written::Path(path) => self.read_constructor(owner, path, ty, &mut regions),
        }
        self.in_body.set(outside);
        let says = regions.iter().any(|&region| region != Region::Unknown);
        (says && regions.len() == self.count(ty)).then_some(Template { ty, regions })
    }

    /// The type of a static, or of a constant that isn't in an impl or trait.
    pub fn of_value(&self, def: DefId) -> Option<Template> {
        let written = match &self.tcx.hir.get_item(def)?.kind {
            ItemKind::Static { ty, .. } => ty,
            ItemKind::Const { ty, .. } if self.tcx.assoc_container(def).is_none() => ty,
            _ => return None,
        };
        let ty = self.tcx.type_of(def);
        let mut regions = Vec::new();
        self.read(def, written, ty, Region::Static, &mut regions);
        Some(Template { ty, regions })
    }

    /// The path of a variant can have the arguments at the enum or at the variant.
    fn read_constructor(&self, owner: DefId, path: &hir::QPath, ty: Ty, out: &mut Vec<Region>) {
        let hir::QPath::Resolved(None, path) = path else {
            return;
        };
        let TyKind::Adt(def, args) = *ty.kind() else {
            return;
        };
        if let Res::SelfTyAlias { alias_to } | Res::SelfCtor(alias_to) = path.res {
            out.extend(self.self_type(alias_to).regions);
            return;
        }
        let Some(named) = path.res.def_id() else {
            return;
        };
        if self.tcx.hir.def_kind(named) == DefKind::TyAlias {
            return;
        }
        let mut last = path.segments.iter().rev().take(2);
        let Some(written) = last.find_map(|segment| segment.args.as_deref()) else {
            return;
        };
        self.given(
            owner,
            self.lifetimes_of(def).len(),
            Some(written),
            None,
            out,
        );
        for (index, arg) in args.as_slice().iter().enumerate() {
            let GenericArg::Ty(ty) = *arg else { continue };
            match written.args.get(index) {
                Some(hir::GenericArg::Type(written)) => {
                    self.read(owner, written, ty, Region::Unknown, out);
                }
                _ => self.unknown(ty, out),
            }
        }
    }

    /// Has the regions of what's called, `def` with the arguments `types`, be what the path to
    /// it says. `called` are the regions of the call, `own` those of the body in `owner`.
    pub fn relate_written(
        &self,
        owner: DefId,
        callee: Callee<'_>,
        (def, args, types): (DefId, Args, &[Option<Typed>]),
        called: &mut Given<'_>,
        own: &mut Given<'_>,
        sink: &mut dyn Sink,
    ) {
        let mut is = |written: Written<'_>, typed: &Typed, sink: &mut dyn Sink| {
            if let Some(template) = self.written(owner, written, typed.ty) {
                let regions = template.regions.into_iter().zip(&typed.regions);
                for (region, &of) in regions.filter(|(region, _)| *region != Region::Unknown) {
                    let region = own(region, sink);
                    sink.outlives(region, of);
                    sink.outlives(of, region);
                }
            }
        };
        let mut arguments = |of: DefId, first: usize, written: &hir::GenericArgs| {
            for (index, arg) in written.args.iter().enumerate() {
                if let hir::GenericArg::Type(written) = arg
                    && let Some(Some(typed)) = types.get(first + index)
                {
                    is(Written::Ty(written), typed, sink);
                }
            }
            let names = self.lifetimes_of(of);
            if names.len() != written.lifetimes.len() {
                return Vec::new();
            }
            let lifetimes = names.iter().zip(&written.lifetimes);
            let lifetimes = lifetimes
                .map(|(&name, &is)| (Region::Param(of, name), Region::of(owner, is)))
                .filter(|(_, is)| *is != Region::Unknown);
            lifetimes.collect::<Vec<_>>()
        };
        let parent = self.tcx.generics_of(def).parent;
        let first = parent.map_or(0, |parent| self.tcx.generics_of(parent).count() as usize);
        let mut lifetimes = Vec::new();
        let last = match callee {
            Callee::Method(segment) | Callee::Path(hir::QPath::TypeRelative(_, segment)) => {
                Some(segment)
            }
            Callee::Path(hir::QPath::Resolved(_, path)) => path.segments.last(),
            Callee::Path(hir::QPath::LangItem(..)) => None,
        };
        if let Some(written) = last.and_then(|last| last.args.as_deref()) {
            lifetimes.extend(arguments(def, first, written));
        }
        let of_trait = parent.filter(|&parent| self.tcx.is_trait(parent));
        if let (Callee::Path(hir::QPath::Resolved(_, path)), Some(of_trait)) = (callee, of_trait)
            && let Some(index) = path.segments.len().checked_sub(2)
            && let Some(written) = path.segments[index].args.as_deref()
        {
            lifetimes.extend(arguments(of_trait, 1, written));
        }
        let base = match callee {
            Callee::Path(hir::QPath::TypeRelative(base, _)) => Some(&**base),
            Callee::Path(hir::QPath::Resolved(base, _)) => base.as_deref(),
            _ => None,
        };
        if let Some(base) = base {
            let typed = match self.tcx.assoc_container(def) {
                Some(imp) if of_trait.is_none() => {
                    let template = self.self_type(imp);
                    Some(self.instantiate(&template, args, types, called, sink))
                }
                _ if of_trait.is_some() => types.first().cloned().flatten(),
                _ => None,
            };
            if let Some(typed) = typed {
                is(Written::Ty(base), &typed, sink);
            }
        }
        for (name, region) in lifetimes {
            let (of, region) = (called(name, sink), own(region, sink));
            sink.outlives(region, of);
            sink.outlives(of, region);
        }
    }
}
