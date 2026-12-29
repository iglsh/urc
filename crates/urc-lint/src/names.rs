//! What the definitions of the standard library are called in rules.

use std::sync::RwLock;
use urc_hir::{Crate, DefId, DefKind, ItemKind, QPath, Ty, TyKind};
use urc_span::{FxHashMap, FxHashSet, Symbol};
use urc_ty::TyCtxt;

pub struct StdNames {
    krates: FxHashSet<u32>,
    names: RwLock<FxHashMap<DefId, &'static str>>,
}

impl StdNames {
    pub fn new(hir: &Crate, krate: u32) -> StdNames {
        let mut krates = FxHashSet::default();
        for (index, parent) in hir.def_parents.iter().enumerate() {
            let is_std = parent.is_none()
                && hir.def_krates[index] != krate
                && matches!(hir.def_names[index].as_str(), "core" | "alloc" | "std");
            if is_std {
                krates.insert(hir.def_krates[index]);
            }
        }
        StdNames {
            krates,
            names: RwLock::default(),
        }
    }

    pub fn is_std(&self, tcx: &TyCtxt<'_>, def: DefId) -> bool {
        self.krates.contains(&tcx.hir.def_krates[def.0 as usize])
    }

    pub fn is_std_crate(&self, krate: u32) -> bool {
        self.krates.contains(&krate)
    }

    pub fn ty(&self, tcx: &TyCtxt<'_>, def: DefId) -> Option<&'static str> {
        self.is_std(tcx, def).then(|| tcx.hir.name(def).as_str())
    }

    pub fn get(&self, tcx: &TyCtxt<'_>, def: DefId) -> Option<&'static str> {
        if !self.is_std(tcx, def) {
            return None;
        }
        if let Some(&name) = self.names.read().unwrap().get(&def) {
            return Some(name);
        }
        let hir = tcx.hir;
        // A constructor goes by what it constructs.
        let mut at = def;
        while hir.name(at).as_str().is_empty() || matches!(hir.def_kind(at), DefKind::Ctor(..)) {
            at = hir.parent(at)?;
        }
        let container = match hir.parent(at) {
            Some(parent) => container(hir, parent),
            None => "",
        };
        let name = Symbol::intern(&format!("{container}::{}", hir.name(at).as_str())).as_str();
        self.names.write().unwrap().insert(def, name);
        Some(name)
    }

    /// The traits by name, and by the name of their module too: `Write`, `fmt::Write`.
    pub fn traits(&self, hir: &Crate) -> FxHashMap<Symbol, DefId> {
        let mut traits = FxHashMap::default();
        for (index, kind) in hir.def_kinds.iter().enumerate() {
            if *kind != DefKind::Trait || !self.krates.contains(&hir.def_krates[index]) {
                continue;
            }
            let (def, name) = (DefId(index as u32), hir.def_names[index]);
            traits.entry(name).or_insert(def);
            if let Some(parent) = hir.parent(def) {
                let path = format!("{}::{name}", hir.name(parent).as_str());
                traits.insert(Symbol::intern(&path), def);
            }
        }
        traits
    }
}

fn container(hir: &Crate, def: DefId) -> &'static str {
    let Some(ItemKind::Impl(implementation)) = hir.get_item(def).map(|item| &item.kind) else {
        return hir.name(def).as_str();
    };
    match &implementation.of_trait {
        Some(of_trait) => of_trait
            .path
            .segments
            .last()
            .map_or("", |s| s.ident.name.as_str()),
        None => self_name(&implementation.self_ty),
    }
}

fn self_name(ty: &Ty) -> &'static str {
    match &ty.kind {
        TyKind::Path(QPath::Resolved(_, path)) => {
            path.segments.last().map_or("", |s| s.ident.name.as_str())
        }
        TyKind::Slice(_) => "slice",
        TyKind::Array(..) => "array",
        TyKind::Ptr(..) => "raw",
        TyKind::Ref(_, _, ty) => self_name(ty),
        _ => "",
    }
}
