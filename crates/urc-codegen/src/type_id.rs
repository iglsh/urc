//! Runtime type identities hash structural types and definition paths. Interner
//! indices and global DefIds depend on the order in which crates were loaded;
//! they must not become part of a TypeId.
use crate::CodegenCx;
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};
use std::sync::OnceLock;
use urc_hir::DefId;
use urc_span::FxHashMap;
use urc_span::sync::Mutex;
use urc_ty::{Args, GenericArg, Ty, TyKind};

struct Hash128(DefaultHasher, DefaultHasher);
impl Hash128 {
    fn new() -> Self {
        let mut h = Self(DefaultHasher::new(), DefaultHasher::new());
        h.0.write_u8(0);
        h.1.write_u8(1);
        h
    }
    fn value(&self) -> u128 {
        self.0.finish() as u128 | ((self.1.finish() as u128) << 64)
    }
}
impl Hasher for Hash128 {
    fn write(&mut self, bytes: &[u8]) {
        self.0.write(bytes);
        self.1.write(bytes);
    }
    fn finish(&self) -> u64 {
        self.0.finish()
    }
}

#[derive(Default)]
pub struct TypeIds {
    keys: Keys,
    values: Mutex<FxHashMap<Ty, u128>>,
}

/// What stands for each definition in a hash.
#[derive(Default)]
struct Keys {
    /// Those of the crate this one goes on from. Only the root is different in this crate.
    known: Vec<u128>,
    root: OnceLock<u128>,
    /// The others.
    new: OnceLock<Vec<u128>>,
}

impl TypeIds {
    /// For a crate that extends the one these were for.
    pub fn resume(mut self) -> TypeIds {
        self.keys.root = OnceLock::new();
        self.keys
            .known
            .extend(self.keys.new.take().into_iter().flatten());
        self
    }

    pub fn get(&self, cx: &CodegenCx<'_, '_>, ty: Ty) -> Result<u128, String> {
        if let Some(&value) = self.values.lock().unwrap().get(&ty) {
            return Ok(value);
        }
        let mut hash = Hash128::new();
        hash_ty(cx, &self.keys, ty, &mut hash)?;
        let value = hash.value();
        self.values.lock().unwrap().insert(ty, value);
        Ok(value)
    }
}

impl Keys {
    fn get(&self, cx: &CodegenCx<'_, '_>, def: DefId) -> u128 {
        let index = def.0 as usize;
        if def == cx.tcx.hir.root {
            return *self.root.get_or_init(|| {
                let mut hash = Hash128::new();
                cx.tcx.def_path(def).hash(&mut hash);
                hash.value()
            });
        }
        match index.checked_sub(self.known.len()) {
            None => self.known[index],
            Some(new) => self.new.get_or_init(|| self.make(cx))[new],
        }
    }

    /// The keys of all definitions beyond the known ones.
    fn make(&self, cx: &CodegenCx<'_, '_>) -> Vec<u128> {
        let hir = cx.tcx.hir;
        let from = self.known.len();
        let count = hir.def_names.len() - from;
        // The bundled std map scans its entries. Keep this pass over every
        // definition on the same hash table as the compiler's other interners.
        let mut siblings = FxHashMap::with_capacity_and_hasher(count, urc_span::FxBuildHasher);
        let mut ordinals = Vec::with_capacity(count);
        for index in from..from + count {
            let def = DefId(index as u32);
            let ordinal = siblings
                .entry((
                    hir.parent(def),
                    hir.name(def),
                    std::mem::discriminant(&hir.def_kind(def)),
                ))
                .or_insert(0u32);
            ordinals.push(*ordinal);
            *ordinal += 1;
        }
        let mut new = vec![None; count];
        (0..count)
            .map(|index| self.key(cx, index, &ordinals, &mut new))
            .collect()
    }

    fn key(
        &self,
        cx: &CodegenCx<'_, '_>,
        index: usize,
        ordinals: &[u32],
        new: &mut [Option<u128>],
    ) -> u128 {
        if let Some(value) = new[index] {
            return value;
        }
        let from = self.known.len();
        let def = DefId((from + index) as u32);
        let mut hash = Hash128::new();
        if let Some(parent) = cx.tcx.hir.parent(def) {
            let key = match (parent.0 as usize).checked_sub(from) {
                Some(parent_index) if parent != cx.tcx.hir.root => {
                    self.key(cx, parent_index, ordinals, new)
                }
                _ => self.get(cx, parent),
            };
            key.hash(&mut hash);
            cx.tcx.hir.name(def).as_str().hash(&mut hash);
            std::mem::discriminant(&cx.tcx.hir.def_kind(def)).hash(&mut hash);
            ordinals[index].hash(&mut hash);
        } else {
            cx.tcx.def_path(def).hash(&mut hash);
        }
        let value = hash.value();
        new[index] = Some(value);
        value
    }
}

fn hash_args(
    cx: &CodegenCx<'_, '_>,
    defs: &Keys,
    args: Args,
    hash: &mut Hash128,
) -> Result<(), String> {
    args.len().hash(hash);
    for arg in args.as_slice() {
        std::mem::discriminant(arg).hash(hash);
        match *arg {
            GenericArg::Ty(ty) => hash_ty(cx, defs, ty, hash)?,
            GenericArg::Const(value) => {
                hash_ty(cx, defs, value.ty(), hash)?;
                cx.eval_const(value)?.hash(hash);
            }
        }
    }
    Ok(())
}

fn hash_def(cx: &CodegenCx<'_, '_>, defs: &Keys, def: DefId, hash: &mut Hash128) {
    defs.get(cx, def).hash(hash);
    // Different source versions of a crate may have the same module/type names.
    // Source-backed dependencies retain their origins, even when DefIds change.
    let span = cx.tcx.hir.span(def);
    if !span.is_dummy()
        && let Some(file) = urc_span::source_map().file_of(span.lo)
        && let Some(path) = &file.path
    {
        path.canonicalize()
            .unwrap_or_else(|_| path.clone())
            .hash(hash);
    }
}

fn hash_ty(cx: &CodegenCx<'_, '_>, defs: &Keys, ty: Ty, hash: &mut Hash128) -> Result<(), String> {
    let ty = urc_mir::normalize_erasing(cx.tcx, ty);
    std::mem::discriminant(ty.kind()).hash(hash);
    match *ty.kind() {
        TyKind::Bool | TyKind::Char | TyKind::Str | TyKind::Never => {}
        TyKind::Int(kind) => kind.hash(hash),
        TyKind::Uint(kind) => kind.hash(hash),
        TyKind::Float(kind) => kind.hash(hash),
        TyKind::Adt(def, args) | TyKind::FnDef(def, args) => {
            hash_def(cx, defs, def, hash);
            hash_args(cx, defs, args, hash)?;
        }
        TyKind::Foreign(def) => hash_def(cx, defs, def, hash),
        TyKind::Array(element, count) => {
            hash_ty(cx, defs, element, hash)?;
            cx.eval_const(count)?.hash(hash);
        }
        TyKind::Slice(element) => hash_ty(cx, defs, element, hash)?,
        TyKind::RawPtr(element, mutability) | TyKind::Ref(element, mutability) => {
            mutability.hash(hash);
            hash_ty(cx, defs, element, hash)?;
        }
        TyKind::FnPtr(sig) => {
            sig.unsafe_.hash(hash);
            sig.c_variadic.hash(hash);
            std::mem::discriminant(&sig.abi).hash(hash);
            if let urc_ty::Abi::Other(name) = sig.abi {
                name.as_str().hash(hash);
            }
            sig.inputs_and_output.as_slice().len().hash(hash);
            for &ty in sig.inputs_and_output.as_slice() {
                hash_ty(cx, defs, ty, hash)?;
            }
        }
        TyKind::Tuple(fields) => {
            fields.as_slice().len().hash(hash);
            for &ty in fields.as_slice() {
                hash_ty(cx, defs, ty, hash)?;
            }
        }
        TyKind::Dynamic(predicates) => {
            let mut keys = Vec::new();
            for predicate in predicates.as_slice() {
                use urc_ty::ExistentialPredicate::*;
                let mut p = Hash128::new();
                std::mem::discriminant(predicate).hash(&mut p);
                match *predicate {
                    Trait { def, args } => {
                        hash_def(cx, defs, def, &mut p);
                        hash_args(cx, defs, args, &mut p)?;
                    }
                    Projection { def, args, term } => {
                        hash_def(cx, defs, def, &mut p);
                        hash_args(cx, defs, args, &mut p)?;
                        hash_ty(cx, defs, term, &mut p)?;
                    }
                    AutoTrait(def) => hash_def(cx, defs, def, &mut p),
                }
                keys.push(p.value());
            }
            keys.sort_unstable();
            keys.hash(hash);
        }
        TyKind::Closure(closure, args) | TyKind::Coroutine(closure, args) => {
            hash_def(cx, defs, closure.owner, hash);
            closure.index.hash(hash);
            closure.by_move.hash(hash);
            hash_args(cx, defs, args, hash)?;
        }
        TyKind::Pat(base, range) => {
            hash_ty(cx, defs, base, hash)?;
            range.hash(hash);
        }
        _ => return Err(format!("can't form TypeId for unresolved type `{ty}`")),
    }
    Ok(())
}
