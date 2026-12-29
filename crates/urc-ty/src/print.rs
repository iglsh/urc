//! Printing types the way rustc's diagnostics do.

use crate::{TyCtxt, ty::*};
use std::sync::{Arc, RwLock};
use urc_hir::{DefId, DefKind, FloatTy, IntTy, ItemKind, Mutability, UintTy};

type Namer = Arc<dyn Fn(DefId) -> String + Send + Sync>;

static NAMER: RwLock<Option<Namer>> = RwLock::new(None);

/// Sets how definitions are named when types are printed (the current crate's paths).
pub fn set_namer(f: Namer) {
    *NAMER.write().unwrap() = Some(f);
}

pub fn clear_namer() {
    *NAMER.write().unwrap() = None;
}

pub fn def_name(def: DefId) -> String {
    match &*NAMER.read().unwrap() {
        Some(f) => f(def),
        None => format!("{def:?}"),
    }
}

/// How `type_name` prints: paths in full, and lifetimes as `'_`.
#[derive(Clone, Copy)]
struct Names<'a, 'h> {
    tcx: &'a TyCtxt<'h>,
    /// Inside `fn(…)` or `Fn(…)`, where a reference's lifetime is a bound one.
    in_signature: bool,
}

impl<'a, 'h> Names<'a, 'h> {
    fn new(tcx: &'a TyCtxt<'h>) -> Self {
        Names {
            tcx,
            in_signature: false,
        }
    }

    fn signature(self) -> Self {
        Names {
            in_signature: true,
            ..self
        }
    }

    /// `<'_, T, Assoc = U>` for a type or trait: parameters equal to their defaults are left
    /// out.
    fn generic_args(self, def: DefId, args: &[GenericArg], assoc: Vec<String>) -> String {
        let has_self = usize::from(self.tcx.is_trait(def));
        let lifetimes = self
            .tcx
            .hir
            .get_item(def)
            .map_or(0, |item| match &item.kind {
                ItemKind::Struct { generics, .. }
                | ItemKind::Enum { generics, .. }
                | ItemKind::Union { generics, .. } => generics.lifetimes.len(),
                ItemKind::Trait(item) => item.generics.lifetimes.len(),
                _ => 0,
            });
        // An existential trait's arguments leave `Self` out.
        let mut own = args.len();
        while own > 0
            && self
                .tcx
                .param_default(def, (own - 1 + has_self) as u32)
                .is_some_and(|default| {
                    let mut all = args.to_vec();
                    if has_self == 1 {
                        all.insert(0, GenericArg::Ty(Ty::ERROR));
                    }
                    Args::new(&[default]).subst(Args::new(&all)).get(0) == Some(args[own - 1])
                })
        {
            own -= 1;
        }
        let parts: Vec<String> = (0..lifetimes)
            .map(|_| "'_".to_string())
            .chain(
                args[..own]
                    .iter()
                    .map(|arg| arg_to_string(*arg, Some(self))),
            )
            .chain(assoc)
            .collect();
        if parts.is_empty() {
            String::new()
        } else {
            format!("<{}>", parts.join(", "))
        }
    }

    /// `dyn Trait<Assoc = T> + Send`
    fn dynamic(self, preds: &[ExistentialPredicate]) -> String {
        let terms: Vec<(DefId, Ty)> = preds
            .iter()
            .filter_map(|p| match *p {
                ExistentialPredicate::Projection { def, term, .. } => Some((def, term)),
                _ => None,
            })
            .collect();
        let parts: Vec<String> = preds
            .iter()
            .filter_map(|p| match *p {
                ExistentialPredicate::Trait { def, args } => {
                    let path = self.tcx.def_path(def);
                    // `Fn(A) -> R`
                    if ["fn", "fn_mut", "fn_once"]
                        .iter()
                        .any(|lang| self.tcx.lang_item(lang) == Some(def))
                        && let [GenericArg::Ty(inputs)] = args.as_slice()
                        && let TyKind::Tuple(inputs) = *inputs.kind()
                    {
                        let output = terms.first().map_or(Ty::UNIT, |(_, term)| *term);
                        return Some(format!(
                            "{path}{}",
                            self.parenthesized(inputs.as_slice(), output)
                        ));
                    }
                    let assoc = terms
                        .iter()
                        .map(|(def, term)| {
                            format!(
                                "{} = {}",
                                self.tcx.hir.name(*def),
                                format_type(*term, Some(self))
                            )
                        })
                        .collect();
                    Some(format!(
                        "{path}{}",
                        self.generic_args(def, args.as_slice(), assoc)
                    ))
                }
                ExistentialPredicate::AutoTrait(def) => Some(self.tcx.def_path(def)),
                ExistentialPredicate::Projection { .. } => None,
            })
            .collect();
        format!("dyn {}", parts.join(" + "))
    }

    fn parenthesized(self, inputs: &[Ty], output: Ty) -> String {
        let names = Some(self.signature());
        let inputs: Vec<String> = inputs.iter().map(|t| format_type(*t, names)).collect();
        let mut out = format!("({})", inputs.join(", "));
        if !output.is_unit() {
            out.push_str(" -> ");
            out.push_str(&format_type(output, names));
        }
        out
    }
}

fn arg_to_string(arg: GenericArg, names: Option<Names<'_, '_>>) -> String {
    match arg {
        GenericArg::Ty(t) => format_type(t, names),
        GenericArg::Const(c) => const_to_string(c),
    }
}

fn args_to_string(args: &[GenericArg], names: Option<Names<'_, '_>>) -> String {
    if args.is_empty() {
        return String::new();
    }
    let parts: Vec<String> = args.iter().map(|a| arg_to_string(*a, names)).collect();
    format!("<{}>", parts.join(", "))
}

pub fn int_name(t: IntTy) -> &'static str {
    match t {
        IntTy::Isize => "isize",
        IntTy::I8 => "i8",
        IntTy::I16 => "i16",
        IntTy::I32 => "i32",
        IntTy::I64 => "i64",
        IntTy::I128 => "i128",
    }
}

pub fn uint_name(t: UintTy) -> &'static str {
    match t {
        UintTy::Usize => "usize",
        UintTy::U8 => "u8",
        UintTy::U16 => "u16",
        UintTy::U32 => "u32",
        UintTy::U64 => "u64",
        UintTy::U128 => "u128",
    }
}

pub fn float_name(t: FloatTy) -> &'static str {
    match t {
        FloatTy::F16 => "f16",
        FloatTy::F32 => "f32",
        FloatTy::F64 => "f64",
        FloatTy::F128 => "f128",
    }
}

pub fn ty_to_string(t: Ty) -> String {
    format_type(t, None)
}

/// Formats the name exposed by the `type_name` intrinsic.
pub fn type_name(tcx: &TyCtxt<'_>, ty: Ty) -> String {
    format_type(ty, Some(Names::new(tcx)))
}

fn format_type(t: Ty, names: Option<Names<'_, '_>>) -> String {
    let render = |ty| format_type(ty, names);
    let name = |def| names.map_or_else(|| def_name(def), |names| names.tcx.def_path(def));
    match *t.kind() {
        TyKind::Pat(base, r) => format!("({base} is {}..={})", r.start, r.end),
        TyKind::Bool => "bool".into(),
        TyKind::Char => "char".into(),
        TyKind::Int(i) => int_name(i).into(),
        TyKind::Uint(u) => uint_name(u).into(),
        TyKind::Float(f) => float_name(f).into(),
        TyKind::Str => "str".into(),
        TyKind::Never => "!".into(),
        TyKind::Adt(d, args) => match names {
            Some(names) => format!(
                "{}{}",
                name(d),
                names.generic_args(d, args.as_slice(), Vec::new())
            ),
            None => format!("{}{}", name(d), args_to_string(args.as_slice(), None)),
        },
        TyKind::Foreign(d) => name(d),
        TyKind::Array(t, c) => format!("[{}; {}]", render(t), const_to_string(c)),
        TyKind::Slice(t) => format!("[{}]", render(t)),
        TyKind::RawPtr(t, m) => format!(
            "*{} {}",
            if m == Mutability::Mut { "mut" } else { "const" },
            render(t)
        ),
        TyKind::Ref(t, m) => format!(
            "&{}{}{}",
            if names.is_some_and(|names| names.in_signature) {
                "'_ "
            } else {
                ""
            },
            if m == Mutability::Mut { "mut " } else { "" },
            render(t)
        ),
        TyKind::FnDef(d, args) => match names {
            Some(names) => function_item_name(names.tcx, d, args),
            None => format!(
                "fn item {{{}{}}}",
                name(d),
                args_to_string(args.as_slice(), None)
            ),
        },
        TyKind::FnPtr(sig) => {
            let mut s = String::new();
            if sig.unsafe_ {
                s.push_str("unsafe ");
            }
            match sig.abi {
                Abi::C => s.push_str("extern \"C\" "),
                Abi::CUnwind => s.push_str("extern \"C-unwind\" "),
                Abi::System => s.push_str("extern \"system\" "),
                Abi::SystemUnwind => s.push_str("extern \"system-unwind\" "),
                _ => {}
            }
            let names = names.map(Names::signature);
            let render = |ty| format_type(ty, names);
            let inputs: Vec<String> = sig.inputs().iter().map(|t| render(*t)).collect();
            s.push_str(&format!("fn({}", inputs.join(", ")));
            if sig.c_variadic {
                s.push_str(", ...");
            }
            s.push(')');
            if !sig.output().is_unit() {
                s.push_str(&format!(" -> {}", render(sig.output())));
            }
            s
        }
        TyKind::Dynamic(preds) => {
            if let Some(names) = names {
                return names.dynamic(preds.as_slice());
            }
            let parts: Vec<String> = preds
                .as_slice()
                .iter()
                .filter_map(|p| match *p {
                    ExistentialPredicate::Trait { def, args } => Some(format!(
                        "{}{}",
                        name(def),
                        args_to_string(args.as_slice(), None)
                    )),
                    ExistentialPredicate::AutoTrait(def) => Some(name(def)),
                    ExistentialPredicate::Projection { .. } => None,
                })
                .collect();
            format!("dyn {}", parts.join(" + "))
        }
        TyKind::Closure(c, _) if names.is_some() => {
            format!("{}::{{{{closure}}}}", name(c.owner))
        }
        TyKind::Closure(c, _) => format!("{{closure#{}@{}}}", c.index, name(c.owner)),
        TyKind::Coroutine(c, _) => format!("{{coroutine#{}@{}}}", c.index, name(c.owner)),
        TyKind::Tuple(ts) => {
            let parts: Vec<String> = ts.as_slice().iter().map(|t| render(*t)).collect();
            if parts.len() == 1 {
                format!("({},)", parts[0])
            } else {
                format!("({})", parts.join(", "))
            }
        }
        TyKind::Alias(AliasKind::Opaque, a) => format!("impl ?{}#{}", name(a.def), a.index),
        TyKind::Alias(_, a) => {
            let s = a.args.as_slice();
            match s.first() {
                Some(GenericArg::Ty(self_ty)) => format!(
                    "<{} as ?>::{}",
                    render(*self_ty),
                    name(a.def).rsplit("::").next().unwrap_or("")
                ),
                _ => name(a.def),
            }
        }
        TyKind::Param(_, name) => name.as_str().into(),
        TyKind::Infer(InferTy::IntVar(_)) => "{integer}".into(),
        TyKind::Infer(InferTy::FloatVar(_)) => "{float}".into(),
        TyKind::Infer(InferTy::TyVar(_)) => "_".into(),
        TyKind::Error => "{type error}".into(),
    }
}

/// How symbols name an implementation: `path::Type<T>`, or `<path::Type<T> as path::Trait>`.
pub fn impl_name(tcx: &TyCtxt<'_>, def: DefId) -> String {
    let Some(tr) = tcx.impl_trait_ref(def) else {
        return type_name(tcx, tcx.type_of(def));
    };
    let trait_args = args_to_string(&tr.args.as_slice()[1..], Some(Names::new(tcx)));
    let trait_ = tcx.def_path(tr.def);
    format!("<{} as {trait_}{trait_args}>", type_name(tcx, tr.self_ty()))
}

fn function_item_name(tcx: &TyCtxt<'_>, def: DefId, args: Args) -> String {
    let Some(container) = tcx.assoc_container(def) else {
        return format!(
            "{}{}",
            tcx.def_path(def),
            args_to_string(args.as_slice(), Some(Names::new(tcx)))
        );
    };
    let container_count = tcx.generics_of(container).count() as usize;
    let Some((parent_args, method_args)) = args.as_slice().split_at_checked(container_count) else {
        return tcx.def_path(def);
    };
    let render_trait = |tr: TraitRef| {
        let self_ty = type_name(tcx, tr.args.ty(0));
        let trait_args = args_to_string(&tr.args.as_slice()[1..], Some(Names::new(tcx)));
        format!("<{self_ty} as {}{trait_args}>", tcx.def_path(tr.def))
    };
    let parent = match tcx.hir.def_kind(container) {
        DefKind::Trait => render_trait(TraitRef::new(container, Args::new(parent_args))),
        _ => match tcx.impl_trait_ref(container) {
            Some(tr) => render_trait(tr.subst(args)),
            None => type_name(tcx, tcx.type_of(container).subst(args)),
        },
    };
    format!(
        "{parent}::{}{}",
        tcx.hir.name(def),
        args_to_string(method_args, Some(Names::new(tcx)))
    )
}

pub fn const_to_string(c: Const) -> String {
    match c.kind() {
        ConstKind::Value(v) => {
            if c.ty() == Ty::BOOL {
                (v != 0).to_string()
            } else if c.ty().is_signed() {
                (v as i128).to_string()
            } else {
                v.to_string()
            }
        }
        ConstKind::Param(_, n) => n.as_str().into(),
        ConstKind::Infer(_) => "_".into(),
        ConstKind::Unevaluated { .. } => "{const}".into(),
        ConstKind::Error => "{const error}".into(),
    }
}
