//! Names for functions with their type arguments, like `BTreeMap<String, usize>::insert`, that
//! mean the same in another process: definitions have other numbers there.
use std::fmt::Write;
use std::path::PathBuf;
use urc_hir::{BodyId, DefId, ItemKind, Mutability};
use urc_mir::mono::{Instance, InstanceKind};
use urc_span::{FxHashMap, Symbol, source_map};
use urc_ty::{
    Abi, Args, ClosureRef, Const, ConstKind, ExistentialPredicate, FnSig, GenericArg, PredList, Ty,
    TyCtxt, TyKind,
};

/// Where a definition is written, what it's called, and what it is: a macro can write several
/// things in one place.
type Place = (PathBuf, u32, Symbol, &'static str);

fn place(tcx: &TyCtxt<'_>, def: DefId) -> Option<Place> {
    let item = tcx.hir.get_item(def)?;
    let file = source_map().file_of(item.span.lo)?;
    let kind = match item.kind {
        ItemKind::Fn(_) => "fn",
        ItemKind::Trait(_) => "trait",
        ItemKind::TyAlias { .. } => "type",
        _ => "item",
    };
    Some((
        file.path.clone()?,
        item.span.lo - file.start,
        item.name,
        kind,
    ))
}

/// Writes instances down, and the definitions they mention once each, by number: these start
/// over with each writer.
pub(crate) struct Writer<'a, 'h> {
    tcx: &'a TyCtxt<'h>,
    definitions: FxHashMap<DefId, usize>,
    out: String,
}

impl<'a, 'h> Writer<'a, 'h> {
    pub fn new(tcx: &'a TyCtxt<'h>) -> Self {
        Writer {
            tcx,
            definitions: FxHashMap::default(),
            out: String::from("definitions\n"),
        }
    }

    pub fn finish(self) -> String {
        self.out
    }

    /// Leaves out what the crate being compiled has a part in.
    pub fn add(&mut self, instance: Instance) {
        let mut line = String::from("instance");
        if self.instance(instance, &mut line).is_some() {
            self.out.push_str(&line);
            self.out.push('\n');
        }
    }

    fn definition(&mut self, def: DefId, line: &mut String) -> Option<()> {
        let next = self.definitions.len();
        let number = match self.definitions.get(&def) {
            Some(&number) => number,
            None => {
                let (path, offset, name, kind) = place(self.tcx, def)?;
                if !crate::dependencies::is_immutable(&path) {
                    return None;
                }
                let path = path.display();
                let _ = writeln!(self.out, "definition\t{offset}\t{name}\t{kind}\t{path}");
                self.definitions.insert(def, next);
                next
            }
        };
        let _ = write!(line, " {number}");
        Some(())
    }

    fn closure(&mut self, closure: ClosureRef, line: &mut String) -> Option<()> {
        // Those in constants aren't worth it.
        let item = self.tcx.hir.get_item(closure.owner)?;
        let ItemKind::Fn(function) = &item.kind else {
            return None;
        };
        if function.body != Some(BodyId(closure.body)) {
            return None;
        }
        self.definition(closure.owner, line)?;
        let _ = write!(line, " {} {}", closure.index, u8::from(closure.by_move));
        Some(())
    }

    fn instance(&mut self, instance: Instance, line: &mut String) -> Option<()> {
        use InstanceKind::*;
        let (name, def, closure) = match instance.kind {
            Item(def) => ("item", Some(def), None),
            Closure(closure) => ("closure", None, Some(closure)),
            CoroutinePoll(closure) => ("poll", None, Some(closure)),
            CoroutineDrop(closure) => ("drop", None, Some(closure)),
            VtableShim(def) => ("vtable", Some(def), None),
            ClosureCallShim(def) => ("call-closure", Some(def), None),
            FnPtrCallShim(def) => ("call-pointer", Some(def), None),
            CloneShim => ("clone", None, None),
            ClosureFnPointerShim => ("closure-pointer", None, None),
            FnPtrConversionShim(def) => ("convert-pointer", Some(def), None),
            ReifyShim(def) => ("reify", Some(def), None),
            Virtual(_) | Foreign(_) | Intrinsic(_) | AllocatorShim { .. } => return None,
        };
        let _ = write!(line, " {name}");
        if let Some(def) = def {
            self.definition(def, line)?;
        }
        if let Some(closure) = closure {
            self.closure(closure, line)?;
        }
        self.arguments(instance.args, line)
    }

    fn arguments(&mut self, args: Args, line: &mut String) -> Option<()> {
        let _ = write!(line, " {}", args.len());
        for argument in args.as_slice() {
            match *argument {
                GenericArg::Ty(ty) => self.ty(ty, line)?,
                GenericArg::Const(value) => {
                    line.push_str(" =");
                    self.constant(value, line)?;
                }
            }
        }
        Some(())
    }

    fn constant(&mut self, value: Const, line: &mut String) -> Option<()> {
        let ConstKind::Value(bits) = value.kind() else {
            return None;
        };
        self.ty(value.ty(), line)?;
        let _ = write!(line, " {bits}");
        Some(())
    }

    fn types(&mut self, types: &[Ty], line: &mut String) -> Option<()> {
        let _ = write!(line, " {}", types.len());
        types.iter().try_for_each(|&ty| self.ty(ty, line))
    }

    fn ty(&mut self, ty: Ty, line: &mut String) -> Option<()> {
        let mutable = |mutability| match mutability {
            Mutability::Mut => "mut",
            Mutability::Not => "not",
        };
        match *ty.kind() {
            TyKind::Bool
            | TyKind::Char
            | TyKind::Str
            | TyKind::Never
            | TyKind::Int(_)
            | TyKind::Uint(_)
            | TyKind::Float(_) => {
                let _ = write!(line, " {ty}");
            }
            TyKind::Adt(def, args) => {
                line.push_str(" adt");
                self.definition(def, line)?;
                self.arguments(args, line)?;
            }
            TyKind::FnDef(def, args) => {
                line.push_str(" function");
                self.definition(def, line)?;
                self.arguments(args, line)?;
            }
            TyKind::Closure(closure, args) => {
                line.push_str(" closure");
                self.closure(closure, line)?;
                self.arguments(args, line)?;
            }
            TyKind::Array(element, length) => {
                line.push_str(" array");
                self.ty(element, line)?;
                self.constant(length, line)?;
            }
            TyKind::Slice(element) => {
                line.push_str(" slice");
                self.ty(element, line)?;
            }
            TyKind::RawPtr(to, mutability) => {
                let _ = write!(line, " pointer {}", mutable(mutability));
                self.ty(to, line)?;
            }
            TyKind::Ref(to, mutability) => {
                let _ = write!(line, " reference {}", mutable(mutability));
                self.ty(to, line)?;
            }
            TyKind::Tuple(types) => {
                line.push_str(" tuple");
                self.types(types.as_slice(), line)?;
            }
            TyKind::FnPtr(signature) if signature.abi == Abi::Rust && !signature.c_variadic => {
                let _ = write!(line, " signature {}", u8::from(signature.unsafe_));
                self.types(signature.inputs_and_output.as_slice(), line)?;
            }
            TyKind::Dynamic(predicates) => {
                let predicates = predicates.as_slice();
                let _ = write!(line, " dyn {}", predicates.len());
                for predicate in predicates {
                    match *predicate {
                        ExistentialPredicate::Trait { def, args } => {
                            line.push_str(" trait");
                            self.definition(def, line)?;
                            self.arguments(args, line)?;
                        }
                        ExistentialPredicate::Projection { def, args, term } => {
                            line.push_str(" output");
                            self.definition(def, line)?;
                            self.arguments(args, line)?;
                            self.ty(term, line)?;
                        }
                        ExistentialPredicate::AutoTrait(def) => {
                            line.push_str(" auto");
                            self.definition(def, line)?;
                        }
                    }
                }
            }
            _ => return None,
        }
        Some(())
    }
}

/// Reads what a [`Writer`] wrote.
pub(crate) struct Reader<'a, 'h> {
    tcx: &'a TyCtxt<'h>,
    /// Two definitions that can't be told apart are none.
    places: FxHashMap<Place, Option<DefId>>,
    definitions: Vec<Option<DefId>>,
}

type Words<'w> = std::str::Split<'w, char>;

impl<'a, 'h> Reader<'a, 'h> {
    pub fn read(tcx: &'a TyCtxt<'h>, text: &str) -> Vec<Instance> {
        let mut places = FxHashMap::default();
        for item in tcx.hir.items.iter().flatten() {
            if let Some(place) = place(tcx, item.def) {
                places
                    .entry(place)
                    .and_modify(|def| *def = None)
                    .or_insert(Some(item.def));
            }
        }
        let mut reader = Reader {
            tcx,
            places,
            definitions: Vec::new(),
        };
        let mut found = Vec::new();
        for line in text.lines() {
            if line == "definitions" {
                reader.definitions.clear();
            } else if let Some(definition) = line.strip_prefix("definition\t") {
                let definition = reader.find(definition);
                reader.definitions.push(definition);
            } else if let Some(instance) = line.strip_prefix("instance ") {
                found.extend(reader.instance(&mut instance.split(' ')));
            }
        }
        found
    }

    fn find(&self, definition: &str) -> Option<DefId> {
        let mut parts = definition.splitn(4, '\t');
        let (offset, name) = (parts.next()?.parse().ok()?, Symbol::intern(parts.next()?));
        let kinds = ["fn", "trait", "type", "item"];
        let kind = parts.next()?;
        let kind = kinds.into_iter().find(|known| *known == kind)?;
        *self
            .places
            .get(&(parts.next()?.into(), offset, name, kind))?
    }

    fn number<T: std::str::FromStr>(&self, words: &mut Words<'_>) -> Option<T> {
        words.next()?.parse().ok()
    }

    fn definition(&self, words: &mut Words<'_>) -> Option<DefId> {
        *self.definitions.get(self.number::<usize>(words)?)?
    }

    fn closure(&self, words: &mut Words<'_>) -> Option<ClosureRef> {
        let owner = self.definition(words)?;
        let ItemKind::Fn(function) = &self.tcx.hir.get_item(owner)?.kind else {
            return None;
        };
        Some(ClosureRef {
            owner,
            body: function.body?.0,
            index: self.number(words)?,
            by_move: words.next()? == "1",
        })
    }

    fn instance(&self, words: &mut Words<'_>) -> Option<Instance> {
        let kind = match words.next()? {
            "item" => InstanceKind::Item(self.definition(words)?),
            "closure" => InstanceKind::Closure(self.closure(words)?),
            "poll" => InstanceKind::CoroutinePoll(self.closure(words)?),
            "drop" => InstanceKind::CoroutineDrop(self.closure(words)?),
            "vtable" => InstanceKind::VtableShim(self.definition(words)?),
            "call-closure" => InstanceKind::ClosureCallShim(self.definition(words)?),
            "call-pointer" => InstanceKind::FnPtrCallShim(self.definition(words)?),
            "clone" => InstanceKind::CloneShim,
            "closure-pointer" => InstanceKind::ClosureFnPointerShim,
            "convert-pointer" => InstanceKind::FnPtrConversionShim(self.definition(words)?),
            "reify" => InstanceKind::ReifyShim(self.definition(words)?),
            _ => return None,
        };
        let args = self.arguments(words)?;
        Some(Instance { kind, args })
    }

    fn arguments(&self, words: &mut Words<'_>) -> Option<Args> {
        let count = self.number::<usize>(words)?;
        let mut args = Vec::with_capacity(count);
        for _ in 0..count {
            let word = words.next()?;
            args.push(if word == "=" {
                GenericArg::Const(self.constant(words)?)
            } else {
                GenericArg::Ty(self.ty(word, words)?)
            });
        }
        Some(Args::new(&args))
    }

    fn constant(&self, words: &mut Words<'_>) -> Option<Const> {
        let ty = self.next_ty(words)?;
        Some(Const::new(ty, ConstKind::Value(self.number(words)?)))
    }

    fn next_ty(&self, words: &mut Words<'_>) -> Option<Ty> {
        let word = words.next()?;
        self.ty(word, words)
    }

    fn types(&self, words: &mut Words<'_>) -> Option<Vec<Ty>> {
        let count = self.number::<usize>(words)?;
        (0..count).map(|_| self.next_ty(words)).collect()
    }

    fn ty(&self, word: &str, words: &mut Words<'_>) -> Option<Ty> {
        let mutability = |words: &mut Words<'_>| {
            Some(match words.next()? {
                "mut" => Mutability::Mut,
                _ => Mutability::Not,
            })
        };
        Some(match word {
            "adt" => Ty::adt(self.definition(words)?, self.arguments(words)?),
            "function" => Ty::fn_def(self.definition(words)?, self.arguments(words)?),
            "closure" => {
                let closure = self.closure(words)?;
                Ty::new(TyKind::Closure(closure, self.arguments(words)?))
            }
            "array" => Ty::array(self.next_ty(words)?, self.constant(words)?),
            "slice" => Ty::new(TyKind::Slice(self.next_ty(words)?)),
            "pointer" => {
                let mutability = mutability(words)?;
                Ty::new(TyKind::RawPtr(self.next_ty(words)?, mutability))
            }
            "reference" => {
                let mutability = mutability(words)?;
                Ty::reference(self.next_ty(words)?, mutability)
            }
            "tuple" => Ty::tuple(&self.types(words)?),
            "signature" => {
                let unsafe_ = words.next()? == "1";
                let types = self.types(words)?;
                let (output, inputs) = types.split_last()?;
                Ty::fn_ptr(FnSig::new(inputs, *output, false, unsafe_, Abi::Rust))
            }
            "dyn" => {
                let count = self.number::<usize>(words)?;
                let mut predicates = Vec::with_capacity(count);
                for _ in 0..count {
                    predicates.push(match words.next()? {
                        "trait" => ExistentialPredicate::Trait {
                            def: self.definition(words)?,
                            args: self.arguments(words)?,
                        },
                        "output" => ExistentialPredicate::Projection {
                            def: self.definition(words)?,
                            args: self.arguments(words)?,
                            term: self.next_ty(words)?,
                        },
                        _ => ExistentialPredicate::AutoTrait(self.definition(words)?),
                    });
                }
                Ty::new(TyKind::Dynamic(PredList::new(&predicates)))
            }
            primitive => {
                let known = [
                    Ty::BOOL,
                    Ty::CHAR,
                    Ty::STR,
                    Ty::NEVER,
                    Ty::I8,
                    Ty::I16,
                    Ty::I32,
                    Ty::I64,
                    Ty::I128,
                    Ty::ISIZE,
                    Ty::U8,
                    Ty::U16,
                    Ty::U32,
                    Ty::U64,
                    Ty::U128,
                    Ty::USIZE,
                    Ty::F16,
                    Ty::F32,
                    Ty::F64,
                    Ty::F128,
                ];
                known.into_iter().find(|ty| ty.to_string() == primitive)?
            }
        })
    }
}
