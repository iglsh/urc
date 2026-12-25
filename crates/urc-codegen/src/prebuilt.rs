//! The standard library's functions, compiled ahead of the programs that use them.
//!
//! A program refers to them by symbol. Those it reaches go into its object, with everything
//! they refer to themselves, just as if they had been compiled for it.

use crate::constant::{Image, Pool};
use crate::func::{CompiledFn, FnView};
use crate::unwind::CallSite;
use crate::x86_64::asm::Reloc;
use crate::{CodegenCx, Emission, VTable, type_id};
use urc_hir::DefId;
use urc_mir::layout::LayoutCache;
use urc_mir::mono::{Instance, InstanceKind};
use urc_span::FxHashMap;
use urc_span::Symbol as Name;
use urc_ty::{PredList, Ty};

#[derive(Default)]
pub struct Prebuilt {
    index: FxHashMap<Name, u32>,
    pub(crate) nodes: Vec<Node>,
    // What the nodes consist of, in their order. The first ones are those every program needs:
    // few pages of memory have all of it.
    code: Vec<u8>,
    relocs: Vec<Reloc>,
    sites: Vec<CallSite>,
    rodata: Vec<u8>,
    edges: Vec<u32>,
}

/// A part of one of the tables above.
#[derive(Clone, Copy)]
pub(crate) struct Part {
    start: u32,
    end: u32,
}

impl Part {
    /// Moves `items` to the end of `table`.
    fn append<T: Clone>(table: &mut Vec<T>, items: &[T]) -> Part {
        let start = table.len() as u32;
        table.extend_from_slice(items);
        let end = table.len() as u32;
        Part { start, end }
    }

    fn of<T>(self, table: &[T]) -> &[T] {
        &table[self.start as usize..self.end as usize]
    }
}

pub(crate) struct Node {
    pub kind: NodeKind,
    /// The other nodes it refers to.
    edges: Part,
}

pub(crate) enum NodeKind {
    Function {
        symbol: Name,
        global: bool,
        code: Part,
        relocs: Part,
        sites: Option<Part>,
    },
    Static(DefId, Image),
    VTable(VTable),
    Rodata(Name, Part),
    /// An entry of the constant pool.
    Constant(usize),
    /// A function that couldn't be compiled ahead, or whose body depends on the program.
    Missing(Instance),
    MissingStatic(DefId),
    MissingGlue(Ty, bool, Name),
}

impl Prebuilt {
    /// The compiled function of a node, if it is one.
    pub(crate) fn code(&self, node: u32) -> Option<FnView<'_>> {
        match self.nodes[node as usize].kind {
            NodeKind::Function {
                symbol,
                global,
                code,
                relocs,
                sites,
            } => Some(FnView {
                symbol,
                global,
                code: code.of(&self.code),
                relocs: relocs.of(&self.relocs),
                unwind: sites.map(|sites| sites.of(&self.sites)),
            }),
            _ => None,
        }
    }

    pub(crate) fn rodata(&self, part: Part) -> &[u8] {
        part.of(&self.rodata)
    }

    pub(crate) fn edges(&self, node: u32) -> &[u32] {
        self.nodes[node as usize].edges.of(&self.edges)
    }

    pub(crate) fn find(&self, symbol: Name) -> Option<u32> {
        self.index.get(&symbol).copied()
    }

    /// The compiled function of that name.
    pub(crate) fn function(&self, symbol: Name) -> Option<u32> {
        self.find(symbol)
            .filter(|&node| matches!(self.nodes[node as usize].kind, NodeKind::Function { .. }))
    }

    pub(crate) fn static_image(&self, symbol: Name) -> Option<&Image> {
        match &self.nodes[self.find(symbol)? as usize].kind {
            NodeKind::Static(_, image) => Some(image),
            _ => None,
        }
    }

    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }
}

/// The nodes of a [`Prebuilt`] to be.
#[derive(Default)]
struct Parts {
    index: FxHashMap<Name, u32>,
    nodes: Vec<Made>,
}

enum Made {
    Function(CompiledFn),
    Rodata(Name, Vec<u8>),
    Other(NodeKind),
}

impl Parts {
    fn add(&mut self, symbol: Name, node: Made) {
        self.index.insert(symbol, self.nodes.len() as u32);
        self.nodes.push(node);
    }

    fn edges(&self, node: &Made, pool: &Pool) -> Vec<u32> {
        let targets = |relocs: &[Reloc]| -> Vec<Name> { relocs.iter().map(|r| r.symbol).collect() };
        let symbols = match node {
            Made::Function(function) => targets(&function.relocs),
            Made::Other(NodeKind::Static(_, image)) => targets(&image.relocs),
            Made::Other(NodeKind::Constant(index)) => targets(&pool.entries[*index].1.relocs),
            Made::Other(NodeKind::VTable(table)) => table.references().collect(),
            _ => Vec::new(),
        };
        let mut edges: Vec<u32> = symbols
            .iter()
            .filter_map(|symbol| self.index.get(symbol).copied())
            .collect();
        edges.sort_unstable();
        edges.dedup();
        edges
    }

    fn finish(self, pool: &Pool) -> Prebuilt {
        let edges: Vec<_> = self
            .nodes
            .iter()
            .map(|node| self.edges(node, pool))
            .collect();
        // The start of a program is the first node; then what it leads to.
        let mut order = Vec::with_capacity(edges.len());
        let mut places = vec![u32::MAX; edges.len()];
        for root in 0..edges.len() as u32 {
            let mut work = vec![root];
            while let Some(node) = work.pop() {
                if places[node as usize] == u32::MAX {
                    places[node as usize] = order.len() as u32;
                    order.push(node);
                    work.extend(&edges[node as usize]);
                }
            }
        }
        let mut out = Prebuilt::default();
        let mut nodes: Vec<_> = self.nodes.into_iter().map(Some).collect();
        for node in order {
            let kind = match nodes[node as usize].take().expect("each node once") {
                Made::Function(function) => NodeKind::Function {
                    symbol: function.symbol,
                    global: function.global,
                    code: Part::append(&mut out.code, &function.code),
                    relocs: Part::append(&mut out.relocs, &function.relocs),
                    sites: (function.unwind).map(|sites| Part::append(&mut out.sites, &sites)),
                },
                Made::Rodata(name, bytes) => {
                    NodeKind::Rodata(name, Part::append(&mut out.rodata, &bytes))
                }
                Made::Other(kind) => kind,
            };
            let edges = edges[node as usize].iter();
            let edges: Vec<u32> = edges.map(|&edge| places[edge as usize]).collect();
            let edges = Part::append(&mut out.edges, &edges);
            out.nodes.push(Node { kind, edges });
        }
        out.index = self.index;
        for node in out.index.values_mut() {
            *node = places[*node as usize];
        }
        out
    }
}

/// What a [`CodegenCx`] made, for a crate that extends the one it was for.
#[derive(Default)]
pub struct Cache {
    pub(crate) layouts: LayoutCache,
    pub(crate) prebuilt: Prebuilt,
    pub(crate) rodata: FxHashMap<Vec<u8>, Name>,
    pub(crate) symbols: urc_span::cache::ShardedCache<Instance, Name>,
    pub(crate) constants: Pool,
    pub(crate) vtables: FxHashMap<(Ty, PredList), Name>,
    pub(crate) drop_glues: FxHashMap<(Ty, bool), Name>,
    pub(crate) type_ids: type_id::TypeIds,
}

impl Cache {
    pub fn is_empty(&self) -> bool {
        self.prebuilt.is_empty()
    }
}

impl CodegenCx<'_, '_> {
    /// Compiles functions, and everything they need, for the crates that will extend this one.
    /// What can't be compiled is left to those that use it.
    pub fn prebuild(self, instances: &[Instance]) -> Cache {
        let mut prebuilt = Parts::default();
        let mut emission = Emission::new(&self);
        emission.request(instances.iter().copied());
        loop {
            let statics = emission.requested_statics();
            let requested = emission.requested_functions();
            let glues = std::mem::take(&mut self.drop_glues.lock().unwrap().new);
            if statics.is_empty() && requested.is_empty() && glues.is_empty() {
                break;
            }
            for def in statics {
                let kind = match emission.static_image(def) {
                    Ok(Some(image)) => Made::Other(NodeKind::Static(def, image)),
                    Ok(None) => continue,
                    Err(_) => Made::Other(NodeKind::MissingStatic(def)),
                };
                prebuilt.add(self.static_symbol(def), kind);
            }
            for inst in requested {
                let assembly = self.assembly.lock().unwrap().len();
                let compiled = match inst.kind {
                    InstanceKind::AllocatorShim { .. } => Err(None),
                    _ => emission.compile(inst),
                };
                // Assembly is for the system's assembler, which a program may not need.
                let assembles = self.assembly.lock().unwrap().len() != assembly;
                match compiled {
                    Ok(functions) if !assembles => {
                        for function in functions {
                            let symbol = function.symbol;
                            prebuilt.add(symbol, Made::Function(function));
                        }
                    }
                    failed => {
                        if let Err(Some(error)) = failed
                            && std::env::var_os("URC_DEBUG_PREBUILD").is_some()
                        {
                            eprintln!("not prebuilt: {}: {error}", self.symbol_for(inst));
                        }
                        let symbol = self.symbol_for(inst);
                        prebuilt.add(
                            crate::func::tracked_symbol(symbol),
                            Made::Other(NodeKind::Missing(inst)),
                        );
                        prebuilt.add(symbol, Made::Other(NodeKind::Missing(inst)));
                    }
                }
            }
            for ((ty, shallow), name) in glues {
                let kind = match self.compile_drop_glue(ty, shallow, name) {
                    Ok(function) => Made::Function(function),
                    Err(_) => Made::Other(NodeKind::MissingGlue(ty, shallow, name)),
                };
                prebuilt.add(name, kind);
            }
        }
        let catch = self.compile_catch();
        prebuilt.add(catch.symbol, Made::Function(catch));

        let rodata = self.rodata.into_inner().unwrap();
        for (name, offset, size) in rodata.new {
            let bytes = rodata.bytes[offset as usize..][..size as usize].to_vec();
            prebuilt.add(name, Made::Rodata(name, bytes));
        }
        let vtables = self.vtables.into_inner().unwrap();
        for table in vtables.new {
            prebuilt.add(table.name, Made::Other(NodeKind::VTable(table)));
        }
        let constants = self.constants.into_inner().unwrap();
        for (index, (name, _)) in constants.entries.iter().enumerate() {
            prebuilt.add(*name, Made::Other(NodeKind::Constant(index)));
        }
        let prebuilt = prebuilt.finish(&constants);
        Cache {
            layouts: self.lcx.into_cache(),
            prebuilt,
            rodata: rodata.names,
            symbols: self.symbols,
            constants,
            vtables: vtables.names,
            drop_glues: self.drop_glues.into_inner().unwrap().names,
            type_ids: self.type_ids,
        }
    }
}
