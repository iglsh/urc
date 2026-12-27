//! The standard library's functions, compiled ahead of the programs that use them.
//!
//! A program refers to them by symbol. Those it reaches go into its object, with everything
//! they refer to themselves, just as if they had been compiled for it.

use crate::constant::{Image, Pool};
use crate::func::{CompiledFn, FnView};
use crate::unwind::CallSite;
use crate::x86_64::asm::Reloc;
use crate::{CodegenCx, Emission, Rodata, VTable, type_id};
use urc_hir::DefId;
use urc_mir::layout::LayoutCache;
use urc_mir::mono::{Instance, InstanceKind};
use urc_span::Symbol as Name;
use urc_span::{FxHashMap, FxHashSet};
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
        saved: (u8, u8),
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
                saved,
            } => Some(FnView {
                symbol,
                global,
                code: code.of(&self.code),
                relocs: relocs.of(&self.relocs),
                unwind: sites.map(|sites| sites.of(&self.sites)),
                saved,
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

    fn push(&mut self, node: Made, edges: &[u32]) {
        let kind = match node {
            Made::Function(function) => NodeKind::Function {
                symbol: function.symbol,
                global: function.global,
                code: Part::append(&mut self.code, &function.code),
                relocs: Part::append(&mut self.relocs, &function.relocs),
                sites: (function.unwind).map(|sites| Part::append(&mut self.sites, &sites)),
                saved: function.saved,
            },
            Made::Rodata(name, bytes) => {
                NodeKind::Rodata(name, Part::append(&mut self.rodata, &bytes))
            }
            Made::Other(kind) => kind,
        };
        let edges = Part::append(&mut self.edges, edges);
        self.nodes.push(Node { kind, edges });
    }

    /// Adds nodes. Only those that aren't `private` can be found by their symbols.
    fn extend(&mut self, nodes: Vec<(Name, Made)>, private: &FxHashSet<Name>, pool: &Pool) {
        let first = self.nodes.len() as u32;
        let places = nodes.iter().zip(first..);
        let places: FxHashMap<Name, u32> = places.map(|((name, _), at)| (*name, at)).collect();
        for (_, node) in nodes {
            let edges = edges(&node, pool, |symbol| {
                places.get(&symbol).copied().or_else(|| self.find(symbol))
            });
            self.push(node, &edges);
        }
        let public = places.iter().filter(|(name, _)| !private.contains(*name));
        self.index.extend(public);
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
        edges(node, pool, |symbol| self.index.get(&symbol).copied())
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
            let made = nodes[node as usize].take().expect("each node once");
            let edges = edges[node as usize].iter();
            let edges: Vec<u32> = edges.map(|&edge| places[edge as usize]).collect();
            out.push(made, &edges);
        }
        out.index = self.index;
        for node in out.index.values_mut() {
            *node = places[*node as usize];
        }
        out
    }
}

/// The nodes that `find` has for what `node` refers to.
fn edges(node: &Made, pool: &Pool, find: impl Fn(Name) -> Option<u32>) -> Vec<u32> {
    let targets = |relocs: &[Reloc]| -> Vec<Name> { relocs.iter().map(|r| r.symbol).collect() };
    let symbols = match node {
        Made::Function(function) => targets(&function.relocs),
        Made::Other(NodeKind::Static(_, image)) => targets(&image.relocs),
        Made::Other(NodeKind::Constant(index)) => targets(&pool.entries[*index].1.relocs),
        Made::Other(NodeKind::VTable(table)) => table.references().collect(),
        _ => Vec::new(),
    };
    let mut edges: Vec<u32> = symbols.iter().filter_map(|&symbol| find(symbol)).collect();
    edges.sort_unstable();
    edges.dedup();
    edges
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

/// What one of several crates left for those after it.
pub(crate) struct Finished {
    /// The symbols other crates may have too, for something else.
    private: FxHashSet<Name>,
    /// What has to be compiled again for each crate that uses it.
    missing: Vec<(Name, NodeKind)>,
    statics: Vec<(DefId, Image)>,
    pub(crate) functions: Vec<CompiledFn>,
    pub(crate) rodata: Rodata,
    pub(crate) vtables: Vec<VTable>,
}

impl Finished {
    pub(crate) fn new(
        cx: &CodegenCx<'_, '_>,
        done: &FxHashSet<Instance>,
        statics: &FxHashMap<DefId, Image>,
    ) -> Finished {
        let named = |def| {
            let item = cx.tcx.hir.get_item(def);
            item.is_some_and(|item| item.attrs.no_mangle || item.attrs.export_name.is_some())
        };
        let mut private = FxHashSet::default();
        let mut missing = Vec::new();
        for &inst in done {
            let shim = matches!(inst.kind, InstanceKind::AllocatorShim { .. });
            let named = matches!(inst.kind, InstanceKind::Item(def) if named(def));
            if shim || named {
                let symbol = cx.symbol_for(inst);
                for symbol in [symbol, crate::mangle::tracked_symbol(symbol)] {
                    missing.push((symbol, NodeKind::Missing(inst)));
                    if named {
                        private.insert(symbol);
                    }
                }
            }
        }
        let mut kept = Vec::new();
        for (&def, image) in statics {
            if named(def) {
                let symbol = cx.static_symbol(def);
                private.insert(symbol);
                missing.push((symbol, NodeKind::MissingStatic(def)));
            } else {
                kept.push((def, image.clone()));
            }
        }
        // In an order that's the same every time.
        missing.sort_unstable_by_key(|(name, _)| name.as_str());
        kept.sort_unstable_by_key(|(def, _)| *def);
        Finished {
            private,
            missing,
            statics: kept,
            functions: Vec::new(),
            rodata: Rodata::default(),
            vtables: Vec::new(),
        }
    }
}

impl CodegenCx<'_, '_> {
    /// For the next crate, after [`crate::codegen`] of this one. It gets the functions both
    /// need as they are. `None` if they can't be used again.
    pub fn into_cache(self) -> Option<Cache> {
        let finished = self.finished.into_inner().unwrap()?;
        let constants = self.constants.into_inner().unwrap();
        let mut prebuilt = self.prebuilt;
        let known: FxHashSet<Name> = finished.missing.iter().map(|(name, _)| *name).collect();
        let mut nodes: Vec<(Name, Made)> = Vec::new();
        for (name, kind) in finished.missing {
            nodes.push((name, Made::Other(kind)));
        }
        for function in finished.functions {
            if !known.contains(&function.symbol) {
                nodes.push((function.symbol, Made::Function(function)));
            }
        }
        for (def, image) in finished.statics {
            let name = crate::mangle::static_symbol(self.tcx, def);
            nodes.push((name, Made::Other(NodeKind::Static(def, image))));
        }
        for (name, offset, size) in finished.rodata.new {
            let bytes = finished.rodata.bytes[offset as usize..][..size as usize].to_vec();
            nodes.push((name, Made::Rodata(name, bytes)));
        }
        for table in finished.vtables {
            nodes.push((table.name, Made::Other(NodeKind::VTable(table))));
        }
        // They are numbered: the last ones are new.
        let old = |name: &Name| prebuilt.find(*name).is_some();
        let new = constants.entries.iter().enumerate().rev();
        for (index, (name, _)) in new.take_while(|(_, (name, _))| !old(name)) {
            nodes.push((*name, Made::Other(NodeKind::Constant(index))));
        }
        prebuilt.extend(nodes, &finished.private, &constants);
        Some(Cache {
            layouts: self.lcx.into_cache(),
            prebuilt,
            rodata: finished.rodata.names,
            symbols: self.symbols,
            constants,
            vtables: self.vtables.into_inner().unwrap().names,
            drop_glues: self.drop_glues.into_inner().unwrap().names,
            type_ids: self.type_ids,
        })
    }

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
                            crate::mangle::tracked_symbol(symbol),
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
