//! Symbol names, in rustc's legacy mangling (`_ZN…17h<hash>E`) so tools that demangle Rust
//! symbols (debuggers, profilers, hyprlnk's diagnostics) show readable paths.

use std::hash::{BuildHasher, Hash, Hasher};
use urc_hir::DefId;
use urc_mir::mono::{Instance, InstanceKind};
use urc_span::Symbol as Name;
use urc_ty::TyCtxt;

fn escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            'a'..='z' | 'A'..='Z' | '0'..='9' | '_' => out.push(c),
            '<' => out.push_str("$LT$"),
            '>' => out.push_str("$GT$"),
            ' ' => out.push_str("$u20$"),
            '&' => out.push_str("$RF$"),
            '*' => out.push_str("$BP$"),
            '@' => out.push_str("$SP$"),
            ',' => out.push_str("$C$"),
            ':' | '-' => out.push('.'),
            c => out.push_str(&format!("$u{:x}$", c as u32)),
        }
    }
    if out.starts_with(|c: char| c.is_ascii_digit() || c == '$') {
        out.insert(0, '_');
    }
    out
}

fn mangle_path(parts: &[String], hash: u64) -> Name {
    let mut s = String::from("_ZN");
    for p in parts {
        let e = escape(p);
        s.push_str(&e.len().to_string());
        s.push_str(&e);
    }
    let h = format!("h{hash:016x}");
    s.push_str(&h.len().to_string());
    s.push_str(&h);
    s.push('E');
    s.into()
}

/// The path of a definition. What's in an implementation has its type for a path.
fn path_parts(tcx: &TyCtxt<'_>, def: DefId) -> Vec<String> {
    let mut inside = Vec::new();
    let mut container = Some(def);
    while let Some(outer) = container {
        if let urc_hir::DefKind::Impl { .. } = tcx.hir.def_kind(outer) {
            let name = urc_ty::print::impl_name(tcx, outer);
            let plain = !name.contains(['<', '[', '(', '&', '*', ' ']);
            let mut parts: Vec<String> = match name.find('<') {
                _ if plain => name.split("::").map(str::to_owned).collect(),
                // `path::Type<path::Argument>`
                Some(start) if start > 0 && !name[..start].contains(['[', '(', '&', '*', ' ']) => {
                    let split = name[..start].rfind("::").map_or(0, |at| at + 2);
                    let path = name[..split].split("::").filter(|part| !part.is_empty());
                    path.chain([&name[split..]]).map(str::to_owned).collect()
                }
                _ => vec![name],
            };
            parts.extend(inside.into_iter().rev());
            return parts;
        }
        inside.push(tcx.hir.name(outer).to_string());
        container = tcx.hir.parent(outer);
    }
    tcx.def_path(def).split("::").map(str::to_owned).collect()
}

/// The symbol of a function that is told where it's called from.
pub(crate) fn tracked_symbol(symbol: Name) -> Name {
    let name = symbol.as_str();
    match name.len().checked_sub("h0123456789abcdefE".len()) {
        Some(at) if name.starts_with("_ZN") && name[at..].starts_with('h') => {
            format!("{}h{:016x}E", &name[..at], hash_of(("tracked", name))).into()
        }
        _ => format!(".Lurc.caller.{name}").into(),
    }
}

fn hash_of(x: impl Hash) -> u64 {
    let mut h = rustc_hash::FxBuildHasher.build_hasher();
    x.hash(&mut h);
    h.finish()
}

pub fn symbol_name(tcx: &TyCtxt<'_>, inst: Instance) -> Name {
    match inst.kind {
        InstanceKind::Foreign(d) => {
            let item = tcx.hir.get_item(d);
            item.and_then(|i| i.attrs.link_name)
                .unwrap_or(tcx.hir.name(d))
        }
        InstanceKind::Item(d) => {
            if let Some(item) = tcx.hir.get_item(d) {
                if let Some(e) = item.attrs.export_name {
                    return e;
                }
                if item.attrs.no_mangle
                    || item
                        .attrs
                        .rustc
                        .iter()
                        .any(|attr| attr.as_str() == "rustc_std_internal_symbol")
                {
                    return item.name;
                }
            }
            if tcx.lang_item("eh_personality") == Some(d) {
                return "rust_eh_personality".into();
            }
            let parts = path_parts(tcx, d);
            // Debug type names omit closure captures/generic arguments. Hash
            // semantic identities, or distinct closure shims get one symbol.
            // All Rust instances are currently emitted into the final object
            // from source-backed metadata, sharing these type interners.
            // Two versions/renames of a crate can have the same readable path
            // in a shared frontend. Definition identity disambiguates them.
            let key = (d, inst.args);
            mangle_path(&parts, hash_of(key))
        }
        InstanceKind::Closure(c) => {
            let mut parts = path_parts(tcx, c.owner);
            parts.push("{{closure}}".to_owned());
            let key = (c, inst.args);
            mangle_path(&parts, hash_of(key))
        }
        InstanceKind::CoroutinePoll(c) => {
            let mut parts = path_parts(tcx, c.owner);
            parts.push("{{closure}}".to_owned());
            mangle_path(&parts, hash_of((inst.kind, inst.args)))
        }
        InstanceKind::VtableShim(d)
        | InstanceKind::ClosureCallShim(d)
        | InstanceKind::FnPtrCallShim(d)
        | InstanceKind::FnPtrConversionShim(d)
        | InstanceKind::ReifyShim(d) => {
            mangle_path(&path_parts(tcx, d), hash_of((inst.kind, inst.args)))
        }
        // The same for every allocator: the callers can be compiled before it's known.
        InstanceKind::AllocatorShim { function, .. } => {
            mangle_path(&["urc_allocator".to_string()], hash_of(function))
        }
        other => {
            let key = (other, inst.args);
            mangle_path(&["urc_shim".to_string()], hash_of(key))
        }
    }
}

pub fn static_symbol(tcx: &TyCtxt<'_>, def: DefId) -> Name {
    if let Some(item) = tcx.hir.get_item(def) {
        if let Some(e) = item.attrs.export_name {
            return e;
        }
        if item.attrs.no_mangle {
            return item.name;
        }
        if let urc_hir::ItemKind::Static { foreign: true, .. } = item.kind {
            return item.attrs.link_name.unwrap_or(item.name);
        }
    }
    let parts = path_parts(tcx, def);
    mangle_path(&parts, hash_of(def))
}
