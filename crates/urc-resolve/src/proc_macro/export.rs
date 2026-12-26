//! What makes a procedural macro crate a library that the compiler can call: a list of its
//! macros, and a function that gives the entry point of each.

use crate::{ItemNode, Resolver};
use std::fmt::Write;
use std::path::Path;
use urc_span::session::{CrateType, EmitKind};
use urc_span::{Diag, Span, Symbol};
use urc_syntax::ast::{self, AttrArgs, AttrKind, ItemKind};
use urc_syntax::token::{Delim, TokenKind};

pub(super) const LIST: &str = "__urc_proc_macro_list";
pub(super) const ENTRY: &str = "__urc_proc_macro_entry";

/// The methods of a `proc_macro` library's bridge, in order, from the source of its `bridge`
/// module. `None` if URC doesn't speak that version.
pub fn supported(bridge: &str) -> Option<Vec<&str>> {
    // The types that cross the bridge. `is_raw` and `kind` are the same byte.
    let known = [
        "struct DelimSpan<Span> { open, close, entire }",
        "struct Group<TokenStream, Span> { delimiter, stream, span }",
        "struct Punct<Span> { ch, joint, span }",
        "struct Literal<Span, Symbol> { kind, symbol, suffix, span }",
        "struct Diagnostic<Span> { level, message, spans, children }",
        "struct ExpnGlobals<Span> { def_site, call_site, mixed_site }",
    ];
    let ident = [
        "struct Ident<Span, Symbol> { sym, is_raw, span }",
        "struct Ident<Span, Symbol> { sym, kind, span }",
    ];
    if !known.iter().all(|shape| bridge.contains(shape))
        || !ident.iter().any(|shape| bridge.contains(shape))
    {
        return None;
    }
    let (_, api) = bridge.split_once("macro_rules! with_api")?;
    let (_, api) = api.split_once("$m! {")?;
    let (api, _) = api.split_once("\n        }")?;
    let mut methods = Vec::new();
    for method in api.split("fn ").skip(1) {
        let name = method.split_once('(')?.0;
        super::bridge::Method::named(name)?;
        methods.push(name);
    }
    (!methods.is_empty()).then_some(methods)
}

enum Exported {
    Derive(Symbol, Vec<Symbol>),
    Attribute,
    Function,
}

/// What the attributes of a function export it as.
fn exported(item: &ast::Item) -> Option<Result<Exported, &'static str>> {
    item.attrs.iter().find_map(|attr| {
        let AttrKind::Normal(data) = &attr.kind else {
            return None;
        };
        match attr.name()?.as_str() {
            "proc_macro" => Some(Ok(Exported::Function)),
            "proc_macro_attribute" => Some(Ok(Exported::Attribute)),
            "proc_macro_derive" => Some(derive(&data.args)),
            _ => None,
        }
    })
}

/// `Name` or `Name, attributes(a, b)`.
fn derive(args: &AttrArgs) -> Result<Exported, &'static str> {
    const MALFORMED: &str = "malformed `proc_macro_derive` attribute input";
    let AttrArgs::Delimited(args) = args else {
        return Err(MALFORMED);
    };
    let tokens = args.tokens.tokens();
    let end = tokens.iter().position(|token| token.kind == TokenKind::Eof);
    let (name, rest) = tokens[..end.unwrap_or(tokens.len())]
        .split_first()
        .filter(|(name, _)| name.is_ident())
        .ok_or(MALFORMED)?;
    let helpers = match rest {
        [] => Vec::new(),
        [comma] if comma.kind == TokenKind::Comma => Vec::new(),
        [comma, attributes, open, rest @ ..]
            if comma.kind == TokenKind::Comma
                && attributes.sym.as_str() == "attributes"
                && open.kind == TokenKind::Open(Delim::Paren) =>
        {
            rest.iter()
                .take_while(|token| token.kind != TokenKind::Close(Delim::Paren))
                .filter(|token| token.is_ident())
                .map(|token| token.sym)
                .collect()
        }
        _ => return Err(MALFORMED),
    };
    Ok(Exported::Derive(name.sym, helpers))
}

impl Resolver<'_> {
    /// Exports the macros of the crate if it is to become a library with them.
    pub(crate) fn export_proc_macros(&mut self) -> bool {
        let opts = &self.sess.opts;
        if !opts.crate_types.contains(&CrateType::ProcMacro)
            || opts.test
            || !opts.emit.iter().any(|(kind, _)| *kind == EmitKind::Link)
        {
            return false;
        }
        let root = self.crate_roots[crate::CrateNum::LOCAL.0 as usize];
        let methods = match self.bridge_methods(root) {
            Ok(methods) => methods,
            Err(error) => {
                self.sess.dcx.emit(Diag::error(error));
                return false;
            }
        };
        let edition = self.edition_of(root).as_str();
        let mut list = format!("edition {edition}\nmethods {methods}\n");
        let mut entries = String::new();
        let mut count = 0;
        for index in self.base.defs..self.defs.len() {
            let ItemNode::Item(item) = &self.nodes[index] else {
                continue;
            };
            let Some(exported) = exported(item) else {
                continue;
            };
            let name = item.ident.as_str();
            let error = match (&item.kind, exported) {
                _ if self.defs[index].parent != Some(root) => {
                    "functions tagged with `#[proc_macro]`, `#[proc_macro_derive]` or \
                     `#[proc_macro_attribute]` must currently reside in the root of the crate"
                }
                (ItemKind::Fn(_), Ok(exported)) => {
                    let unstable = crate::cfg::has_attr(&item.attrs, "allow_internal_unstable");
                    let exported_name = match &exported {
                        Exported::Derive(name, _) => Some(*name),
                        _ => None,
                    };
                    let parameters = match exported {
                        Exported::Derive(name, helpers) => {
                            let _ = write!(list, "CustomDerive {name}");
                            for helper in helpers {
                                let _ = write!(list, " {helper}");
                            }
                            list.push('\n');
                            1
                        }
                        Exported::Attribute => {
                            let _ = writeln!(list, "Attr {name}");
                            2
                        }
                        Exported::Function => {
                            let _ = writeln!(list, "FuncLike {name}");
                            1
                        }
                    };
                    if unstable {
                        let macro_name = match &exported_name {
                            Some(derive) => derive.as_str(),
                            None => name,
                        };
                        let _ = writeln!(list, "unstable {macro_name}");
                    }
                    let _ = write!(
                        entries,
                        "{count} => Client::expand{parameters}(crate::r#{name}),"
                    );
                    count += 1;
                    continue;
                }
                (_, Err(error)) => error,
                _ => "only functions can be procedural macros",
            };
            self.sess.dcx.emit(Diag::error(error).span(item.span, ""));
        }
        self.generated(
            root,
            &format!(
                "extern crate proc_macro as __urc_proc_macro;
                 extern crate std as __urc_proc_macro_std;
                 #[unsafe(no_mangle)]
                 pub extern \"C\" fn {LIST}(length: &mut usize) -> *const u8 {{
                     const LIST: &str = {list:?};
                     *length = LIST.len();
                     LIST.as_ptr()
                 }}
                 #[unsafe(no_mangle)]
                 pub extern \"C\" fn {ENTRY}(index: usize)
                     -> crate::__urc_proc_macro::bridge::client::Client {{
                     use crate::__urc_proc_macro::bridge::client::Client;
                     match index {{
                         {entries}
                         _ => crate::__urc_proc_macro_std::process::abort(),
                     }}
                 }}"
            ),
            Span::DUMMY,
        );
        true
    }

    fn bridge_methods(&mut self, root: crate::DefId) -> Result<String, String> {
        const MISSING: &str = "procedural macros need the source of the `proc_macro` library";
        let name = Symbol::intern("proc_macro");
        let library = self
            .extern_crate_for(name, root)
            .or_else(|| self.try_load_named_crate(name))
            .ok_or(MISSING)?;
        let directory = self.modules.get(&library).ok_or(MISSING)?.dir.path.clone();
        let bridge = std::fs::read_to_string(directory.join(Path::new("bridge/mod.rs")))
            .map_err(|_| MISSING)?;
        let methods = supported(&bridge)
            .ok_or("the toolchain's `proc_macro` has a bridge that URC doesn't know yet")?;
        Ok(methods.join(" "))
    }
}
