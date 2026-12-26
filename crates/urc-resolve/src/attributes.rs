//! Which attributes are the compiler's own, and which are resolved like any other macro.
use crate::collect::{EXPANDED_DERIVE, derive_paths, derive_paths_of};
use crate::expand::MacroLookup;
use crate::macros::MacroImpl;
use crate::{DefId, InvocKind, ItemNode, Resolver, ScopeId, cfg};
use std::sync::OnceLock;
use urc_span::{Diag, FxHashSet, Symbol};
use urc_syntax::ast;

/// Attributes that are always the compiler's own.
const BUILTIN: &str = "allow allow_internal_unsafe allow_internal_unstable automatically_derived \
    cfg cfg_attr cfg_attr_trace cfg_trace cfi_encoding cold collapse_debuginfo compiler_builtins \
    const_continue const_trait coroutine coverage crate_name crate_type custom_mir \
    debugger_visualizer default default_lib_allocator deny deprecated doc expect export_name \
    export_stable feature ffi_const ffi_pure forbid force_target_feature fundamental ignore \
    inline instruction_set instrument_fn lang link link_name link_ordinal link_section linkage \
    loop_match macro_escape macro_export macro_use marker may_dangle move_size_limit \
    must_not_suspend must_use naked needs_allocator needs_panic_runtime no_builtins no_core \
    no_implicit_prelude no_link no_main no_mangle no_std non_exhaustive optimize panic_handler \
    panic_runtime patchable_function_entry path pattern_complexity_limit pin_v2 pointee \
    prelude_import proc_macro proc_macro_attribute proc_macro_derive profiler_runtime \
    recursion_limit reexport_test_harness_main register_attribute_tool register_lint_tool \
    register_tool repr sanitize should_panic splat stable target_feature test_runner \
    thread_local track_caller type_const type_length_limit unstable unstable_feature_bound \
    unstable_removed used warn windows_subsystem";

/// Macros of the standard library the compiler looks for by name. Another macro of the same
/// name can be imported over them.
const BUILTIN_MACROS: &str = "alloc_error_handler autodiff autodiff_forward autodiff_reverse \
    cfg_accessible cfg_eval contracts_ensures contracts_requires define_opaque derive \
    derive_const eii eii_declaration global_allocator offload_kernel rustdoc_skip_body test_case \
    unsafe_eii";

const TOOLS: [&str; 5] = ["rustfmt", "clippy", "diagnostic", "miri", "rust_analyzer"];

fn names(list: &str) -> FxHashSet<Symbol> {
    list.split_whitespace().map(Symbol::intern).collect()
}

fn is_builtin(name: Symbol) -> bool {
    static NAMES: OnceLock<FxHashSet<Symbol>> = OnceLock::new();
    NAMES.get_or_init(|| names(BUILTIN)).contains(&name) || name.as_str().starts_with("rustc_")
}

fn is_builtin_macro(name: Symbol) -> bool {
    static NAMES: OnceLock<FxHashSet<Symbol>> = OnceLock::new();
    NAMES.get_or_init(|| names(BUILTIN_MACROS)).contains(&name)
}

/// Whether one of an item's derives declares an attribute.
#[derive(PartialEq, Eq)]
enum Helper {
    Yes,
    No,
    /// A derive isn't resolved, or what it declares isn't known.
    Unknown,
}

impl Resolver<'_> {
    fn derive_helper(
        &self,
        attrs: &[ast::Attribute],
        name: Symbol,
        module: DefId,
        scope: ScopeId,
    ) -> Helper {
        let mut result = Helper::No;
        let expanded = derive_paths_of(attrs, |attr| {
            attr.has_name(Symbol::intern(EXPANDED_DERIVE))
                .then(|| cfg::attr_item(attr).map(|item| (item, false)))?
        });
        for (path, _, _) in derive_paths(attrs).into_iter().chain(expanded) {
            let MacroLookup::Found(def) = self.resolve_macro_path(&path, module, scope, false)
            else {
                result = Helper::Unknown;
                continue;
            };
            match self.derive_helpers.get(&def) {
                Some(names) if names.contains(&name) => return Helper::Yes,
                Some(_) => {}
                None => {
                    let known = self.macros.get(&def);
                    if known.is_some_and(|m| !matches!(m.kind, MacroImpl::Builtin(_))) {
                        result = Helper::Unknown;
                    }
                }
            }
        }
        result
    }

    /// The first attribute that names a macro: its index and what it says.
    pub(crate) fn attribute_macro<'a>(
        &self,
        attrs: &'a [ast::Attribute],
        module: DefId,
        scope: ScopeId,
        first: usize,
    ) -> Option<(usize, &'a ast::AttrItem)> {
        let attributes = attrs.iter().enumerate().skip(first);
        for (index, attribute) in attributes {
            let Some(item) = cfg::attr_item(attribute) else {
                continue;
            };
            match item.path.segments.as_slice() {
                [] => continue,
                [name] => {
                    let name = name.ident.name;
                    if is_builtin(name)
                        || (is_builtin_macro(name) && !self.attribute_macro_names.contains(&name))
                        || self.derive_helper(attrs, name, module, scope) == Helper::Yes
                    {
                        continue;
                    }
                }
                [tool, .., name] => {
                    let known = |name| self.attribute_macro_names.contains(&name);
                    if TOOLS.contains(&tool.ident.as_str())
                        || (!known(name.ident.name) && self.registers_tools(module))
                    {
                        continue;
                    }
                }
            }
            return Some((index, item));
        }
        None
    }

    /// Whether an attribute names a macro of the standard library, as far as is known.
    pub(crate) fn names_builtin_macro(
        &self,
        path: &ast::Path,
        module: DefId,
        scope: ScopeId,
    ) -> bool {
        let MacroLookup::Found(def) = self.resolve_macro_path(path, module, scope, false) else {
            return false;
        };
        match &self.nodes[def.0 as usize] {
            ItemNode::Item(item) => cfg::has_attr(&item.attrs, "rustc_builtin_macro"),
            _ => false,
        }
    }

    fn registers_tools(&self, module: DefId) -> bool {
        let features = self.crate_features.get(&self.def(module).krate);
        features.is_some_and(|names| names.contains(&Symbol::intern("register_tool")))
    }

    /// An attribute that names no macro, as far as is known: whether the item goes on
    /// without it. Only when `forced` is it certain that there is none.
    pub(crate) fn pass_over_attribute(&mut self, invocation: usize, forced: bool) -> bool {
        let call = &self.invocations[invocation];
        let InvocKind::Attr {
            path,
            item: Some((item, _)),
            ..
        } = &call.kind
        else {
            return false;
        };
        let helper = match path.segments.as_slice() {
            // The library itself has no such macros while it is being compiled.
            [name] if matches!(name.ident.as_str(), "test" | "bench") => Helper::Unknown,
            [name] => self.derive_helper(&item.attrs, name.ident.name, call.module, call.scope),
            _ => Helper::No,
        };
        if helper != Helper::Yes && !forced {
            return false;
        }
        if helper == Helper::No {
            let name = crate::expand::path_to_string(path);
            self.sess.dcx.emit(
                Diag::error(format!("cannot find attribute `{name}` in this scope"))
                    .span(path.span, ""),
            );
        }
        self.expand_without_attribute(invocation, None);
        true
    }
}
