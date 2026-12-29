//! Names that aren't written as names of their kind are. The rules are those of rustc's
//! `rustc_lint::nonstandard_style`.

use crate::attrs;
use crate::cx::BodyCx;
use crate::diag::{Applicability, Finding};
use crate::early::{EarlyCx, FnPlace};
use crate::lint::*;
use urc_hir::{DefKind, LocalId, PatId, PatKind, QPath, Res};
use urc_span::Ident;
use urc_syntax::ast::{
    self, AssocItem, AssocItemKind, AttrKind, Attribute, Extern, FieldDef, FnDecl,
    GenericParamKind, Generics, Item, ItemKind, Variant,
};

/// Some characters have a case but can't be given another one.
fn has_case(c: char) -> bool {
    // Georgian has capitals, but not at the start of words.
    !c.to_lowercase().eq(c.to_uppercase()) && !('\u{10d0}'..='\u{10ff}').contains(&c)
}

fn is_camel_case(name: &str) -> bool {
    let name = name.trim_matches('_');
    let Some(first) = name.chars().next() else {
        return true;
    };
    let is_around = |(a, b)| match (a, b) {
        ('_', '_') => true,
        ('_', c) | (c, '_') => has_case(c),
        _ => false,
    };
    !(first.is_lowercase() && has_case(first))
        && !name.chars().zip(name.chars().skip(1)).any(is_around)
}

fn camel_case(name: &str) -> String {
    let mut out = String::new();
    for part in name
        .trim_matches('_')
        .split('_')
        .filter(|part| !part.is_empty())
    {
        let mut chars = part.chars();
        let first = chars.next().unwrap_or_default();
        // `a1_2` isn't `a12`.
        if out.ends_with(|c| !has_case(c)) && !has_case(first) {
            out.push('_');
        }
        out.extend(first.to_uppercase());
        let mut was_lower = true;
        let mut was_first = true;
        for c in chars {
            match c.is_uppercase() && was_lower && !was_first {
                true => out.push(c),
                false => out.extend(c.to_lowercase()),
            }
            was_lower = c.is_lowercase();
            was_first = false;
        }
    }
    out
}

fn is_snake_case(name: &str) -> bool {
    let name = name.trim_start_matches('\'').trim_matches('_');
    !name.contains("__") && name.chars().all(|c| c.to_lowercase().eq([c]))
}

pub fn snake_case(name: &str) -> String {
    let rest = name.trim_start_matches('_');
    let mut words = vec![String::new(); name.len() - rest.len()];
    for part in rest.split('_').filter(|part| !part.is_empty()) {
        let mut word = String::new();
        let mut was_upper = false;
        for c in part.chars() {
            if !word.is_empty() && word != "'" && c.is_uppercase() && !was_upper {
                words.push(word.to_lowercase());
                word.clear();
            }
            was_upper = c.is_uppercase();
            word.push(c);
        }
        words.push(word.to_lowercase());
    }
    words.join("_")
}

fn upper_case(name: &str) -> Option<String> {
    let is_wrong = !name.chars().all(|c| c.to_uppercase().eq([c]));
    is_wrong.then(|| snake_case(name).to_uppercase())
}

fn finding(lint: LintId, sort: &str, name: Ident, case: &str, better: String) -> Finding {
    let found = Finding::new(
        lint,
        name.span,
        format!("{sort} `{}` should have {case} name", name.as_str()),
    );
    if better == name.as_str()
        || better.is_empty()
        || better.starts_with(|c: char| c.is_ascii_digit())
    {
        return found.label("should have another name");
    }
    // Its uses have to change as well.
    found.suggest(
        format!(
            "convert the identifier to {}",
            case.trim_start_matches("a ").trim_start_matches("an ")
        ),
        name.span,
        better,
        Applicability::Maybe,
    )
}

fn check_camel(cx: &mut EarlyCx<'_>, sort: &str, name: Ident) {
    if cx.is_on(NON_CAMEL_CASE_TYPES) && !is_camel_case(name.as_str()) {
        cx.emit(finding(
            NON_CAMEL_CASE_TYPES,
            sort,
            name,
            "an upper camel case",
            camel_case(name.as_str()),
        ));
    }
}

fn snake(sort: &str, name: Ident) -> Option<Finding> {
    let is_wrong = !is_snake_case(name.as_str());
    is_wrong.then(|| {
        finding(
            NON_SNAKE_CASE,
            sort,
            name,
            "a snake case",
            snake_case(name.as_str()),
        )
    })
}

fn check_snake(cx: &mut EarlyCx<'_>, sort: &str, name: Ident) {
    if let Some(finding) = snake(sort, name) {
        cx.emit(finding);
    }
}

fn check_upper(cx: &mut EarlyCx<'_>, sort: &str, name: Ident) {
    if let Some(better) = upper_case(name.as_str()) {
        cx.emit(finding(
            NON_UPPER_CASE_GLOBALS,
            sort,
            name,
            "an upper case",
            better,
        ));
    }
}

fn has_repr_c(attributes: &[Attribute]) -> bool {
    let is_repr = |attribute: &&Attribute| attrs::path(attribute).as_deref() == Some("repr");
    (attributes.iter().filter(is_repr))
        .any(|attribute| attrs::list(attribute).iter().any(|meta| meta.path == "C"))
}

fn is_no_mangle(attributes: &[Attribute]) -> bool {
    attributes.iter().any(|attribute| match &attribute.kind {
        AttrKind::Normal(_) => match attrs::path(attribute).as_deref() {
            Some("no_mangle") => true,
            Some("unsafe") => attrs::list(attribute)
                .iter()
                .any(|meta| meta.path == "no_mangle"),
            _ => false,
        },
        AttrKind::DocComment(..) => false,
    })
}

pub fn item(cx: &mut EarlyCx<'_>, item: &Item) {
    let name = item.ident;
    let is_type = matches!(
        item.kind,
        ItemKind::TyAlias(_) | ItemKind::Enum(..) | ItemKind::Struct(..) | ItemKind::Union(..)
    );
    if is_type && !has_repr_c(&item.attrs) {
        check_camel(cx, "type", name);
    }
    match &item.kind {
        ItemKind::Trait(_) => check_camel(cx, "trait", name),
        ItemKind::TraitAlias(..) => check_camel(cx, "trait alias", name),
        ItemKind::Mod(..) => check_snake(cx, "module", name),
        ItemKind::Static(_) if !is_no_mangle(&item.attrs) => {
            check_upper(cx, "static variable", name)
        }
        ItemKind::Const(_) => check_upper(cx, "constant", name),
        ItemKind::Fn(f) => {
            let is_foreign = !matches!(f.sig.header.ext, Extern::None);
            if !is_foreign || !is_no_mangle(&item.attrs) {
                check_snake(cx, "function", name);
            }
        }
        _ => {}
    }
}

pub fn variant(cx: &mut EarlyCx<'_>, variant: &Variant) {
    check_camel(cx, "variant", variant.ident);
}

pub fn field(cx: &mut EarlyCx<'_>, field: &FieldDef) {
    if let Some(name) = field.ident {
        check_snake(cx, "structure field", name);
    }
}

pub fn assoc_item(cx: &mut EarlyCx<'_>, item: &AssocItem, place: FnPlace) {
    if let FnPlace::Impl { of_trait: true } = place {
        return;
    }
    let is_trait = place == FnPlace::Trait;
    match &item.kind {
        AssocItemKind::Const(_) => check_upper(cx, "associated constant", item.ident),
        AssocItemKind::Type(_) => check_camel(cx, "associated type", item.ident),
        AssocItemKind::Fn(f) => {
            let is_foreign = !matches!(f.sig.header.ext, Extern::None);
            if is_trait || !is_foreign || !is_no_mangle(&item.attrs) {
                check_snake(
                    cx,
                    if is_trait { "trait method" } else { "method" },
                    item.ident,
                );
            }
        }
        AssocItemKind::MacCall(_) => {}
    }
}

pub fn generics(cx: &mut EarlyCx<'_>, generics: &Generics) {
    for param in &generics.params {
        match &param.kind {
            GenericParamKind::Lifetime => check_snake(cx, "lifetime", param.ident),
            GenericParamKind::Type { .. } => check_camel(cx, "type parameter", param.ident),
            GenericParamKind::Const { .. } => check_upper(cx, "const parameter", param.ident),
        }
    }
}

/// The names of parameters where there's no body.
pub fn params(cx: &mut EarlyCx<'_>, decl: &FnDecl) {
    for param in &decl.inputs {
        if let ast::PatKind::Ident(_, name, None) = &param.pat.kind {
            check_snake(cx, "variable", *name);
        }
    }
}

pub fn variables(cx: &BodyCx<'_>) {
    if !cx.wants(NON_SNAKE_CASE) {
        return;
    }
    for (index, local) in cx.body.locals.iter().enumerate() {
        let Some(finding) = snake("variable", local.name) else {
            continue;
        };
        let is_field = cx.body.pats.iter().any(|around| match &around.kind {
            PatKind::Struct { fields, .. } => fields.iter().any(|field| {
                cx.pat_local(field.pat) == Some(LocalId(index as u32))
                    && field.name.span.hi == cx.pat_span(field.pat).hi
            }),
            _ => false,
        });
        if !is_field {
            cx.lint_pat(local.pat, finding);
        }
    }
}

pub fn constant_pattern(cx: &BodyCx<'_>, p: PatId) {
    if let PatKind::Path(QPath::Resolved(None, path)) = cx.pat(p)
        && let Res::Def(DefKind::Const, _) = path.res
        && let [segment] = path.segments.as_slice()
        && let Some(better) = upper_case(segment.ident.as_str())
    {
        cx.lint_pat(
            p,
            finding(
                NON_UPPER_CASE_GLOBALS,
                "constant in pattern",
                segment.ident,
                "an upper case",
                better,
            ),
        );
    }
}
