//! Whether references live as long as the function says of them.
//!
//! For its body, the lifetimes of a function are any: one outlives another only if the function
//! says so. A value of one lifetime that gets to where another is needed is an error then.

use super::regions::{BodyRegions, CauseKind, Edge};
use super::{At, Checker};
use crate::mir::*;
use urc_hir::{DefId, ItemKind};
use urc_span::Diag;
use urc_ty::regions::{Region, STATIC};

impl Checker<'_, '_> {
    pub(super) fn check_lifetimes(&mut self, regions: &BodyRegions) {
        let MirSource::Item(def) = self.c.body.source else {
            return;
        };
        let diags = self.find_too_short(def, regions);
        self.diags.extend(diags);
        self.check_parameters(regions);
    }

    fn find_too_short(&self, def: DefId, regions: &BodyRegions) -> Vec<Diag> {
        let all = &regions.universal;
        if all.len() < 2 {
            return Vec::new();
        }
        let ways: Vec<_> = (all.iter())
            .map(|&(region, _)| match region {
                STATIC => Default::default(),
                _ => regions.paths(region),
            })
            .collect();
        let mut diags = Vec::new();
        for (index, &(longer, _)) in all.iter().enumerate().skip(1) {
            let reached = (0..all.len()).filter(|&i| ways[index].contains_key(&all[i].0));
            // One of those that have to be the same stands for all of them.
            let same = |other: usize| other == 0 || ways[other].contains_key(&longer);
            let first = reached.clone().find(|&other| other < index && same(other));
            let mut candidates: Vec<usize> = match first {
                Some(first) => vec![first],
                None => reached.collect(),
            };
            candidates.retain(|&other| !is_known(&regions.known, longer, all[other].0));
            if let Some(&other) = candidates.first() {
                let path = BodyRegions::path(&ways[index], all[other].0);
                diags.push(self.too_short(def, regions, index, other, &path));
            }
        }
        // Those that are too short are enough to say.
        let captures = diags.is_empty().then_some(&regions.hidden);
        for hidden in captures.into_iter().flatten() {
            let escapes = (0..all.len()).skip(1).find_map(|index| {
                let fits = |&of: &u32| is_known(&regions.known, all[index].0, of);
                let part = (hidden.parts.iter()).find(|&part| ways[index].contains_key(part))?;
                let mut can_be = hidden.captured.iter().chain([&STATIC]);
                (!can_be.any(fits)).then_some((index, *part))
            });
            if let Some((index, part)) = escapes {
                let path = BodyRegions::path(&ways[index], part);
                diags.push(self.not_captured(all[index].1, &path));
            }
        }
        diags
    }

    /// Whether the type parameters live as long as they have to.
    fn check_parameters(&mut self, regions: &BodyRegions) {
        let mut seen: Vec<(u32, u32)> = Vec::new();
        let mut diags = Vec::new();
        for param in &regions.params {
            if regions.unclear_params.contains(&param.index) {
                continue;
            }
            let ways = match param.shorter {
                STATIC => Default::default(),
                shorter => regions.paths(shorter),
            };
            for &(shorter, region) in &regions.universal {
                if param.shorter != shorter && !ways.contains_key(&shorter) {
                    continue;
                }
                let mut known = regions.known_params.iter();
                if known.any(|&(index, than)| {
                    index == param.index
                        && (than == STATIC || is_known(&regions.known, than, shorter))
                }) || seen.contains(&(param.index, shorter))
                {
                    continue;
                }
                seen.push((param.index, shorter));
                let (code, valid_for) = match region {
                    Region::Static => ("E0310", "for `'static`".to_string()),
                    Region::Param(_, name) => ("E0309", format!("for `{}`", name.as_str())),
                    _ => ("E0311", "for a lifetime without a name".to_string()),
                };
                let message = format!(
                    "the parameter type `{}` may not live long enough",
                    param.name.as_str()
                );
                let label = format!("it has to be valid {valid_for} here");
                let span = self.whole_span(param.at);
                // A lifetime that's too short there is enough to say.
                if (self.diags.iter())
                    .any(|diag| diag.labels.iter().any(|label| label.span == span))
                {
                    break;
                }
                diags.push(Diag::error(message).code(code).span(span, label));
                break;
            }
        }
        self.diags.extend(diags);
    }

    /// The error for a lifetime that's in what the function returns without its type saying so.
    fn not_captured(&self, region: Region, path: &[Edge]) -> Diag {
        let mut path = path.iter().rev();
        let at = path
            .clone()
            .find(|edge| edge.cause.kind == CauseKind::Return)
            .or(path.next())
            .map_or(At { block: 0, index: 0 }, |edge| edge.cause.at);
        let label = match region {
            Region::Param(_, name) => format!("this has the lifetime `{}`", name.as_str()),
            _ => "this has a lifetime without a name".to_string(),
        };
        Diag::error("hidden type of an `impl Trait` captures a lifetime that its bounds don't have")
            .code("E0700")
            .span(self.whole_span(at), label)
    }

    /// The error for a lifetime that has to outlive another and may not.
    fn too_short(
        &self,
        def: DefId,
        regions: &BodyRegions,
        longer: usize,
        shorter: usize,
        path: &[Edge],
    ) -> Diag {
        // The last step of those that say the most.
        let interest = |edge: &Edge| match edge.cause.kind {
            CauseKind::Cast | CauseKind::Assignment | CauseKind::Written => CauseKind::Argument,
            kind => kind,
        };
        let blamed = path.iter().rev().min_by_key(|edge| interest(edge));
        let cause = blamed.unwrap().cause;
        let span = self.whole_span(cause.at);
        let (long, short) = (regions.universal[longer].1, regions.universal[shorter].1);
        if let Some(name) = self.unnamed_parameter(def, regions, long, short) {
            let Region::Param(_, lifetime) = short else {
                unreachable!()
            };
            return Diag::error(format!("explicit lifetime required in the type of {name}"))
                .code("E0621")
                .span(span, format!("lifetime `{}` required", lifetime.as_str()));
        }
        let name = |region: Region, number: &str| match region {
            Region::Param(_, name) => name.as_str().to_string(),
            Region::Static => "'static".to_string(),
            _ => number.to_string(),
        };
        let (long_name, short_name) = (name(long, "'1"), name(short, "'2"));
        let what = match cause.kind {
            CauseKind::Return => "returning this value",
            CauseKind::Argument | CauseKind::Bound => "argument",
            CauseKind::Cast => "coercion",
            CauseKind::Assignment => "assignment",
            CauseKind::Written => "type annotation",
            _ => "this",
        };
        let label = format!("{what} requires that `{long_name}` must outlive `{short_name}`");
        if cause.kind == CauseKind::Argument
            && short == Region::Static
            && parameter_with(regions, long).is_some()
        {
            return Diag::error("borrowed data escapes outside of function")
                .code("E0521")
                .span(span, label);
        }
        Diag::error("lifetime may not live long enough").span(span, label)
    }

    /// The parameter that has the lifetime `anonymous`, which has no name, if `named` is one it
    /// can be given.
    fn unnamed_parameter(
        &self,
        def: DefId,
        regions: &BodyRegions,
        anonymous: Region,
        named: Region,
    ) -> Option<String> {
        let (Region::Fresh(owner, _), Region::Param(..)) = (anonymous, named) else {
            return None;
        };
        let container = self.tcx.assoc_container(def);
        if owner != def || container.is_some_and(|imp| self.tcx.impl_trait_ref(imp).is_some()) {
            return None;
        }
        let index = parameter_with(regions, anonymous)?;
        let has_self = matches!(self.tcx.hir.get_item(def).map(|item| &item.kind),
            Some(ItemKind::Fn(item)) if item.sig.has_self);
        if index == 0 && has_self {
            return None;
        }
        let variable = self.variable(Local(index as u32 + 1));
        Some(match variable {
            Some(variable) => format!("`{}`", variable.name.name.as_str()),
            None => format!("parameter {}", index + 1),
        })
    }
}

/// The first parameter with a lifetime in its type.
fn parameter_with(regions: &BodyRegions, region: Region) -> Option<usize> {
    let mut inputs = regions.signature.as_ref()?.inputs.iter();
    inputs.position(|input| input.regions.contains(&region))
}

/// Whether `longer: shorter` follows from what is known.
fn is_known(known: &[(u32, u32)], longer: u32, shorter: u32) -> bool {
    let mut seen = vec![longer];
    let mut next = 0;
    while next < seen.len() {
        let from = seen[next];
        if from == shorter {
            return true;
        }
        for &(_, to) in known.iter().filter(|&&(longer, _)| longer == from) {
            // All that `'static` outlives, this does too.
            if to == STATIC {
                return true;
            }
            if !seen.contains(&to) {
                seen.push(to);
            }
        }
        next += 1;
    }
    false
}
