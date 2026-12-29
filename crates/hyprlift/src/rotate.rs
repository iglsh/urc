//! Loops that end with their condition, instead of a jump to it.
//!
//! The way in still tests at the top. This is for bodies that are about to become code: it
//! copies blocks, which hides from other passes that a local is written once.

use urc_mir::mir::*;
use urc_mir::visit::{self, PlaceUse};
use urc_span::FxHashMap;

/// The longest condition to copy, and how many ways back to it get a copy.
const MAX_STATEMENTS: usize = 6;
const MAX_COPIES: u32 = 2;

/// The body with rotated loops, if it has any that can be.
pub fn rotate_loops(body: &Body) -> Option<Body> {
    let mut copies = vec![0; body.blocks.len()];
    let mut found = Vec::new();
    for (index, block) in body.blocks.iter().enumerate() {
        let Some(TerminatorKind::Goto(head)) = block.terminator.as_ref().map(|end| &end.kind)
        else {
            continue;
        };
        let head = head.index();
        if head < index && is_condition(&body.blocks[head]) && copies[head] < MAX_COPIES {
            copies[head] += 1;
            found.push((index, head));
        }
    }
    if found.is_empty() {
        return None;
    }
    let mut mentions = vec![0u32; body.locals.len()];
    for block in &body.blocks {
        each_local(block, &mut |local| mentions[local.index()] += 1);
    }
    let mut out = body.clone();
    for (index, head) in found {
        let mut names = FxHashMap::default();
        for local in private(&body.blocks[head], &mentions, body.arg_count) {
            names.insert(local, Local(out.locals.len() as u32));
            out.locals.push(body.locals[local.index()].clone());
        }
        let mut rename = |place: &mut Place, _| {
            let new = |local: &mut Local| {
                if let Some(&name) = names.get(local) {
                    *local = name;
                }
            };
            new(&mut place.local);
            for element in &mut place.projection {
                if let PlaceElem::Index(local) = element {
                    new(local);
                }
            }
        };
        let BasicBlockData {
            mut stmts,
            mut terminator,
            ..
        } = body.blocks[head].clone();
        for statement in &mut stmts {
            visit::statement_places_mut(statement, &mut rename);
        }
        if let Some(terminator) = &mut terminator {
            visit::terminator_places_mut(&mut terminator.kind, &mut rename);
        }
        let block = &mut out.blocks[index];
        block.stmts.extend(stmts);
        block.terminator = terminator;
    }
    Some(out)
}

fn is_condition(block: &BasicBlockData) -> bool {
    block.stmts.len() <= MAX_STATEMENTS
        && matches!(
            block.terminator.as_ref().map(|end| &end.kind),
            Some(TerminatorKind::SwitchInt { targets, .. }) if targets.len() <= 2
        )
}

/// The locals that only this block names, and that it writes before it reads them.
fn private(block: &BasicBlockData, mentions: &[u32], args: usize) -> Vec<Local> {
    let mut here: FxHashMap<Local, u32> = FxHashMap::default();
    each_local(block, &mut |local| *here.entry(local).or_default() += 1);
    let mut seen = Vec::new();
    let mut out = Vec::new();
    for statement in &block.stmts {
        let mut written = None;
        let mut others = Vec::new();
        visit::statement_places(statement, &mut |place, usage| {
            if usage == PlaceUse::Write && place.is_local() {
                written = Some(place.local);
            } else {
                locals(place, &mut |local| others.push(local));
            }
        });
        seen.append(&mut others);
        if let Some(local) = written {
            if !seen.contains(&local)
                && local.index() > args
                && here[&local] == mentions[local.index()]
            {
                out.push(local);
            }
            seen.push(local);
        }
    }
    out
}

fn locals(place: &Place, f: &mut dyn FnMut(Local)) {
    f(place.local);
    for element in &place.projection {
        if let PlaceElem::Index(local) = element {
            f(*local);
        }
    }
}

fn each_local(block: &BasicBlockData, f: &mut dyn FnMut(Local)) {
    let mut each = |place: &Place, _| locals(place, f);
    for statement in &block.stmts {
        visit::statement_places(statement, &mut each);
    }
    if let Some(terminator) = &block.terminator {
        visit::terminator_places(&terminator.kind, &mut each);
    }
}
