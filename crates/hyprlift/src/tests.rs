use super::*;
use urc_hir::{DefId, Mutability};
use urc_span::Span;
use urc_ty::Ty;

fn block(stmts: Vec<StatementKind>, kind: TerminatorKind) -> BasicBlockData {
    BasicBlockData {
        scope: Scope::default(),
        stmts: stmts
            .into_iter()
            .map(|kind| Statement {
                kind,
                span: Span::DUMMY,
            })
            .collect(),
        terminator: Some(Terminator {
            kind,
            span: Span::DUMMY,
        }),
    }
}

fn body(blocks: Vec<BasicBlockData>) -> Body {
    Body {
        source: MirSource::Item(DefId(0)),
        locals: (0..4)
            .map(|_| LocalDecl {
                ty: Ty::BOOL,
                mutable: true,
                name: None,
                span: Span::DUMMY,
            })
            .collect(),
        arg_count: 0,
        blocks,
        span: Span::DUMMY,
        c_variadic: false,
        unwind: None,
        required: Vec::new(),
        drop_order: Vec::new(),
    }
}

fn set(local: u32, value: u128) -> StatementKind {
    StatementKind::Assign(
        Place::local(Local(local)),
        Rvalue::Use(Operand::constant(Ty::BOOL, ConstValue::Scalar(value))),
    )
}

fn switch(discr: Operand) -> TerminatorKind {
    TerminatorKind::SwitchInt {
        discr,
        targets: vec![(1, BasicBlock(1))],
        otherwise: BasicBlock(2),
    }
}

fn read(local: u32) -> Operand {
    Operand::Copy(Place::local(Local(local)))
}

#[test]
fn release_folds_local_branch_and_prunes_only_dead_path() {
    let mut b = body(vec![
        block(vec![set(1, 1)], switch(read(1))),
        block(vec![], TerminatorKind::Return),
        block(vec![], TerminatorKind::Unreachable),
    ]);
    let stats = optimize(&mut b, true);
    assert_eq!(stats.branches_folded, 1);
    assert_eq!(stats.blocks_after, 2);
    assert!(matches!(
        b.blocks[0].terminator.as_ref().unwrap().kind,
        TerminatorKind::Goto(BasicBlock(1))
    ));
}

#[test]
fn debug_keeps_variable_switches() {
    let mut b = body(vec![
        block(vec![set(1, 1)], switch(read(1))),
        block(vec![], TerminatorKind::Return),
        block(vec![], TerminatorKind::Unreachable),
    ]);
    assert_eq!(optimize(&mut b, false).branches_folded, 0);
    assert_eq!(b.blocks.len(), 3);
}

#[test]
fn aliases_prevent_constant_substitution() {
    for reference in [false, true] {
        let place = Place::local(Local(1));
        let address = if reference {
            Rvalue::Ref(Mutability::Mut, place)
        } else {
            Rvalue::RawPtr(Mutability::Mut, place)
        };
        let mut b = body(vec![
            block(
                vec![
                    set(1, 1),
                    StatementKind::Assign(Place::local(Local(2)), address),
                    StatementKind::Assign(
                        Place::local(Local(2)).deref(),
                        Rvalue::Use(Operand::constant(Ty::BOOL, ConstValue::Scalar(0))),
                    ),
                ],
                switch(read(1)),
            ),
            block(vec![], TerminatorKind::Return),
            block(vec![], TerminatorKind::Unreachable),
        ]);
        assert_eq!(optimize(&mut b, true).branches_folded, 0);
    }
}

#[test]
fn facts_do_not_cross_call_or_join_boundaries() {
    let mut b = body(vec![
        block(
            vec![set(1, 1)],
            TerminatorKind::Call {
                func: Operand::unit(),
                args: vec![],
                destination: Place::ret(),
                target: Some(BasicBlock(1)),
            },
        ),
        block(
            vec![],
            TerminatorKind::SwitchInt {
                discr: read(1),
                targets: vec![(1, BasicBlock(2))],
                otherwise: BasicBlock(3),
            },
        ),
        block(vec![], TerminatorKind::Return),
        block(vec![], TerminatorKind::Unreachable),
    ]);
    assert_eq!(optimize(&mut b, true).branches_folded, 0);
    assert!(matches!(
        b.blocks[0].terminator.as_ref().unwrap().kind,
        TerminatorKind::Call { .. }
    ));
}

#[test]
fn storage_and_reassignment_kill_facts() {
    for kill in [
        StatementKind::StorageDead(Local(1)),
        StatementKind::Assign(Place::local(Local(1)), Rvalue::Use(read(3))),
    ] {
        let mut b = body(vec![
            block(vec![set(1, 1), kill], switch(read(1))),
            block(vec![], TerminatorKind::Return),
            block(vec![], TerminatorKind::Unreachable),
        ]);
        assert_eq!(optimize(&mut b, true).branches_folded, 0);
    }
}

#[test]
fn moves_remain_explicit() {
    let mut b = body(vec![block(
        vec![
            set(1, 1),
            StatementKind::Assign(
                Place::ret(),
                Rvalue::Use(Operand::Move(Place::local(Local(1)))),
            ),
        ],
        TerminatorKind::Return,
    )]);
    optimize(&mut b, true);
    assert!(matches!(
        b.blocks[0].stmts[1].kind,
        StatementKind::Assign(_, Rvalue::Use(Operand::Move(_)))
    ));
}

#[test]
fn assertions_and_drops_survive_and_targets_are_remapped() {
    let mut b = body(vec![
        block(
            vec![],
            TerminatorKind::Assert {
                cond: Operand::constant(Ty::BOOL, ConstValue::Scalar(0)),
                expected: true,
                msg: AssertKind::DivisionByZero,
                target: BasicBlock(2),
            },
        ),
        block(vec![], TerminatorKind::Return), // unreachable
        block(
            vec![],
            TerminatorKind::Drop {
                place: Place::local(Local(1)),
                target: BasicBlock(3),
                shallow: false,
            },
        ),
        block(vec![], TerminatorKind::Return),
    ]);
    optimize(&mut b, true);
    assert_eq!(b.blocks.len(), 3);
    assert!(matches!(
        b.blocks[0].terminator.as_ref().unwrap().kind,
        TerminatorKind::Assert {
            target: BasicBlock(1),
            ..
        }
    ));
    assert!(matches!(
        b.blocks[1].terminator.as_ref().unwrap().kind,
        TerminatorKind::Drop {
            target: BasicBlock(2),
            shallow: false,
            ..
        }
    ));
}

#[test]
fn empty_jump_cycles_stay_infinite_loops() {
    let mut b = body(vec![
        block(vec![], TerminatorKind::Goto(BasicBlock(1))),
        block(vec![], TerminatorKind::Goto(BasicBlock(2))),
        block(vec![], TerminatorKind::Goto(BasicBlock(1))),
    ]);
    optimize(&mut b, true);
    assert_eq!(b.blocks.len(), 2);
    assert!(matches!(
        b.blocks[1].terminator.as_ref().unwrap().kind,
        TerminatorKind::Goto(BasicBlock(1))
    ));
}

#[test]
fn long_jump_chains_have_no_recursion_or_pass_iteration_limit() {
    let mut blocks: Vec<_> = (1..20_000)
        .map(|next| block(vec![], TerminatorKind::Goto(BasicBlock(next))))
        .collect();
    blocks.push(block(vec![], TerminatorKind::Return));
    let mut b = body(blocks);
    let stats = optimize(&mut b, true);
    assert_eq!(stats.blocks_after, 2);
    assert_eq!(stats.threaded_edges, 19_998);
}

#[test]
fn assembly_destination_is_relocated_without_touching_operands() {
    let mut b = body(vec![
        block(
            vec![],
            TerminatorKind::InlineAsm {
                asm: std::sync::Arc::new(urc_mir::mir::InlineAsm {
                    kind: urc_hir::AsmMacro::Asm,
                    template: Vec::new(),
                    options: urc_hir::AsmOptions::default(),
                    clobber_abis: Vec::new(),
                }),
                operands: vec![urc_mir::mir::AsmOperand::Const(read(1))],
                destination: Some(BasicBlock(2)),
                labels: Vec::new(),
            },
        ),
        block(vec![], TerminatorKind::Unreachable),
        block(vec![], TerminatorKind::Return),
    ]);
    optimize(&mut b, true);
    assert_eq!(b.blocks.len(), 2);
    assert!(matches!(
        b.blocks[0].terminator.as_ref().unwrap().kind,
        TerminatorKind::InlineAsm {
            destination: Some(BasicBlock(1)),
            ..
        }
    ));
}

#[test]
fn private_cleanup_flags_cross_calls_without_removing_live_destructors() {
    for live in [0, 1] {
        let mut b = body(vec![
            block(
                vec![set(1, live)],
                TerminatorKind::Call {
                    func: Operand::unit(),
                    args: vec![],
                    destination: Place::ret(),
                    target: Some(BasicBlock(1)),
                },
            ),
            block(
                vec![],
                TerminatorKind::SwitchInt {
                    discr: read(1),
                    targets: vec![(1, BasicBlock(2))],
                    otherwise: BasicBlock(3),
                },
            ),
            block(
                vec![],
                TerminatorKind::Drop {
                    place: Place::local(Local(2)),
                    target: BasicBlock(3),
                    shallow: false,
                },
            ),
            block(vec![], TerminatorKind::Return),
        ]);
        let stats = optimize_with_drop_flags(&mut b, false, &[Local(1)]);
        assert_eq!(stats.branches_folded, 1);
        assert_eq!(
            b.blocks
                .iter()
                .filter(|block| matches!(
                    block.terminator.as_ref().unwrap().kind,
                    TerminatorKind::Drop { .. }
                ))
                .count(),
            live as usize
        );
    }
}

#[test]
fn private_cleanup_flags_merge_loop_backedges() {
    let mut b = body(vec![
        block(vec![set(1, 0)], TerminatorKind::Goto(BasicBlock(1))),
        block(
            vec![],
            TerminatorKind::SwitchInt {
                discr: read(1),
                targets: vec![(1, BasicBlock(3))],
                otherwise: BasicBlock(2),
            },
        ),
        block(vec![set(1, 1)], TerminatorKind::Goto(BasicBlock(1))),
        block(
            vec![],
            TerminatorKind::Drop {
                place: Place::local(Local(2)),
                target: BasicBlock(4),
                shallow: false,
            },
        ),
        block(vec![], TerminatorKind::Return),
    ]);
    let stats = optimize_with_drop_flags(&mut b, false, &[Local(1)]);
    assert_eq!(stats.branches_folded, 0);
    assert!(b.blocks.iter().any(|block| matches!(
        block.terminator.as_ref().unwrap().kind,
        TerminatorKind::SwitchInt { .. }
    )));
    assert!(b.blocks.iter().any(|block| matches!(
        block.terminator.as_ref().unwrap().kind,
        TerminatorKind::Drop { .. }
    )));
}
