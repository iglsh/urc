use urc_mir::layout::LayoutCx;
use urc_span::session::{Options, Session};
use urc_ty::{Ty, TyCtxt};

#[test]
fn recent_layouts_are_isolated_between_targets_and_parallel_contexts() {
    let root = std::env::temp_dir().join(format!("urc-layout-cache-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let input = root.join("input.rs");
    std::fs::write(&input, "#![no_core]\n").unwrap();
    let session = Session::new(Options::default());
    let resolver = urc_resolve::resolve_crate(&session, "layout_test", &input, None);
    let hir = urc_hir::lower_crate(&resolver, None);
    assert!(!session.dcx.has_errors());
    let narrow = TyCtxt::new(&hir, &session.dcx, 32);
    let wide = TyCtxt::new(&hir, &session.dcx, 64);
    // Reusing stack slots for successive contexts must not reuse old answers.
    for _ in 0..10 {
        for (tcx, bytes) in [(&narrow, 4), (&wide, 8)] {
            let layout = LayoutCx::new(tcx);
            rayon::scope(|scope| {
                for _ in 0..8 {
                    let layout = &layout;
                    scope.spawn(move |_| {
                        for _ in 0..1000 {
                            assert_eq!(layout.layout_of(Ty::USIZE).unwrap().size, bytes);
                            assert_eq!(layout.layout_of(Ty::U8).unwrap().size, 1);
                        }
                    });
                }
            });
        }
    }
    std::fs::remove_dir_all(root).unwrap();
}
