//! The standard library as every stage of the compiler leaves it, for programs to be compiled
//! on top of.
use std::mem::ManuallyDrop;
use urc_codegen::CodegenCx;
use urc_mir::mono::{MonoCache, MonoCtxt};
use urc_resolve::Resolver;
use urc_span::DiagCtxt;
use urc_span::session::{EmitKind, Options, PanicStrategy, Session};
use urc_ty::{Answers, TyCtxt};

pub(crate) struct Base {
    pub resolver: Resolver<'static>,
    pub krate: urc_hir::Crate,
    pub compiled: Compiled,
}

/// A value that isn't dropped if it's mostly the standard library's: that takes longer than most
/// compilations, and the process is about to end.
pub(crate) struct Kept<T> {
    value: ManuallyDrop<T>,
    forget: bool,
}

impl<T> Kept<T> {
    pub fn new(value: T, forget: bool) -> Self {
        let value = ManuallyDrop::new(value);
        Kept { value, forget }
    }

    pub fn into_inner(self) -> T {
        let mut kept = ManuallyDrop::new(self);
        // SAFETY: `kept` is never dropped, so this is the only owner.
        unsafe { ManuallyDrop::take(&mut kept.value) }
    }
}

impl<T> Drop for Kept<T> {
    fn drop(&mut self) {
        if !self.forget {
            // SAFETY: nothing uses the value after this.
            unsafe { ManuallyDrop::drop(&mut self.value) };
        }
    }
}

impl<T> std::ops::Deref for Kept<T> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.value
    }
}

impl<T> std::ops::DerefMut for Kept<T> {
    fn deref_mut(&mut self) -> &mut T {
        &mut self.value
    }
}

/// What the stages after the HIR know.
#[derive(Default)]
pub(crate) struct Compiled {
    pub answers: Answers,
    pub mono: MonoCache,
    pub code: urc_codegen::Cache,
}

/// The options that make a difference for the standard library.
pub(crate) fn options(opts: &Options) -> Options {
    Options {
        sysroot: opts.sysroot.clone(),
        target: opts.target.clone(),
        debug_assertions: opts.debug_assertions,
        overflow_checks: opts.overflow_checks,
        panic: opts.panic,
        time_passes: opts.time_passes,
        // It was checked when it was made.
        cap_lints: Some("allow".to_owned()),
        // Functions are there with their bodies if they are for code.
        emit: vec![(EmitKind::Obj, None)],
        ..Options::default()
    }
}

/// What the image of a crate's dependencies depends on. Doing this again changes nothing.
pub(crate) fn dependencies(opts: &Options) -> Options {
    let externs = crate::dependencies::published(opts);
    let directories = externs
        .iter()
        .filter_map(|entry| entry.path.as_ref()?.parent());
    let mut search_paths: Vec<_> = directories
        .map(|directory| ("dependency".to_owned(), directory.to_owned()))
        .collect();
    search_paths.sort();
    search_paths.dedup();
    Options {
        externs,
        search_paths,
        opt_level: opts.opt_level.clone(),
        ..options(opts)
    }
}

fn report(sess: &Session) {
    if std::env::var_os("URC_DEBUG_PREBUILD").is_some() {
        for diag in sess.dcx.take() {
            eprint!("{}", urc_span::render_human(&diag, false));
        }
    }
}

impl Base {
    /// Compiles the standard library. `None` if there is none, or something about it isn't as
    /// expected: programs then get to see what.
    ///
    /// With `uses`, also the dependencies in `opts`, and of those the functions it names.
    /// `note` gets to see the dependencies' resolver.
    pub fn build(
        opts: &Options,
        uses: Option<&str>,
        note: impl FnOnce(&Resolver<'_>) -> bool,
    ) -> Option<Base> {
        if !urc_codegen::supports_target(&opts.target) {
            return None;
        }
        let mut sess = Session::new(options(opts));
        sess.dcx = DiagCtxt::buffered();
        // The resolver refers to its session until a crate goes on with it.
        let sess: &'static Session = Box::leak(Box::new(sess));
        let dependencies = uses.map(|_| {
            let mut sess = Session::new(dependencies(opts));
            sess.dcx = DiagCtxt::buffered();
            &*Box::leak(Box::new(sess))
        });
        let resolver = urc_resolve::resolve_sysroot(sess, dependencies);
        let sess = dependencies.unwrap_or(sess);
        if resolver.is_none() {
            report(sess);
        }
        let mut resolver = resolver?;
        if !note(&resolver) {
            return None;
        }
        let mut krate = urc_hir::lower_crate(&resolver, None);
        resolver.release_ast();
        let mut compiled = Compiled::build(sess, &krate, uses)?;
        if sess.dcx.has_errors() {
            report(sess);
            return None;
        }
        resolver.reserve_room();
        krate.reserve_room();
        compiled.answers.reserve_room();
        Some(Base {
            resolver,
            krate,
            compiled,
        })
    }
}

impl Compiled {
    fn build(sess: &Session, krate: &urc_hir::Crate, uses: Option<&str>) -> Option<Compiled> {
        let panic_abort = sess.opts.panic == PanicStrategy::Abort;
        let tcx = type_context(sess, krate, Answers::default());
        let mut mcx = MonoCtxt::new(&tcx, sess.opts.overflow_checks);
        mcx.panic_abort = panic_abort;
        mcx.ub_checks = sess.opts.debug_assertions;
        // As in Rust's own builds of it, whatever the options of the programs.
        let cx = CodegenCx::new(&tcx, &mcx, sess.target())
            .with_opt_level("3")
            .with_panic_abort(panic_abort);
        let mut code = cx.prebuild(&urc_mir::mono::library_roots(&tcx));
        if let Some(uses) = uses {
            // These are compiled like the crate that uses them.
            let roots = crate::dependencies::prepare(&mcx, &tcx, uses);
            let cx = CodegenCx::resume(code, &tcx, &mcx, sess.target())
                .with_opt_level(&sess.opts.opt_level)
                .with_panic_abort(panic_abort)
                .with_reuse(true);
            let out = urc_codegen::codegen(&cx, &roots, &[], None);
            if !out.errors.is_empty() {
                if std::env::var_os("URC_DEBUG_PREBUILD").is_some() {
                    eprintln!("{}", out.errors.join("\n"));
                }
                return None;
            }
            code = cx.into_cache()?;
        }
        let mono = mcx.into_small_cache();
        Some(Compiled {
            answers: tcx.into_answers(),
            mono,
            code,
        })
    }
}

pub(crate) fn type_context<'h>(
    sess: &'h Session,
    krate: &'h urc_hir::Crate,
    answers: Answers,
) -> TyCtxt<'h> {
    let pointer_width = sess.target().pointer_width;
    let mut tcx = TyCtxt::resume(answers, krate, &sess.dcx, pointer_width);
    tcx.is_nightly = crate::sysroot::is_nightly;
    tcx.native_c_layout = urc_codegen::supports_target(sess.target());
    tcx.overflow_checks = sess.opts.overflow_checks;
    tcx.validate = sess.opts.validates();
    tcx.validate_std =
        tcx.validate && std::env::var("URC_CHECK_ALL").is_ok_and(|what| what == "std");
    tcx.interpreter = Some(urc_codegen::const_interpreter(sess.target()));
    tcx.kept_types = Some(urc_codegen::kept_types);
    tcx
}
