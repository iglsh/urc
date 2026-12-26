//! The directory a crate's relative paths are about, while its source is expanded.
use crate::{CrateNum, Resolver};
use std::path::PathBuf;
use std::sync::{Mutex, PoisonError};

/// The process's current directory, if it's known: asking the system takes longer than
/// expanding most macros.
static CURRENT: Mutex<Option<PathBuf>> = Mutex::new(None);

fn known() -> std::sync::MutexGuard<'static, Option<PathBuf>> {
    CURRENT.lock().unwrap_or_else(PoisonError::into_inner)
}

/// To be called when something else may have changed the current directory.
pub fn forget_current_directory() {
    *known() = None;
}

fn current() -> std::io::Result<PathBuf> {
    let mut known = known();
    if known.is_none() {
        *known = Some(std::env::current_dir()?);
    }
    Ok(known.clone().unwrap())
}

fn change(directory: PathBuf) -> std::io::Result<()> {
    let mut known = known();
    *known = None;
    std::env::set_current_dir(&directory)?;
    *known = Some(directory);
    Ok(())
}

/// Resolution and expansion are sequential between joined module-prefetch
/// scopes. A workspace pass preserves each producer's original cwd for relative
/// modules, file!(), includes and procedural macro requests; HIR checking starts
/// only after all these guards have been dropped.
pub(crate) struct SourceDirectory {
    previous: Option<PathBuf>,
}

impl Drop for SourceDirectory {
    fn drop(&mut self) {
        if let Some(previous) = self.previous.take() {
            let _ = change(previous);
        }
    }
}

impl Resolver<'_> {
    pub(crate) fn enter_source_directory(&self, krate: CrateNum) -> SourceDirectory {
        let mut guard = SourceDirectory { previous: None };
        let Some(context) = self.source_contexts.get(&krate) else {
            return guard;
        };
        let error = match current() {
            Ok(previous) if previous != context.directory => {
                match change(context.directory.clone()) {
                    Ok(()) => {
                        guard.previous = Some(previous);
                        return guard;
                    }
                    Err(error) => format!(
                        "cannot enter source directory `{}`: {error}",
                        context.directory.display()
                    ),
                }
            }
            Ok(_) => return guard,
            Err(error) => format!("cannot read source directory: {error}"),
        };
        self.sess.dcx.emit(urc_span::Diag::error(error));
        guard
    }
}
