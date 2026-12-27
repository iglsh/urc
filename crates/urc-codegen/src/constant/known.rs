//! Constants evaluated before, for whoever needs them next: another thread that checks
//! constants, or code generation.
//!
//! The memory constants refer to has names that mean something to one [`CodegenCx`] only. What
//! is known of a constant is thus kept without them, and only if it's complete in itself: made
//! of bytes, strings and other constants, but no functions or statics.

use super::*;
use urc_span::sync::Mutex;

type Key = (BodyId, ExprId, Args, Ty);

#[derive(Default)]
pub(crate) struct KnownConstants(Mutex<FxHashMap<Key, Arc<Known>>>);

pub(crate) struct Known {
    /// Its relocations are those that `targets` are for.
    image: Image,
    targets: Vec<Target>,
}

#[derive(Clone)]
enum Target {
    Bytes(Arc<[u8]>),
    Constant(Arc<Known>),
}

/// What one [`CodegenCx`] took from there and gave to it.
#[derive(Default)]
pub(crate) struct Exchange {
    given: FxHashMap<Name, Option<Target>>,
    /// By the address of what's known, which stays while the context does.
    taken: FxHashMap<usize, Name>,
}

impl CodegenCx<'_, '_> {
    /// The value of a constant that was evaluated by another context.
    pub(super) fn known_constant(&self, key: Key) -> Option<Image> {
        let known = self.known.as_ref()?.0.lock().unwrap().get(&key).cloned()?;
        Some(self.take(&known))
    }

    /// Lets other contexts have the value of a constant.
    pub(super) fn share_constant(&self, key: Key, value: &Image) {
        if let Some(constants) = &self.known
            && let Some(known) = self.give(value, 0)
        {
            constants.0.lock().unwrap().insert(key, Arc::new(known));
        }
    }

    fn take(&self, known: &Arc<Known>) -> Image {
        let mut image = known.image.clone();
        for (reloc, target) in image.relocs.iter_mut().zip(&known.targets) {
            reloc.symbol = match target {
                Target::Bytes(bytes) => self.rodata_symbol(bytes),
                Target::Constant(known) => {
                    let address = Arc::as_ptr(known) as usize;
                    let taken = self.exchange.lock().unwrap().taken.get(&address).copied();
                    taken.unwrap_or_else(|| {
                        let value = self.take(known);
                        let name = self.intern_const_image(value);
                        self.exchange.lock().unwrap().taken.insert(address, name);
                        name
                    })
                }
            };
        }
        image
    }

    fn give(&self, value: &Image, depth: usize) -> Option<Known> {
        if depth > 32 {
            return None;
        }
        let targets = value.relocs.iter().map(|reloc| {
            let given = self
                .exchange
                .lock()
                .unwrap()
                .given
                .get(&reloc.symbol)
                .cloned();
            given.unwrap_or_else(|| {
                let target = self.target(reloc.symbol, depth);
                let mut exchange = self.exchange.lock().unwrap();
                exchange.given.insert(reloc.symbol, target.clone());
                target
            })
        });
        Some(Known {
            targets: targets.collect::<Option<_>>()?,
            image: value.clone(),
        })
    }

    fn target(&self, symbol: Name, depth: usize) -> Option<Target> {
        if let Some(bytes) = self.rodata.lock().unwrap().get(symbol) {
            return Some(Target::Bytes(bytes.into()));
        }
        let value = {
            let pool = self.constants.lock().unwrap();
            if pool.mutable_locals.contains(&symbol) {
                return None;
            }
            pool.entries[*pool.allocation_indices.get(&symbol)?]
                .1
                .clone()
        };
        Some(Target::Constant(Arc::new(self.give(&value, depth + 1)?)))
    }
}
