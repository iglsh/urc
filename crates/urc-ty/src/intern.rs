//! A process-wide, thread-safe interner for any hashable value: equal values get the same
//! `u32`, and looking a value up by its id takes no lock.

use std::borrow::Borrow;
use std::cell::RefCell;
use std::hash::{BuildHasher, Hash};
use std::mem::MaybeUninit;
use std::sync::atomic::{AtomicPtr, AtomicU32, AtomicU64, Ordering};
use urc_span::sync::Mutex;

const SHARDS: usize = 64;
const FIRST_CHUNK_BITS: u32 = 10;
const CHUNKS: usize = 32 - FIRST_CHUNK_BITS as usize;
const RECENT: usize = 2048;

#[derive(Clone, Copy)]
struct Recent {
    interner: u64,
    hash: u64,
    index: u32,
}
thread_local! {
    // Repeated inference variables and argument lists are shared by many
    // bodies. Avoid contending on a shard just to recover an existing id.
    static RECENT_IDS: RefCell<[Recent; RECENT]> = const {
        RefCell::new([Recent { interner: 0, hash: 0, index: 0 }; RECENT])
    };
}

/// Append-only storage with stable addresses: chunk `k` holds `FIRST << k` entries.
pub struct AppendVec<T> {
    chunks: [AtomicPtr<MaybeUninit<T>>; CHUNKS],
    len: AtomicU32,
}

impl<T> AppendVec<T> {
    pub fn new() -> Self {
        AppendVec {
            chunks: std::array::from_fn(|_| AtomicPtr::new(std::ptr::null_mut())),
            len: AtomicU32::new(0),
        }
    }

    #[inline]
    fn locate(idx: u32) -> (usize, usize) {
        let x = idx as u64 + (1u64 << FIRST_CHUNK_BITS);
        let k = 63 - x.leading_zeros() - FIRST_CHUNK_BITS;
        (k as usize, (x - (1u64 << (k + FIRST_CHUNK_BITS))) as usize)
    }

    pub fn push(&self, v: T) -> u32 {
        let idx = self.len.fetch_add(1, Ordering::Relaxed);
        let (k, off) = Self::locate(idx);
        let mut chunk = self.chunks[k].load(Ordering::Acquire);
        if chunk.is_null() {
            let size = 1usize << (k as u32 + FIRST_CHUNK_BITS);
            let fresh = Box::into_raw(Box::<[T]>::new_uninit_slice(size)) as *mut MaybeUninit<T>;
            match self.chunks[k].compare_exchange(
                std::ptr::null_mut(),
                fresh,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => chunk = fresh,
                Err(existing) => {
                    // SAFETY: `fresh` came from `Box::into_raw` of `size` uninitialized slots
                    // and was never shared.
                    drop(unsafe { Box::from_raw(std::ptr::slice_from_raw_parts_mut(fresh, size)) });
                    chunk = existing;
                }
            }
        }
        // SAFETY: `idx` belongs to this call alone and lies within chunk `k`.
        unsafe { (*chunk.add(off)).write(v) };
        idx
    }

    /// The value at `idx`. Only ids returned by `push` may be passed.
    #[inline]
    pub fn get(&self, idx: u32) -> &T {
        let (k, off) = Self::locate(idx);
        let chunk = self.chunks[k].load(Ordering::Acquire);
        // SAFETY: an id exists only after `push` wrote its slot, and the thread holding it
        // synchronized with that write; slots are never moved or freed.
        unsafe { (*chunk.add(off)).assume_init_ref() }
    }

    pub fn len(&self) -> u32 {
        self.len.load(Ordering::Relaxed)
    }
}

impl<T> Default for AppendVec<T> {
    fn default() -> Self {
        Self::new()
    }
}

pub struct Interner<T> {
    identity: u64,
    shards: [Mutex<hashbrown::HashTable<u32>>; SHARDS],
    items: AppendVec<T>,
}

fn hash_of<T: Hash + ?Sized>(v: &T) -> u64 {
    rustc_hash::FxBuildHasher.hash_one(v)
}

impl<T: Hash + Eq> Interner<T> {
    pub fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        Interner {
            // Addresses can be reused when a non-global interner is dropped.
            // A unique identity keeps its old TLS entries from being reused.
            identity: NEXT.fetch_add(1, Ordering::Relaxed),
            shards: std::array::from_fn(|_| Mutex::new(hashbrown::HashTable::new())),
            items: AppendVec::new(),
        }
    }

    pub fn intern(&self, v: T) -> u32 {
        let hash = hash_of(&v);
        if let Some(index) = self.recent(hash)
            && *self.items.get(index) == v
        {
            return index;
        }
        let shard = &self.shards[(hash >> 52) as usize % SHARDS];
        let mut table = shard.lock().unwrap_or_else(|e| e.into_inner());
        let items = &self.items;
        if let Some(&idx) = table.find(hash, |&idx| *items.get(idx) == v) {
            self.remember(hash, idx);
            return idx;
        }
        let idx = items.push(v);
        table.insert_unique(hash, idx, |&idx| hash_of(items.get(idx)));
        self.remember(hash, idx);
        idx
    }

    /// Probe by a borrowed key; build owned storage only for a new value.
    pub fn intern_borrowed<Q>(&self, value: &Q, make: impl FnOnce() -> T) -> u32
    where
        T: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        let hash = hash_of(value);
        if let Some(index) = self.recent(hash)
            && self.items.get(index).borrow() == value
        {
            return index;
        }
        let shard = &self.shards[(hash >> 52) as usize % SHARDS];
        let mut table = shard.lock().unwrap_or_else(|e| e.into_inner());
        let items = &self.items;
        if let Some(&idx) = table.find(hash, |&idx| items.get(idx).borrow() == value) {
            self.remember(hash, idx);
            return idx;
        }
        let idx = items.push(make());
        table.insert_unique(hash, idx, |&idx| hash_of(items.get(idx)));
        self.remember(hash, idx);
        idx
    }

    #[inline]
    fn recent(&self, hash: u64) -> Option<u32> {
        let slot = (hash ^ self.identity.wrapping_mul(0x9e3779b97f4a7c15)) as usize & (RECENT - 1);
        let entry = RECENT_IDS.with(|ids| ids.borrow()[slot]);
        (entry.interner == self.identity && entry.hash == hash).then_some(entry.index)
    }

    #[inline]
    fn remember(&self, hash: u64, index: u32) {
        let slot = (hash ^ self.identity.wrapping_mul(0x9e3779b97f4a7c15)) as usize & (RECENT - 1);
        RECENT_IDS.with(|ids| {
            ids.borrow_mut()[slot] = Recent {
                interner: self.identity,
                hash,
                index,
            };
        });
    }

    #[inline]
    pub fn get(&self, idx: u32) -> &T {
        self.items.get(idx)
    }
}

impl<T: Hash + Eq> Default for Interner<T> {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::AtomicUsize;

    #[test]
    fn recent_ids_verify_hash_collisions_and_interner_identity() {
        #[derive(PartialEq, Eq)]
        struct Collision(u32);
        impl Hash for Collision {
            fn hash<H: std::hash::Hasher>(&self, hasher: &mut H) {
                0u8.hash(hasher);
            }
        }
        for _ in 0..100 {
            let interner = Interner::new();
            assert_eq!(interner.intern(Collision(7)), 0);
            assert_eq!(interner.intern(Collision(19)), 1);
            assert_eq!(interner.intern(Collision(7)), 0);
            assert_eq!(interner.intern(Collision(19)), 1);
            assert_eq!(interner.get(0).0, 7);
            assert_eq!(interner.get(1).0, 19);
        }
    }

    #[test]
    fn borrowed_keys_are_canonical_and_constructed_once_under_contention() {
        let interner = Interner::<Box<[u32]>>::new();
        let allocations = AtomicUsize::new(0);
        std::thread::scope(|scope| {
            for _ in 0..8 {
                scope.spawn(|| {
                    for _ in 0..1000 {
                        let key = [17, 29, 41];
                        let id = interner.intern_borrowed(key.as_slice(), || {
                            allocations.fetch_add(1, Ordering::Relaxed);
                            key.into()
                        });
                        assert_eq!(id, 0);
                        assert_eq!(&**interner.get(id), &key);
                    }
                });
            }
        });
        assert_eq!(allocations.load(Ordering::Relaxed), 1);
        assert_eq!(interner.intern(vec![17, 29, 41].into_boxed_slice()), 0);
        assert_eq!(
            interner.intern_borrowed(&[17, 29][..], || Box::new([17, 29])),
            1
        );
    }
}
