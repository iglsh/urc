//! Independent compiler queries should not serialize behind one cache lock.
use crate::sync::Mutex;
use crate::{FxBuildHasher, FxHashMap};
use std::hash::{BuildHasher, Hash};

const SHARDS: usize = 32;

#[repr(align(64))]
struct Shard<K, V>(Mutex<FxHashMap<K, V>>);

pub struct ShardedCache<K, V> {
    shards: [Shard<K, V>; SHARDS],
}

impl<K: Eq + Hash, V> ShardedCache<K, V> {
    pub fn new() -> Self {
        Self {
            shards: std::array::from_fn(|_| Shard(Mutex::new(FxHashMap::default()))),
        }
    }

    fn shard(&self, key: &K) -> &Mutex<FxHashMap<K, V>> {
        &self.shards[FxBuildHasher.hash_one(key) as usize % SHARDS].0
    }

    pub fn get(&self, key: &K) -> Option<V>
    where
        V: Clone,
    {
        self.shard(key).lock().unwrap().get(key).cloned()
    }

    pub fn retain(&self, mut keep: impl FnMut(&K, &mut V) -> bool) {
        for shard in &self.shards {
            shard.0.lock().unwrap().retain(&mut keep);
        }
    }

    pub fn insert(&self, key: K, value: V) -> Option<V> {
        self.shard(&key).lock().unwrap().insert(key, value)
    }
}

impl<K: Eq + Hash, V> Default for ShardedCache<K, V> {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn concurrent_queries_preserve_colliding_keys_and_replacements() {
        let cache = ShardedCache::new();
        std::thread::scope(|scope| {
            for worker in 0..8_u32 {
                let cache = &cache;
                scope.spawn(move || {
                    for key in 0..2048 {
                        let key = (worker, key);
                        assert_eq!(cache.get(&key), None);
                        assert_eq!(cache.insert(key, worker), None);
                        assert_eq!(cache.get(&key), Some(worker));
                        assert_eq!(cache.insert(key, worker + 8), Some(worker));
                    }
                });
            }
        });
        for worker in 0..8_u32 {
            for key in 0..2048 {
                assert_eq!(cache.get(&(worker, key)), Some(worker + 8));
            }
        }
    }
}
