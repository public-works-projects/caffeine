//! An ordered map for compact term identifiers and caller-chosen payloads.
//! The live prefix is the representation. Spare slots are never observable.
//! The capacity is fixed. Values can be handles into caller-owned storage.
//! A new map is empty. At capacity, only insertions replacing a binding
//! succeed. Merging is right-biased, without any implicit coefficient addition.
//!
//! ```
//! use caffeine_ordered::Map;
//! let mut a = Map::<i64, 2>::new(0);
//! assert!(a.insert(9, -7));
//! assert!(a.insert(2, 4));
//! assert!(!a.insert(1, 5));
//! assert!(a.insert(9, 3));
//! assert_eq!(a.as_slice(), &[(2, 4), (9, 3)]);
//! assert!(a.remove(2));
//! assert_eq!(a.get(2), None);
//! ```
#![forbid(unsafe_code)]

pub type Entry<V> = (u32, V);

pub struct Map<V, const N: usize> {
    data: [Entry<V>; N],
    len: usize,
}

impl<V: Copy, const N: usize> Map<V, N> {
    pub fn new(filler: V) -> Self {
        Self {
            data: [(0, filler); N],
            len: 0,
        }
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn at(&self, i: usize) -> Option<Entry<V>> {
        if i < self.len {
            Some(self.data[i])
        } else {
            None
        }
    }

    // [SedgewickWayne2011, §3.1] Binary search and insertion by suffix shift.
    fn locate(&self, key: u32) -> (usize, bool) {
        let mut lo = 0;
        let mut hi = self.len;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if self.data[mid].0 < key {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        (lo, lo < self.len && self.data[lo].0 == key)
    }

    /// Unbound keys give None. No payload is reserved to mark absence.
    pub fn get(&self, key: u32) -> Option<V> {
        let (i, found) = self.locate(key);
        if found { Some(self.data[i].1) } else { None }
    }

    /// Replace a binding or add a new one. False preserves the whole map.
    pub fn insert(&mut self, key: u32, value: V) -> bool {
        let (i, found) = self.locate(key);
        if !found {
            if self.len == N {
                return false;
            }
            let mut j = self.len;
            while j > i {
                self.data[j] = self.data[j - 1];
                j -= 1;
            }
            self.len += 1;
        }
        self.data[i] = (key, value);
        true
    }

    /// Return false and preserve the whole map if the key was absent.
    pub fn remove(&mut self, key: u32) -> bool {
        let (mut i, found) = self.locate(key);
        if !found {
            return false;
        }
        self.len -= 1;
        while i < self.len {
            self.data[i] = self.data[i + 1];
            i += 1;
        }
        true
    }

    /// Right-biased union, including when both inputs have the same key.
    /// Failure returns no partial map and leaves both inputs intact.
    pub fn merge(&self, other: &Self, filler: V) -> Option<Self> {
        let mut out = Self::new(filler);
        let mut i = 0;
        let mut j = 0;
        while i < self.len || j < other.len {
            if out.len == N {
                return None;
            }
            let entry;
            if j == other.len || (i < self.len && self.data[i].0 < other.data[j].0) {
                entry = self.data[i];
                i += 1;
            } else {
                entry = other.data[j];
                if i < self.len && self.data[i].0 == entry.0 {
                    i += 1;
                }
                j += 1;
            }
            out.data[out.len] = entry;
            out.len += 1;
        }
        Some(out)
    }

    /// Iterate over the canonical entries without exposing spare capacity.
    pub fn as_slice(&self) -> &[Entry<V>] {
        &self.data[..self.len]
    }
}
