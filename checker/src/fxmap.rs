//! Hash maps and sets with a fast hash function, for tables that are looked
//! up at every step of a traversal. They are the maps of the standard library
//! with another hasher: a key is still found by comparing it in full, so the
//! hash decides only how long a lookup takes, never what it finds.
//!
//! The hasher is the multiply-and-rotate one of `rustc-hash` 2. It is not
//! made to resist chosen keys, and the checker has no use for that.

use std::hash::{BuildHasherDefault, Hasher};

pub type HashMap<K, V> = std::collections::HashMap<K, V, BuildHasherDefault<Fx>>;
pub type HashSet<K> = std::collections::HashSet<K, BuildHasherDefault<Fx>>;

/// `new` for these maps (the standard library has it for its own hasher only)
pub trait New: Default {
    fn new() -> Self {
        Self::default()
    }
}
impl<K, V> New for HashMap<K, V> {}
impl<K> New for HashSet<K> {}

#[derive(Default, Clone, Copy)]
pub struct Fx(u64);

impl Fx {
    #[inline]
    fn add(&mut self, w: u64) {
        self.0 = self.0.wrapping_add(w).wrapping_mul(0xf135_7aea_2e62_a9c5);
    }
}

impl Hasher for Fx {
    #[inline]
    fn write(&mut self, b: &[u8]) {
        let mut c = b.chunks_exact(8);
        for x in &mut c {
            self.add(u64::from_le_bytes(x.try_into().unwrap()));
            // an 8-byte word may hold two ids: mix before the next one
            self.0 = self.0.rotate_left(23);
        }
        let r = c.remainder();
        if !r.is_empty() {
            let mut x = [0u8; 8];
            x[..r.len()].copy_from_slice(r);
            self.add(u64::from_le_bytes(x));
        }
    }
    #[inline]
    fn write_u8(&mut self, x: u8) {
        self.add(x as u64);
    }
    #[inline]
    fn write_u32(&mut self, x: u32) {
        self.add(x as u64);
    }
    #[inline]
    fn write_u64(&mut self, x: u64) {
        self.add(x);
    }
    #[inline]
    fn write_usize(&mut self, x: usize) {
        self.add(x as u64);
    }
    #[inline]
    fn finish(&self) -> u64 {
        self.0.rotate_left(26)
    }
}
