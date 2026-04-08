//! SymFPU-RS: IEEE 754 floating-point operations in terms of bit-vector operations.

pub mod traits;
pub mod operations;
pub mod unpacked_float;
pub mod sign;
pub mod classify;
pub mod packing;
pub mod rounder;
pub mod multiply;
pub mod divide;
pub mod sqrt;
pub mod compare;
pub mod add;
pub mod fma;
pub mod remainder;
pub mod convert;
pub mod backends;
pub mod flocq_tables;
#[cfg(kani)]
mod kani_proofs;
