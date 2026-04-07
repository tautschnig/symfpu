//! SymFPU-RS: IEEE 754 floating-point operations in terms of bit-vector operations.
//!
//! A Rust port of SymFPU, preserving the same algorithmic structure.
//! Generic over a backend trait that provides bit-vector types.

pub mod traits;
pub mod operations;
pub mod unpacked_float;
pub mod sign;
pub mod classify;
