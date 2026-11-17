//! Toy kernel circuit K.
//!
//! Toy language: bound variables, constants (slots), application, lambda. One structural function
//! `Inst(e, x, k) = e'` substitutes a single closed term for bound variable k. One ranked judgment
//! `Red(e, e', r)` ("e reduces to e'", rank r) has four rules spread over two provider AIRs:
//! `red-beta` in [`airs::RedBetaAir`] and `red-trans`, `red-head`, `red-delta` in
//! [`airs::RedStepAir`]. Constant values come from imports, at admission rank 0.
//!
//! Public values: `imports` (chained hash of the import cores, exposed by the required import
//! AIR) and `exports` (chained hash of the exported `Red` facts, exposed by the required export
//! AIR). A core is toy data: `[slot, value_id, 0, ..]`.

pub mod airs;
pub mod circuit;
pub mod examples;
pub mod witness;

use openvm_stark_backend::interaction::BusIndex;

/// Bit width of every range check in the toy circuit. The range table has `2^RANGE_BITS` rows.
pub const RANGE_BITS: usize = 10;

/// Bus indices of K. One bus per fact kind (section 8.1).
pub mod bus {
    use super::BusIndex;
    pub const RANGE: BusIndex = 0;
    pub const P2_PERMUTE: BusIndex = 1;
    pub const P2_COMPRESS: BusIndex = 2;
    /// `(id, kind, f1, f2, lbr)`
    pub const EXPR: BusIndex = 3;
    /// `(e, x, k, e')`
    pub const INST: BusIndex = 4;
    /// `(e, e', rank)`
    pub const RED: BusIndex = 5;
    /// `(slot, value, admission_rank)`
    pub const CONST: BusIndex = 6;
    /// Private bus of the padding AIRs.
    pub const PAD: BusIndex = 7;
}

/// Expression kinds.
pub mod kind {
    pub const BVAR: u32 = 0;
    pub const CONST: u32 = 1;
    pub const APP: u32 = 2;
    pub const LAM: u32 = 3;
}

/// Number of store AIRs providing on the expression bus, and their tags (section 8.4:
/// `id = seq * N + tag`).
pub const N_EXPR_AIRS: u32 = 2;
pub const TAG_LEAF: u32 = 0;
pub const TAG_NODE: u32 = 1;

/// AIR indices of K, in key order.
pub mod air_id {
    pub const RANGE: usize = 0;
    pub const POSEIDON2: usize = 1;
    pub const IMPORT: usize = 2;
    pub const EXPORT: usize = 3;
    pub const EXPR_LEAF: usize = 4;
    pub const EXPR_NODE: usize = 5;
    pub const INST: usize = 6;
    pub const RED_BETA: usize = 7;
    pub const RED_STEP: usize = 8;
    /// Padding AIRs, used only to measure recursion cost as a function of the child's AIR count.
    pub const FIRST_PAD: usize = 9;
}
