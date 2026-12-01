pub mod airs;
pub mod circuit;
pub mod examples;
pub mod witness;

use openvm_stark_backend::interaction::BusIndex;

pub const RANGE_BITS: usize = 10;

pub mod bus {
    use super::BusIndex;
    pub const RANGE: BusIndex = 0;
    pub const P2_PERMUTE: BusIndex = 1;
    pub const P2_COMPRESS: BusIndex = 2;
    pub const EXPR: BusIndex = 3;
    pub const INST: BusIndex = 4;
    pub const RED: BusIndex = 5;
    pub const CONST: BusIndex = 6;
    pub const PAD: BusIndex = 7;
}

pub mod kind {
    pub const BVAR: u32 = 0;
    pub const CONST: u32 = 1;
    pub const APP: u32 = 2;
    pub const LAM: u32 = 3;
}

pub const N_EXPR_AIRS: u32 = 2;
pub const TAG_LEAF: u32 = 0;
pub const TAG_NODE: u32 = 1;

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
    pub const FIRST_PAD: usize = 9;
}
