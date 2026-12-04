//! The range tables and the Poseidon2 hash table of the kernel circuit.

use std::sync::Arc;

use openvm_poseidon2_air::Poseidon2SubAir;
use openvm_recursion_circuit::{
    bus::{Poseidon2CompressBus, Poseidon2PermuteBus},
    transcript::poseidon2::Poseidon2Air,
};
use openvm_stark_backend::{
    interaction::{BusIndex, InteractionBuilder, LookupBus},
    BaseAirWithPublicValues, PartitionedBaseAir,
};
use p3_air::{Air, AirBuilder, AirBuilderWithPublicValues, BaseAir};
use p3_field::{Field, PrimeCharacteristicRing};
use p3_matrix::Matrix;

use crate::air::Bus;

/// The Poseidon2 AIR of the recursion circuit (degree 3 with one S-box register). It provides on
/// [`Bus::Permute`] and [`Bus::Compress`].
pub(crate) fn poseidon2_air<F: Field>(subair: Arc<Poseidon2SubAir<F, 1>>) -> Poseidon2Air<F, 1> {
    Poseidon2Air {
        subair,
        poseidon2_permute_bus: Poseidon2PermuteBus::new(Bus::Permute.index()),
        poseidon2_compress_bus: Poseidon2CompressBus::new(Bus::Compress.index()),
    }
}

/// The table `0 .. 2^bits`, one value per row. Height must be exactly `2^bits`. The columns are
/// `value` and `mult`.
#[derive(Clone, Copy, Debug)]
pub struct RangeAir {
    pub bus: BusIndex,
    pub bits: usize,
}

impl<F> BaseAir<F> for RangeAir {
    fn width(&self) -> usize {
        2
    }
}

impl<F> BaseAirWithPublicValues<F> for RangeAir {
    fn num_public_values(&self) -> usize {
        0
    }
}

impl<F> PartitionedBaseAir<F> for RangeAir {}

impl<AB: AirBuilder + InteractionBuilder + AirBuilderWithPublicValues> Air<AB> for RangeAir {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let (local, next) = (main.row_slice(0).unwrap(), main.row_slice(1).unwrap());
        let (value, mult, next_value) = (local[0], local[1], next[0]);
        builder.when_first_row().assert_zero(value);
        builder
            .when_transition()
            .assert_eq(next_value, value.into() + AB::Expr::ONE);
        builder
            .when_last_row()
            .assert_eq(value, AB::Expr::from_u32((1u32 << self.bits) - 1));
        LookupBus::new(self.bus).add_key_with_lookups(builder, [value.into()], mult);
    }
}
