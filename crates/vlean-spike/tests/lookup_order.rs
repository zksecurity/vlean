//! Dependent kernel AIRs append rows in this API's message order.
use p3_field::PrimeCharacteristicRing;
use vlean_spike::{
    interactions::{messages_on_bus, LookupCounts},
    F,
};

#[test]
fn bus_messages_follow_canonical_limb_order() {
    let mut counts = LookupCounts::default();
    for limbs in [[5, 0], [1, 8], [0, 7], [1, 3]] {
        counts.insert((4, limbs.map(F::from_u32).to_vec()), F::ONE);
    }
    counts.insert((2, vec![F::ZERO]), F::ONE);
    let ordered = [[0, 7], [1, 3], [1, 8], [5, 0]].map(|limbs| limbs.map(F::from_u32).to_vec());
    assert_eq!(messages_on_bus(&counts, 4), ordered);
}
