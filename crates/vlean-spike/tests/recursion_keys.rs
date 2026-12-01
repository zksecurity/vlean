use std::{
    panic::{catch_unwind, AssertUnwindSafe},
    sync::Arc,
};

use openvm_stark_backend::{
    keygen::types::MultiStarkVerifyingKey,
    test_utils::{
        dummy_airs::interaction::dummy_interaction_air::DummyInteractionAir,
        test_system_params_small,
    },
    AirRef, StarkEngine,
};
use vlean_spike::{agg::SubCircuit, kernel::circuit::KernelCircuit, Engine, SC};

fn engine() -> Engine {
    Engine::new(test_system_params_small(2, 10, 3))
}

fn accepts(vk: MultiStarkVerifyingKey<SC>) -> bool {
    let hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let r = catch_unwind(AssertUnwindSafe(|| SubCircuit::new(Arc::new(vk)))).is_ok();
    std::panic::set_hook(hook);
    r
}

fn dummy(width: usize, send: bool, bus: u16, weight: u32) -> AirRef<SC> {
    let mut a = DummyInteractionAir::new(width, send, bus);
    a.count_weight = weight;
    Arc::new(a)
}

#[test]
fn kernel_key_is_accepted() {
    let (_, vk) = KernelCircuit::new(0).keygen(&engine());
    assert!(accepts(vk));
    let (_, vk) = KernelCircuit::new(47).keygen(&engine());
    assert!(accepts(vk));
}

#[test]
fn weight_one_and_zero_are_accepted() {
    let (_, vk) = engine().keygen(&[dummy(2, true, 0, 1), dummy(2, false, 0, 0)]);
    assert!(accepts(vk));
}

#[test]
fn weight_above_interaction_count_is_refused() {
    let (_, vk) = engine().keygen(&[dummy(2, true, 0, 2), dummy(2, false, 0, 0)]);
    assert!(!accepts(vk));
}
