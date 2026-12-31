//! Option 2 recursive frame application AIRs (AIR 0 `ZKeyAir`, AIR 1 `ZStatementAir`,
//! AIR 2 `UnsetPvsAir`).
//!
//! Together with AIR 3 (`CachedScheduleDagAir`) and the ZK-SWIRL verifier sub-circuit, these
//! establish the non-circular exact fixed point `Z0 -> Z1 -> Z (self-recursive)`:
//! - `Z1` and `Z` instantiate the EXACT SAME AIRs, parameters, and heights (`frame(Z1) == frame(Z)`).
//! - Only AIR 3's `cached_main` differs: `E(frame(Z0), 1)` for `Z1` vs `E(frame(Z1), 0) == E(frame(Z), 0)` for `Z`.
//! - `ZKeyAir` exposes the fixed 48-limb public value `[z0_vk, z0_pre, z1_vk, z1_pre, z_vk, z_pre]`
//!   (no `depth` field) and routes each active child slot independently to `Z0` (in `Z1`), or
//!   `Z1` / `Z` (in `Z`), enforcing mixed `(Z1, Z)` child support in a single node.

use core::{array::from_fn, borrow::Borrow};

use eyre::{ensure, Result};
use openvm_recursion_circuit::bus::{Poseidon2CompressBus, Poseidon2CompressMessage};
use openvm_recursion_circuit_derive::AlignedBorrow;
use openvm_stark_backend::{
    interaction::{BusIndex, InteractionBuilder, PermutationCheckBus},
    BaseAirWithPublicValues, PartitionedBaseAir,
};
use p3_air::{Air, AirBuilder, AirBuilderWithPublicValues, BaseAir};
use p3_field::PrimeCharacteristicRing;
use p3_matrix::{dense::RowMajorMatrix, Matrix};
use vlean_hash::{tag, Digest};
use vlean_zk_verify::transcript::{DIGEST_SIZE, F};

use crate::schedule_dag::{ChildEnableBus, ChildPvLookupBus, LayerFlagBus};

/// Fixed 48-limb key vector on AIR 0: `[z0_vk, z0_pre, z1_vk, z1_pre, z_vk, z_pre]`.
pub const Z_KEY_PV_LEN: usize = 6 * DIGEST_SIZE;
/// Fixed 16-limb statement vector on AIR 1: `[before, after]`.
pub const Z_STATEMENT_PV_LEN: usize = 2 * DIGEST_SIZE;

/// Bus emitting `(proof_idx, vk_digest[8], pre_commit[8])` from `ZKeyAir` to the verifier
/// transcript driver for each active child slot.
#[derive(Clone, Copy, Debug)]
pub struct ChildKeyBus(pub PermutationCheckBus);
impl ChildKeyBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(PermutationCheckBus::new(bus_index))
    }
}

/// Bus passing `slot1_en` (`0` = unary, `1` = binary) from `ZStatementAir` to `ZKeyAir`.
#[derive(Clone, Copy, Debug)]
pub struct StatementBinaryBus(pub PermutationCheckBus);
impl StatementBinaryBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(PermutationCheckBus::new(bus_index))
    }
}

/// Bus emitting `(source_root[8], target_root[8])` from `ZStatementAir` when `op_rearrange == 1`.
#[derive(Clone, Copy, Debug)]
pub struct RearrangeBus(pub PermutationCheckBus);
impl RearrangeBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(PermutationCheckBus::new(bus_index))
    }
}

/// Bus emitting `(source_root[8], widened_root[8])` from `ZStatementAir` when `op_weaken == 1`.
#[derive(Clone, Copy, Debug)]
pub struct WeakenPairBus(pub PermutationCheckBus);
impl WeakenPairBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(PermutationCheckBus::new(bus_index))
    }
}

/// Supported private operations of `ZStatementAir`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ZOp {
    Identity,
    JoinEmpty,
    Replace,
    Rearrange,
    OpenWeaken,
}

impl ZOp {
    pub fn is_binary(self) -> bool {
        matches!(self, ZOp::JoinEmpty | ZOp::Replace)
    }
}

/// Selected child layer kind for one slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ChildKind {
    Z0,
    Z1,
    Z,
}

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct ZKeyCols<T> {
    /// `1` on row 0 only, `0` on all other rows.
    pub on: T,
    /// Cached bit received from AIR 3 (`1` for `Z1`, `0` for `Z`).
    pub layer_is_z1: T,
    /// `1` iff slot 1 is enabled (received from `ZStatementAir`, forwarded on `ChildEnableBus`).
    pub slot1_en: T,
    /// Private child-kind bit per slot (`1` = child is `Z1`, `0` = child is `Z`; ignored when `layer_is_z1 == 1`).
    pub c_is_z1: [T; 2],
    /// Disjoint per-slot selectors (degree-1 flags so key selection & PV checks stay <= degree 2):
    /// - Slot 0: `sel_z0_0 + sel_z1_0 + sel_z_0 == on`
    /// - Slot 1: `sel_z1_1 + sel_z_1 == slot1_en`
    pub sel_z0_0: T,
    pub sel_z1_0: T,
    pub sel_z_0: T,
    pub sel_z1_1: T,
    pub sel_z_1: T,
    /// Selected `(vk_digest, pre_commit)` emitted for each active child slot.
    pub child_vk: [[T; DIGEST_SIZE]; 2],
    pub child_pre: [[T; DIGEST_SIZE]; 2],
    /// Child AIR-0 public values received from `ChildPvLookupBus` for upper 32 limbs (`k = 16..48`),
    /// constrained to `sel_z[slot] * pv[0][k]`.
    pub child_pv0_upper: [[T; 32]; 2],
}

#[derive(Clone, Debug)]
pub struct ZKeyAir {
    pub layer_flag_bus: LayerFlagBus,
    pub stmt_binary_bus: StatementBinaryBus,
    pub child_enable_bus: ChildEnableBus,
    pub child_key_bus: ChildKeyBus,
    pub child_pv_bus: ChildPvLookupBus,
}

impl BaseAir<F> for ZKeyAir {
    fn width(&self) -> usize {
        ZKeyCols::<u8>::width()
    }
}
impl BaseAirWithPublicValues<F> for ZKeyAir {
    fn num_public_values(&self) -> usize {
        Z_KEY_PV_LEN
    }
}
impl PartitionedBaseAir<F> for ZKeyAir {}

impl<AB: AirBuilder<F = F> + AirBuilderWithPublicValues + InteractionBuilder> Air<AB> for ZKeyAir {
    fn eval(&self, builder: &mut AB) {
        let (l, n) = {
            let main = builder.main();
            let loc = main.row_slice(0).expect("local row");
            let nxt = main.row_slice(1).expect("next row");
            let lr: &ZKeyCols<AB::Var> = (*loc).borrow();
            let nr: &ZKeyCols<AB::Var> = (*nxt).borrow();
            (*lr, *nr)
        };
        let pvs: Vec<AB::Expr> = builder.public_values().iter().map(|&x| x.into()).collect();

        // Active strictly on row 0
        builder.assert_bool(l.on);
        builder.when_first_row().assert_one(l.on);
        builder.when_transition().assert_zero(n.on);

        for bit in [
            l.layer_is_z1,
            l.slot1_en,
            l.c_is_z1[0],
            l.c_is_z1[1],
            l.sel_z0_0,
            l.sel_z1_0,
            l.sel_z_0,
            l.sel_z1_1,
            l.sel_z_1,
        ] {
            builder.assert_bool(bit);
            builder.when(AB::Expr::ONE - l.on).assert_zero(bit);
        }

        // Z1 is strictly unary (`slot1_en == 0`) and zeros `pv[0][16..48]`
        builder.when(l.layer_is_z1).assert_zero(l.slot1_en);
        for k in 16..Z_KEY_PV_LEN {
            builder.when(l.layer_is_z1).assert_zero(pvs[k].clone());
        }

        // Exact selector definitions (all degree 2)
        builder.assert_eq(l.sel_z0_0, l.layer_is_z1);
        let z_active_0: AB::Expr = l.on - l.layer_is_z1;
        builder.assert_eq(l.sel_z1_0, z_active_0.clone() * l.c_is_z1[0]);
        builder.assert_eq(l.sel_z_0, z_active_0 * (AB::Expr::ONE - l.c_is_z1[0]));
        builder.assert_eq(l.sel_z1_1, l.slot1_en * l.c_is_z1[1]);
        builder.assert_eq(l.sel_z_1, l.slot1_en * (AB::Expr::ONE - l.c_is_z1[1]));

        // Key selection equations (all degree 2!)
        for j in 0..DIGEST_SIZE {
            builder.assert_eq(
                l.child_vk[0][j],
                l.sel_z0_0 * pvs[j].clone()
                    + l.sel_z1_0 * pvs[16 + j].clone()
                    + l.sel_z_0 * pvs[32 + j].clone(),
            );
            builder.assert_eq(
                l.child_pre[0][j],
                l.sel_z0_0 * pvs[8 + j].clone()
                    + l.sel_z1_0 * pvs[24 + j].clone()
                    + l.sel_z_0 * pvs[40 + j].clone(),
            );
            builder.assert_eq(
                l.child_vk[1][j],
                l.sel_z1_1 * pvs[16 + j].clone() + l.sel_z_1 * pvs[32 + j].clone(),
            );
            builder.assert_eq(
                l.child_pre[1][j],
                l.sel_z1_1 * pvs[24 + j].clone() + l.sel_z_1 * pvs[40 + j].clone(),
            );
        }

        // Bind layer_is_z1 from AIR 3, receive slot1_en from ZStatementAir, serve slot1_en to AIR 3
        self.layer_flag_bus
            .0
            .lookup_key(builder, [l.layer_is_z1.into()], l.on);
        self.stmt_binary_bus
            .0
            .receive(builder, [l.slot1_en.into()], l.on);
        // Serve slot1_en to CachedScheduleDagAir (AIR 3), ZkHeaderAndOpeningsAir (AIR 25),
        // and ZkWhirDriverAir (AIR 26): 3 lookups total.
        self.child_enable_bus.0.add_key_with_lookups(
            builder,
            [l.slot1_en.into()],
            l.on * AB::Expr::from_u32(3),
        );

        // Emit selected (vk_digest, pre_commit) for each active slot onto ChildKeyBus
        for (slot, en) in [(0usize, l.on), (1usize, l.slot1_en)] {
            let mut km = Vec::with_capacity(1 + 2 * DIGEST_SIZE);
            km.push(AB::Expr::from_usize(slot));
            km.extend(l.child_vk[slot].map(Into::into));
            km.extend(l.child_pre[slot].map(Into::into));
            self.child_key_bus.0.send(builder, km, en);
        }

        // Child AIR-0 public value verification:
        // - In Z1 (sel_z0_0 == 1): child Z0 has 0 AIR-0 PVs -> enabled = sel_z1_0 + sel_z_0 == 0!
        // - In Z: each active child (Z1 or Z) must match pv[0][0..16], and upper 32 limbs must match
        //   0 (for Z1) or pv[0][16..48] (for Z).
        let slot_has_key_pvs = [l.sel_z1_0 + l.sel_z_0, l.sel_z1_1 + l.sel_z_1];
        let slot_is_z = [l.sel_z_0, l.sel_z_1];
        for slot in 0..2 {
            let pid = AB::Expr::from_usize(slot);
            for k in 0..16 {
                self.child_pv_bus.0.lookup_key(
                    builder,
                    [
                        pid.clone(),
                        AB::Expr::ZERO,
                        AB::Expr::from_usize(k),
                        pvs[k].clone(),
                    ],
                    slot_has_key_pvs[slot].clone(),
                );
            }
            for k in 0..32 {
                builder.assert_eq(
                    l.child_pv0_upper[slot][k],
                    slot_is_z[slot] * pvs[16 + k].clone(),
                );
                self.child_pv_bus.0.lookup_key(
                    builder,
                    [
                        pid.clone(),
                        AB::Expr::ZERO,
                        AB::Expr::from_usize(16 + k),
                        l.child_pv0_upper[slot][k].into(),
                    ],
                    slot_has_key_pvs[slot].clone(),
                );
            }
        }
    }
}

/// Davies-Meyer initial hash state after the header tag (matches `vlean_hash::hash_tagged`).
pub fn hash_start<E: PrimeCharacteristicRing>(tag_id: u32) -> [E; DIGEST_SIZE] {
    let state = vlean_hash::hash_tagged(tag_id, &[], &[]).expect("header without fields");
    vlean_hash::to_u32s(&state).map(E::from_u32)
}

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct ZStatementCols<T> {
    pub on: T,
    pub layer_is_z1: T,
    pub op_id: T,
    pub op_join_empty: T,
    pub op_replace: T,
    pub op_rearrange: T,
    pub op_weaken: T,
    /// `op_join_empty + op_replace`
    pub slot1_en: T,
    /// Child 0 endpoints `[b0, a0]` and Child 1 endpoints `[b1, a1]`.
    pub b0: [T; DIGEST_SIZE],
    pub a0: [T; DIGEST_SIZE],
    pub b1: [T; DIGEST_SIZE],
    pub a1: [T; DIGEST_SIZE],
    /// Intermediate Davies-Meyer state for `JoinEmpty`: `mid = compress_dm(hash_start(NODE), a0)`.
    pub join_mid: [T; DIGEST_SIZE],
}

#[derive(Clone, Debug)]
pub struct ZStatementAir {
    pub layer_flag_bus: LayerFlagBus,
    pub stmt_binary_bus: StatementBinaryBus,
    pub child_pv_bus: ChildPvLookupBus,
    pub poseidon2_compress_bus: Poseidon2CompressBus,
    pub rearrange_bus: RearrangeBus,
    pub weaken_pair_bus: WeakenPairBus,
}

impl BaseAir<F> for ZStatementAir {
    fn width(&self) -> usize {
        ZStatementCols::<u8>::width()
    }
}
impl BaseAirWithPublicValues<F> for ZStatementAir {
    fn num_public_values(&self) -> usize {
        Z_STATEMENT_PV_LEN
    }
}
impl PartitionedBaseAir<F> for ZStatementAir {}

impl<AB: AirBuilder<F = F> + AirBuilderWithPublicValues + InteractionBuilder> Air<AB>
    for ZStatementAir
{
    fn eval(&self, builder: &mut AB) {
        let (l, n) = {
            let main = builder.main();
            let loc = main.row_slice(0).expect("local row");
            let nxt = main.row_slice(1).expect("next row");
            let lr: &ZStatementCols<AB::Var> = (*loc).borrow();
            let nr: &ZStatementCols<AB::Var> = (*nxt).borrow();
            (*lr, *nr)
        };
        let pvs: Vec<AB::Expr> = builder.public_values().iter().map(|&x| x.into()).collect();
        let (before, after) = pvs.split_at(DIGEST_SIZE);
        let empty_d: [AB::Expr; DIGEST_SIZE] =
            vlean_hash::to_u32s(&vlean_hash::empty()).map(AB::Expr::from_u32);
        let node_start: [AB::Expr; DIGEST_SIZE] = hash_start(tag::NODE);

        builder.assert_bool(l.on);
        builder.when_first_row().assert_one(l.on);
        builder.when_transition().assert_zero(n.on);

        for bit in [
            l.layer_is_z1,
            l.op_id,
            l.op_join_empty,
            l.op_replace,
            l.op_rearrange,
            l.op_weaken,
            l.slot1_en,
        ] {
            builder.assert_bool(bit);
            builder.when(AB::Expr::ONE - l.on).assert_zero(bit);
        }

        // Disjoint operation selector; Z1 forces Identity
        builder.assert_eq(
            l.op_id + l.op_join_empty + l.op_replace + l.op_rearrange + l.op_weaken,
            l.on,
        );
        builder.when(l.layer_is_z1).assert_eq(l.op_id, l.on);
        builder.assert_eq(l.slot1_en, l.op_join_empty + l.op_replace);

        // Bind layer_is_z1 and send slot1_en to ZKeyAir
        self.layer_flag_bus
            .0
            .lookup_key(builder, [l.layer_is_z1.into()], l.on);
        self.stmt_binary_bus
            .0
            .send(builder, [l.slot1_en.into()], l.on);

        // Read child 0 and (when binary) child 1 AIR-1 public values `[before, after]`
        for i in 0..DIGEST_SIZE {
            self.child_pv_bus.0.lookup_key(
                builder,
                [
                    AB::Expr::ZERO,
                    AB::Expr::ONE,
                    AB::Expr::from_usize(i),
                    l.b0[i].into(),
                ],
                l.on,
            );
            self.child_pv_bus.0.lookup_key(
                builder,
                [
                    AB::Expr::ZERO,
                    AB::Expr::ONE,
                    AB::Expr::from_usize(DIGEST_SIZE + i),
                    l.a0[i].into(),
                ],
                l.on,
            );
            self.child_pv_bus.0.lookup_key(
                builder,
                [
                    AB::Expr::ONE,
                    AB::Expr::ONE,
                    AB::Expr::from_usize(i),
                    l.b1[i].into(),
                ],
                l.slot1_en,
            );
            self.child_pv_bus.0.lookup_key(
                builder,
                [
                    AB::Expr::ONE,
                    AB::Expr::ONE,
                    AB::Expr::from_usize(DIGEST_SIZE + i),
                    l.a1[i].into(),
                ],
                l.slot1_en,
            );
        }

        // Endpoint transition equations (all degree <= 2!)
        let before_is_b0 = l.op_id + l.op_replace + l.op_weaken;
        let before_is_empty = l.op_join_empty + l.op_rearrange;
        for i in 0..DIGEST_SIZE {
            builder
                .when(before_is_b0.clone())
                .assert_eq(before[i].clone(), l.b0[i]);
            builder
                .when(before_is_empty.clone())
                .assert_eq(before[i].clone(), empty_d[i].clone());
            builder
                .when(before_is_empty.clone())
                .assert_eq(l.b0[i], empty_d[i].clone());
            builder
                .when(l.op_join_empty)
                .assert_eq(l.b1[i], empty_d[i].clone());

            builder.when(l.op_id).assert_eq(after[i].clone(), l.a0[i]);
            builder.when(l.op_replace).assert_eq(l.a0[i], l.b1[i]);
            builder
                .when(l.op_replace)
                .assert_eq(after[i].clone(), l.a1[i]);
        }

        // JoinEmpty: `after == node(a0, a1)` via 2 Davies-Meyer compressions
        self.poseidon2_compress_bus.lookup_key(
            builder,
            Poseidon2CompressMessage {
                input: from_fn(|i| {
                    if i < 8 {
                        node_start[i].clone()
                    } else {
                        l.a0[i - 8].into()
                    }
                }),
                output: from_fn(|i| l.join_mid[i] - node_start[i].clone()),
            },
            l.op_join_empty,
        );
        self.poseidon2_compress_bus.lookup_key(
            builder,
            Poseidon2CompressMessage {
                input: from_fn(|i| {
                    if i < 8 {
                        l.join_mid[i].into()
                    } else {
                        l.a1[i - 8].into()
                    }
                }),
                output: from_fn(|i| after[i].clone() - l.join_mid[i]),
            },
            l.op_join_empty,
        );

        // Rearrange & Open+Weaken handoffs
        let pair_msg: Vec<AB::Expr> =
            l.a0.iter()
                .map(|&x| x.into())
                .chain(after.iter().cloned())
                .collect();
        self.rearrange_bus
            .0
            .send(builder, pair_msg.clone(), l.op_rearrange);
        self.weaken_pair_bus.0.send(builder, pair_msg, l.op_weaken);
    }
}

/// Placeholder AIR at index 2 so `CachedScheduleDagAir` remains at index `3` (`JOIN_AIR = 3`).
#[derive(Clone, Copy, Debug, Default)]
pub struct UnsetPvsAir;

impl BaseAir<F> for UnsetPvsAir {
    fn width(&self) -> usize {
        1
    }
}
impl BaseAirWithPublicValues<F> for UnsetPvsAir {}
impl PartitionedBaseAir<F> for UnsetPvsAir {}
impl<AB: AirBuilder<F = F> + InteractionBuilder> Air<AB> for UnsetPvsAir {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let row = main.row_slice(0).expect("row");
        builder.assert_zero(row[0]);
    }
}

/// Generate `ZKeyAir` trace for one node (height `1`, padded by `UniformDouble` to `128`).
pub fn generate_z_key_trace(
    layer_is_z1: bool,
    op: ZOp,
    child0_kind: ChildKind,
    child1_kind: Option<ChildKind>,
    key_pvs: &[F; Z_KEY_PV_LEN],
    min_height: usize,
) -> Result<RowMajorMatrix<F>> {
    if layer_is_z1 {
        ensure!(op == ZOp::Identity, "Z1 only supports Identity");
        ensure!(child0_kind == ChildKind::Z0, "Z1 child 0 must be Z0");
        ensure!(child1_kind.is_none(), "Z1 cannot accept child 1");
        ensure!(
            key_pvs[16..].iter().all(|&x| x == F::ZERO),
            "Z1 pv[0][16..48] must be zero"
        );
    } else {
        ensure!(child0_kind != ChildKind::Z0, "Z child 0 cannot be Z0");
        if op.is_binary() {
            let k1 = child1_kind.ok_or_else(|| eyre::eyre!("binary op {op:?} requires child 1"))?;
            ensure!(k1 != ChildKind::Z0, "Z child 1 cannot be Z0");
        } else {
            ensure!(
                child1_kind.is_none(),
                "unary op {op:?} must not receive child 1"
            );
        }
    }

    let slot1_en = op.is_binary();
    let sel_z0_0 = layer_is_z1;
    let sel_z1_0 = !layer_is_z1 && child0_kind == ChildKind::Z1;
    let sel_z_0 = !layer_is_z1 && child0_kind == ChildKind::Z;
    let sel_z1_1 = slot1_en && child1_kind == Some(ChildKind::Z1);
    let sel_z_1 = slot1_en && child1_kind == Some(ChildKind::Z);

    let mut row = ZKeyCols::<F> {
        on: F::ONE,
        layer_is_z1: F::from_bool(layer_is_z1),
        slot1_en: F::from_bool(slot1_en),
        c_is_z1: [F::from_bool(sel_z1_0), F::from_bool(sel_z1_1)],
        sel_z0_0: F::from_bool(sel_z0_0),
        sel_z1_0: F::from_bool(sel_z1_0),
        sel_z_0: F::from_bool(sel_z_0),
        sel_z1_1: F::from_bool(sel_z1_1),
        sel_z_1: F::from_bool(sel_z_1),
        ..Default::default()
    };

    for j in 0..DIGEST_SIZE {
        row.child_vk[0][j] = if sel_z0_0 {
            key_pvs[j]
        } else if sel_z1_0 {
            key_pvs[16 + j]
        } else {
            key_pvs[32 + j]
        };
        row.child_pre[0][j] = if sel_z0_0 {
            key_pvs[8 + j]
        } else if sel_z1_0 {
            key_pvs[24 + j]
        } else {
            key_pvs[40 + j]
        };
        if slot1_en {
            row.child_vk[1][j] = if sel_z1_1 {
                key_pvs[16 + j]
            } else {
                key_pvs[32 + j]
            };
            row.child_pre[1][j] = if sel_z1_1 {
                key_pvs[24 + j]
            } else {
                key_pvs[40 + j]
            };
        }
    }
    for k in 0..32 {
        if sel_z_0 {
            row.child_pv0_upper[0][k] = key_pvs[16 + k];
        }
        if sel_z_1 {
            row.child_pv0_upper[1][k] = key_pvs[16 + k];
        }
    }

    let h = min_height.max(1).next_power_of_two();
    let w = ZKeyCols::<u8>::width();
    let mut flat = vec![F::ZERO; h * w];
    let mut idx = 0usize;
    for v in [
        row.on,
        row.layer_is_z1,
        row.slot1_en,
        row.c_is_z1[0],
        row.c_is_z1[1],
        row.sel_z0_0,
        row.sel_z1_0,
        row.sel_z_0,
        row.sel_z1_1,
        row.sel_z_1,
    ] {
        flat[idx] = v;
        idx += 1;
    }
    for s in 0..2 {
        flat[idx..idx + DIGEST_SIZE].copy_from_slice(&row.child_vk[s]);
        idx += DIGEST_SIZE;
    }
    for s in 0..2 {
        flat[idx..idx + DIGEST_SIZE].copy_from_slice(&row.child_pre[s]);
        idx += DIGEST_SIZE;
    }
    for s in 0..2 {
        flat[idx..idx + 32].copy_from_slice(&row.child_pv0_upper[s]);
        idx += 32;
    }
    debug_assert_eq!(idx, w);
    Ok(RowMajorMatrix::new(flat, w))
}

/// Generate `ZStatementAir` trace for one node.
///
/// - Enforces strict arity (`child1.is_some() == op.is_binary()`) and `Z1 => Identity`.
/// - For `Rearrange` / `OpenWeaken`, `transformed_after` MUST supply the actual output root
///   computed by the statement witness (`ZItemAir`/`ZPathAir` or `ZBranchAir`/`ZEntryAir`/`ZCopyAir`).
/// - For `JoinEmpty`, also appends the 2 Davies-Meyer compression inputs into `compress_inputs`
///   when `Some`.
pub fn generate_z_statement_trace(
    layer_is_z1: bool,
    op: ZOp,
    child0: (Digest, Digest),
    child1: Option<(Digest, Digest)>,
    transformed_after: Option<Digest>,
    mut compress_inputs: Option<&mut Vec<[F; openvm_poseidon2_air::POSEIDON2_WIDTH]>>,
    min_height: usize,
) -> Result<(RowMajorMatrix<F>, [F; Z_STATEMENT_PV_LEN])> {
    if layer_is_z1 {
        ensure!(op == ZOp::Identity, "Z1 only supports Identity");
    }
    if op.is_binary() {
        ensure!(child1.is_some(), "binary op {op:?} requires child 1");
    } else {
        ensure!(child1.is_none(), "unary op {op:?} must not receive child 1");
    }
    let (b0, a0) = child0;
    let (b1, a1) = child1.unwrap_or(([F::ZERO; 8], [F::ZERO; 8]));
    let empty_d = vlean_hash::empty();

    let (before, after, join_mid) = match op {
        ZOp::Identity => {
            ensure!(
                transformed_after.is_none(),
                "Identity must not supply transformed_after"
            );
            (b0, a0, [F::ZERO; 8])
        }
        ZOp::JoinEmpty => {
            ensure!(
                transformed_after.is_none(),
                "JoinEmpty derives after from node(a0, a1)"
            );
            ensure!(
                b0 == empty_d && b1 == empty_d,
                "JoinEmpty requires EMPTY starts"
            );
            let mid_start: Digest = hash_start(tag::NODE);
            let hasher = vlean_zk_verify::transcript::Poseidon2MerkleHasher::new();
            let raw_mid = hasher.compress(mid_start, a0);
            let mid: Digest = from_fn(|i| raw_mid[i] + mid_start[i]);
            let after = vlean_hash::node(&a0, &a1);
            if let Some(ref mut ci) = compress_inputs {
                let mut inp0 = [F::ZERO; openvm_poseidon2_air::POSEIDON2_WIDTH];
                inp0[..DIGEST_SIZE].copy_from_slice(&mid_start);
                inp0[DIGEST_SIZE..].copy_from_slice(&a0);
                ci.push(inp0);
                let mut inp1 = [F::ZERO; openvm_poseidon2_air::POSEIDON2_WIDTH];
                inp1[..DIGEST_SIZE].copy_from_slice(&mid);
                inp1[DIGEST_SIZE..].copy_from_slice(&a1);
                ci.push(inp1);
            }
            (empty_d, after, mid)
        }
        ZOp::Replace => {
            ensure!(
                transformed_after.is_none(),
                "Replace derives after from child 1"
            );
            ensure!(a0 == b1, "Replace requires a0 == b1");
            (b0, a1, [F::ZERO; 8])
        }
        ZOp::Rearrange => {
            ensure!(b0 == empty_d, "Rearrange requires EMPTY start");
            let out = transformed_after
                .ok_or_else(|| eyre::eyre!("Rearrange requires transformed_after root"))?;
            (empty_d, out, [F::ZERO; 8])
        }
        ZOp::OpenWeaken => {
            let out = transformed_after
                .ok_or_else(|| eyre::eyre!("OpenWeaken requires transformed_after root"))?;
            (b0, out, [F::ZERO; 8])
        }
    };

    let mut pvs = [F::ZERO; Z_STATEMENT_PV_LEN];
    pvs[..8].copy_from_slice(&before);
    pvs[8..].copy_from_slice(&after);

    let h = min_height.max(1).next_power_of_two();
    let w = ZStatementCols::<u8>::width();
    let mut flat = vec![F::ZERO; h * w];
    let mut idx = 0usize;
    for v in [
        F::ONE,
        F::from_bool(layer_is_z1),
        F::from_bool(op == ZOp::Identity),
        F::from_bool(op == ZOp::JoinEmpty),
        F::from_bool(op == ZOp::Replace),
        F::from_bool(op == ZOp::Rearrange),
        F::from_bool(op == ZOp::OpenWeaken),
        F::from_bool(op.is_binary()),
    ] {
        flat[idx] = v;
        idx += 1;
    }
    for d in [b0, a0, b1, a1, join_mid] {
        flat[idx..idx + DIGEST_SIZE].copy_from_slice(&d);
        idx += DIGEST_SIZE;
    }
    debug_assert_eq!(idx, w);
    Ok((RowMajorMatrix::new(flat, w), pvs))
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use openvm_stark_backend::AirRef;
    use openvm_stark_sdk::config::baby_bear_poseidon2::BabyBearPoseidon2Config as SC;
    use vlean_zk_prove::{
        extract::{eval_row_base_raw, extract_air_vk},
        salted_merkle::{os_rng, random_f},
    };

    use super::*;

    fn rand_digest(rng: &mut rand::rngs::StdRng) -> Digest {
        from_fn(|_| random_f(rng))
    }

    #[test]
    fn test_z_key_and_statement_all_modes_and_mixed_children() {
        let mut rng = os_rng().expect("os rng");
        let mut full_pvs = [F::ZERO; Z_KEY_PV_LEN];
        for x in &mut full_pvs {
            *x = random_f(&mut rng);
        }
        let mut z1_pvs = [F::ZERO; Z_KEY_PV_LEN];
        z1_pvs[..16].copy_from_slice(&full_pvs[..16]);

        let key_air: AirRef<SC> = Arc::new(ZKeyAir {
            layer_flag_bus: LayerFlagBus::new(0),
            stmt_binary_bus: StatementBinaryBus::new(1),
            child_enable_bus: ChildEnableBus::new(2),
            child_key_bus: ChildKeyBus::new(3),
            child_pv_bus: ChildPvLookupBus::new(4),
        });
        let stmt_air: AirRef<SC> = Arc::new(ZStatementAir {
            layer_flag_bus: LayerFlagBus::new(0),
            stmt_binary_bus: StatementBinaryBus::new(1),
            child_pv_bus: ChildPvLookupBus::new(4),
            poseidon2_compress_bus: Poseidon2CompressBus::new(5),
            rearrange_bus: RearrangeBus::new(6),
            weaken_pair_bus: WeakenPairBus::new(7),
        });
        let key_vk = extract_air_vk(0, &key_air, 1, 1, 128, None).expect("key vk");
        let stmt_vk = extract_air_vk(1, &stmt_air, 1, 1, 128, None).expect("stmt vk");

        // Test Z1 (unary Z0), Z mixed (Z1, Z), Z mixed (Z, Z1), Z homogeneous (Z, Z) & (Z1, Z1)!
        let cases = [
            (true, ZOp::Identity, ChildKind::Z0, None, z1_pvs),
            (
                false,
                ZOp::JoinEmpty,
                ChildKind::Z1,
                Some(ChildKind::Z),
                full_pvs,
            ),
            (
                false,
                ZOp::Replace,
                ChildKind::Z,
                Some(ChildKind::Z1),
                full_pvs,
            ),
            (
                false,
                ZOp::JoinEmpty,
                ChildKind::Z,
                Some(ChildKind::Z),
                full_pvs,
            ),
            (
                false,
                ZOp::Replace,
                ChildKind::Z1,
                Some(ChildKind::Z1),
                full_pvs,
            ),
        ];
        let empty_d = vlean_hash::empty();
        for (is_z1, op, k0, k1, pvs) in cases {
            let kt = generate_z_key_trace(is_z1, op, k0, k1, &pvs, 1).expect("key trace");
            let vals = eval_row_base_raw(
                &key_vk,
                &[],
                &kt.values,
                &pvs,
                0,
                0,
                F::ONE,
                F::ONE,
                F::ZERO,
            );
            for (ci, &cid) in key_vk.constraints.iter().enumerate() {
                assert_eq!(
                    vals[cid],
                    F::ZERO,
                    "key cstr {ci} failed for ({is_z1}, {op:?})"
                );
            }

            let a0 = rand_digest(&mut rng);
            let a1 = rand_digest(&mut rng);
            let (c0, c1) = match op {
                ZOp::JoinEmpty => ((empty_d, a0), Some((empty_d, a1))),
                ZOp::Replace => ((rand_digest(&mut rng), a0), Some((a0, a1))),
                _ => ((rand_digest(&mut rng), a0), None),
            };
            let (st, spvs) =
                generate_z_statement_trace(is_z1, op, c0, c1, None, None, 1).expect("stmt trace");
            let svals = eval_row_base_raw(
                &stmt_vk,
                &[],
                &st.values,
                &spvs,
                0,
                0,
                F::ONE,
                F::ONE,
                F::ZERO,
            );
            for (ci, &cid) in stmt_vk.constraints.iter().enumerate() {
                assert_eq!(
                    svals[cid],
                    F::ZERO,
                    "stmt cstr {ci} failed for ({is_z1}, {op:?})"
                );
            }
        }

        // Negative test: Z1 with non-zero pv[0][16] must fail!
        let kt =
            generate_z_key_trace(true, ZOp::Identity, ChildKind::Z0, None, &z1_pvs, 1).unwrap();
        let mut bad_pvs = z1_pvs;
        bad_pvs[16] = F::ONE;
        let vals = eval_row_base_raw(
            &key_vk,
            &[],
            &kt.values,
            &bad_pvs,
            0,
            0,
            F::ONE,
            F::ONE,
            F::ZERO,
        );
        assert!(key_vk.constraints.iter().any(|&cid| vals[cid] != F::ZERO));
    }
}
