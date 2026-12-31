//! Extract symbolic AIR DAGs, Committed LogUp groups, and stacked matrices from `AirRef<SC>`.

use eyre::{bail, ensure, Result};
use openvm_stark_backend::{
    air_builders::symbolic::{
        get_symbolic_builder, symbolic_variable::Entry, SymbolicConstraintsDag,
        SymbolicExpressionNode,
    },
    keygen::types::TraceWidth,
    AirRef,
};
use openvm_stark_sdk::config::baby_bear_poseidon2::BabyBearPoseidon2Config as SC;
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use p3_matrix::dense::RowMajorMatrix;
use vlean_zk_verify::{
    air::{AirVk, DagNode, InteractionDesc, LogUpGroup, StackedLayoutDesc},
    params::MAX_RG_DEG,
    transcript::F,
};

/// Simple column-major matrix storing `width` contiguous columns of length `height`.
#[derive(Clone, Debug)]
pub struct ColMajorMatrix<T> {
    pub values: Vec<T>,
    pub width: usize,
    pub height: usize,
}

impl<T: Copy> ColMajorMatrix<T> {
    pub fn new(values: Vec<T>, width: usize, height: usize) -> Self {
        assert_eq!(values.len(), width * height);
        Self {
            values,
            width,
            height,
        }
    }

    #[inline]
    pub fn column(&self, c: usize) -> &[T] {
        &self.values[c * self.height..(c + 1) * self.height]
    }
}

/// Stack height-sorted column-major matrices (`l_skip = 0`) into one matrix of height `2^{m_stack}`.
pub fn stack_matrices(
    layout: &StackedLayoutDesc,
    sorted_mats: &[&ColMajorMatrix<F>],
) -> Result<ColMajorMatrix<F>> {
    let height = 1usize << layout.m_stack;
    let width = layout.width;
    let mut values = vec![F::ZERO; width * height];
    for &(mat_idx, col_idx, slice) in &layout.sorted_cols {
        let col = sorted_mats[mat_idx].column(col_idx);
        let len = 1usize << slice.log_height;
        ensure!(
            col.len() == len,
            "stacked matrix col len {} != expected {len}",
            col.len()
        );
        let dst_off = slice.col_idx * height + slice.row_idx;
        values[dst_off..dst_off + len].copy_from_slice(col);
    }
    Ok(ColMajorMatrix::new(values, width, height))
}

/// Extract `AirVk` from an `AirRef<SC>` and fixed height metadata.
pub fn extract_air_vk(
    air_id: usize,
    air: &AirRef<SC>,
    live_height: usize,
    effective_live_height: usize,
    padded_height: usize,
    cached_mat: Option<&RowMajorMatrix<F>>,
) -> Result<AirVk> {
    ensure!(
        live_height.is_power_of_two() && padded_height.is_power_of_two(),
        "AIR {air_id}: heights must be powers of two"
    );
    ensure!(
        effective_live_height >= 1
            && effective_live_height <= live_height
            && effective_live_height + 64 <= padded_height,
        "AIR {air_id}: invalid effective_live_height={effective_live_height}, live={live_height}, padded={padded_height}"
    );
    let cached_widths = air.cached_main_widths();
    let common_width = air.common_main_width();
    ensure!(
        cached_widths.len() <= 1,
        "AIR {air_id}: expected at most 1 cached main part, got {}",
        cached_widths.len()
    );
    if cached_widths.len() == 1 {
        let cm = cached_mat.ok_or_else(|| {
            eyre::eyre!("AIR {air_id} requires a cached matrix in Circuit::cached")
        })?;
        ensure!(
            cm.width == cached_widths[0] && cm.values.len() == live_height * cached_widths[0],
            "AIR {air_id}: cached matrix shape mismatch"
        );
    } else {
        ensure!(
            cached_mat.is_none(),
            "AIR {air_id}: unexpected cached matrix for AIR without cached columns"
        );
    }

    let width = TraceWidth {
        preprocessed: None,
        cached_mains: cached_widths.clone(),
        common_main: common_width,
    };
    let symbolic_builder = get_symbolic_builder(air.as_ref(), &width);
    let num_public_values = symbolic_builder.num_public_values();
    let symbolic_constraints = symbolic_builder.constraints();
    ensure!(
        !symbolic_constraints.constraints.is_empty()
            || !symbolic_constraints.interactions.is_empty(),
        "AIR {air_id}: has no constraints or interactions"
    );
    let max_cstr_deg = symbolic_constraints.max_constraint_degree();
    ensure!(
        max_cstr_deg <= MAX_RG_DEG,
        "AIR {air_id}: constraint degree {max_cstr_deg} exceeds MAX_RG_DEG={MAX_RG_DEG}"
    );

    let dag = SymbolicConstraintsDag::from(symbolic_constraints);
    let max_rot = dag.constraints.max_rotation();
    ensure!(
        max_rot <= 1,
        "AIR {air_id}: rotation > 1 unsupported ({max_rot})"
    );
    let need_rot = max_rot == 1;

    let mut nodes = Vec::with_capacity(dag.constraints.nodes.len());
    for n in &dag.constraints.nodes {
        let dn = match *n {
            SymbolicExpressionNode::Variable(v) => match v.entry {
                Entry::Main { part_index, offset } => {
                    ensure!(offset <= 1, "AIR {air_id}: offset {offset} > 1");
                    DagNode::Main {
                        part: part_index,
                        is_next: offset == 1,
                        col: v.index,
                    }
                }
                Entry::Public => DagNode::Public(v.index),
                other => bail!("AIR {air_id}: unsupported symbolic entry {other:?}"),
            },
            SymbolicExpressionNode::IsFirstRow => DagNode::First,
            SymbolicExpressionNode::IsLastRow => DagNode::Last,
            SymbolicExpressionNode::IsTransition => DagNode::Trans,
            SymbolicExpressionNode::Constant(c) => DagNode::Const(c.as_canonical_u32()),
            SymbolicExpressionNode::Add {
                left_idx,
                right_idx,
                ..
            } => DagNode::Add(left_idx, right_idx),
            SymbolicExpressionNode::Sub {
                left_idx,
                right_idx,
                ..
            } => DagNode::Sub(left_idx, right_idx),
            SymbolicExpressionNode::Neg { idx, .. } => DagNode::Neg(idx),
            SymbolicExpressionNode::Mul {
                left_idx,
                right_idx,
                ..
            } => DagNode::Mul(left_idx, right_idx),
        };
        nodes.push(dn);
    }

    let constraints = dag.constraints.constraint_idx.clone();
    let interactions: Vec<InteractionDesc> = dag
        .interactions
        .iter()
        .map(|it| {
            ensure!(
                !it.message.is_empty() && it.message.len() <= 127,
                "AIR {air_id}: interaction message length {} out of range 1..=127",
                it.message.len()
            );
            Ok(InteractionDesc {
                message: it.message.clone(),
                count: it.count,
                bus: it.bus_index,
                weight: it.count_weight,
            })
        })
        .collect::<Result<Vec<_>>>()?;

    let logup_groups = compute_logup_groups(&nodes, &interactions, MAX_RG_DEG)?;

    Ok(AirVk {
        air_id,
        live_height,
        effective_live_height,
        padded_height,
        log_height: padded_height.trailing_zeros() as usize,
        cached_widths,
        common_width,
        num_public_values,
        need_rot,
        nodes,
        constraints,
        interactions,
        logup_groups,
    })
}

/// Degree-aware bin packing of interactions into Committed LogUp groups with `deg(R_G) <= max_rg_deg`.
pub fn compute_logup_groups(
    nodes: &[DagNode],
    interactions: &[InteractionDesc],
    max_rg_deg: usize,
) -> Result<Vec<LogUpGroup>> {
    let mut degs = Vec::with_capacity(nodes.len());
    for n in nodes {
        let d = match *n {
            DagNode::Const(_) | DagNode::Public(_) => 0,
            DagNode::Main { .. } | DagNode::First | DagNode::Last | DagNode::Trans => 1,
            DagNode::Neg(x) => degs[x],
            DagNode::Add(x, y) | DagNode::Sub(x, y) => degs[x].max(degs[y]),
            DagNode::Mul(x, y) => degs[x] + degs[y],
        };
        degs.push(d);
    }

    let mut items: Vec<(usize, usize, usize)> = interactions
        .iter()
        .enumerate()
        .map(|(idx, it)| {
            let dm = it.message.iter().map(|&m| degs[m]).max().unwrap_or(0);
            let dc = degs[it.count];
            (dm, dc, idx)
        })
        .collect();
    items.sort_by(|a, b| b.0.cmp(&a.0).then(b.1.cmp(&a.1)).then(a.2.cmp(&b.2)));

    let mut groups: Vec<Vec<(usize, usize, usize)>> = Vec::new();
    for item in items {
        let mut placed = false;
        for g in &mut groups {
            if g.len() >= 8 {
                continue;
            }
            let sdm: usize = g.iter().map(|x| x.0).sum::<usize>() + item.0;
            let ok_fr = 1 + sdm <= max_rg_deg;
            let ok_num = g
                .iter()
                .chain(core::iter::once(&item))
                .all(|x| x.1 + (sdm - x.0) <= max_rg_deg);
            if ok_fr && ok_num {
                g.push(item);
                placed = true;
                break;
            }
        }
        if !placed {
            ensure!(
                1 + item.0 <= max_rg_deg && item.1 <= max_rg_deg,
                "interaction {} exceeds max_rg_deg={max_rg_deg} (dm={}, dc={})",
                item.2,
                item.0,
                item.1
            );
            groups.push(vec![item]);
        }
    }

    Ok(groups
        .into_iter()
        .map(|g| LogUpGroup {
            interaction_indices: g.into_iter().map(|x| x.2).collect(),
        })
        .collect())
}

/// Evaluate an AIR's DAG on one unpadded row `(cur_r, nxt_r)` directly from row-major traces.
pub fn eval_row_base_raw(
    a: &AirVk,
    cached_vals: &[F],
    common_vals: &[F],
    public_values: &[F],
    cur_r: usize,
    nxt_r: usize,
    is_first: F,
    is_last: F,
    is_trans: F,
) -> Vec<F> {
    let wc = a.total_cached_width();
    let wm = a.common_width;
    let num_cached_parts = a.cached_widths.len();
    let mut out: Vec<F> = Vec::with_capacity(a.nodes.len());
    for node in &a.nodes {
        let v = match *node {
            DagNode::Main { part, is_next, col } => {
                let r = if is_next { nxt_r } else { cur_r };
                if part < num_cached_parts {
                    cached_vals[r * wc + col]
                } else {
                    common_vals[r * wm + col]
                }
            }
            DagNode::Public(i) => public_values[i],
            DagNode::First => is_first,
            DagNode::Last => is_last,
            DagNode::Trans => is_trans,
            DagNode::Const(c) => F::from_u32(c),
            DagNode::Add(x, y) => out[x] + out[y],
            DagNode::Sub(x, y) => out[x] - out[y],
            DagNode::Neg(x) => -out[x],
            DagNode::Mul(x, y) => out[x] * out[y],
        };
        out.push(v);
    }
    out
}

/// Verify at prove time that a witness trace satisfies the `ReuseTrailing` precondition for an AIR
/// whose VK pins `effective_live_height < live_height`.
///
/// Checks:
/// 1. Trailing rows `[h_eff - 1 .. live_height)` are identical in `common_vals` (and `cached_vals`),
/// 2. Every interaction has `count == 0` on the trailing dummy row (so dropping them preserves bus sums),
/// 3. All constraints vanish on `h_eff - 1` when wrapping to `row[0]`.
pub fn check_trailing_dummy_rows(
    a: &AirVk,
    cached_vals: &[F],
    common_vals: &[F],
    public_values: &[F],
) -> Result<()> {
    let h = a.live_height;
    let h_eff = a.effective_live_height;
    if h_eff == h {
        return Ok(());
    }
    ensure!(
        h_eff >= 2 && h_eff < h,
        "AIR {}: invalid reused h_eff={h_eff} vs live_height={h}",
        a.air_id
    );
    let wm = a.common_width;
    let last_m = &common_vals[(h - 1) * wm..h * wm];
    for r in (h_eff - 1)..(h - 1) {
        ensure!(
            &common_vals[r * wm..(r + 1) * wm] == last_m,
            "AIR {}: witness overflows pinned effective_live_height={h_eff} at row {r}",
            a.air_id
        );
    }
    let wc = a.total_cached_width();
    if wc > 0 {
        let last_c = &cached_vals[(h - 1) * wc..h * wc];
        for r in (h_eff - 1)..(h - 1) {
            ensure!(
                &cached_vals[r * wc..(r + 1) * wc] == last_c,
                "AIR {}: cached table differs in trailing window at row {r}",
                a.air_id
            );
        }
    }

    let dummy_trans = eval_row_base_raw(
        a,
        cached_vals,
        common_vals,
        public_values,
        h - 2,
        h - 1,
        F::ZERO,
        F::ZERO,
        F::ONE,
    );
    let dummy_last = eval_row_base_raw(
        a,
        cached_vals,
        common_vals,
        public_values,
        h - 1,
        0,
        F::ZERO,
        F::ONE,
        F::ZERO,
    );
    for (ii, it) in a.interactions.iter().enumerate() {
        ensure!(
            dummy_trans[it.count] == F::ZERO && dummy_last[it.count] == F::ZERO,
            "AIR {}: trailing dummy row has non-zero interaction {ii} count",
            a.air_id
        );
    }

    for (ci, &cid) in a.constraints.iter().enumerate() {
        ensure!(
            dummy_trans[cid] == F::ZERO,
            "AIR {}: trailing dummy transition constraint {ci} failed",
            a.air_id
        );
        ensure!(
            dummy_last[cid] == F::ZERO,
            "AIR {}: trailing dummy last-row constraint {ci} failed",
            a.air_id
        );
    }

    let new_last = eval_row_base_raw(
        a,
        cached_vals,
        common_vals,
        public_values,
        h_eff - 1,
        0,
        F::ZERO,
        F::ONE,
        F::ZERO,
    );
    for (ci, &cid) in a.constraints.iter().enumerate() {
        ensure!(
            new_last[cid] == F::ZERO,
            "AIR {}: boundary constraint {ci} fails at reused last row {}",
            a.air_id,
            h_eff - 1
        );
    }
    Ok(())
}
