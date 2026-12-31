//! Symbolic AIR descriptions, Committed LogUp grouping, and stacked layout descriptors.

use p3_field::PrimeCharacteristicRing;
use serde::{Deserialize, Serialize};

use crate::transcript::{EF, F};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum DagNode {
    /// `(part_idx, is_next, col_idx)`: cached parts come first (`0..cached_widths.len()`),
    /// common part is `cached_widths.len()`.
    Main {
        part: usize,
        is_next: bool,
        col: usize,
    },
    Public(usize),
    First,
    Last,
    Trans,
    Const(u32),
    Add(usize, usize),
    Sub(usize, usize),
    Neg(usize),
    Mul(usize, usize),
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct InteractionDesc {
    pub message: Vec<usize>,
    pub count: usize,
    pub bus: u16,
    pub weight: u32,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct LogUpGroup {
    pub interaction_indices: Vec<usize>,
}

/// Complete verifying-key description of one AIR (always present at fixed height).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AirVk {
    pub air_id: usize,
    /// Height of the caller's unpadded live trace (power of two).
    pub live_height: usize,
    /// Effective live rows gated by `sel = 1` (`<= live_height`, `< padded_height`,
    /// with `padded_height - effective_live_height >= 64`).
    pub effective_live_height: usize,
    /// Padded trace height committed in the ZK RS code (power of two, `>= 128`).
    pub padded_height: usize,
    pub log_height: usize,
    pub cached_widths: Vec<usize>,
    pub common_width: usize,
    pub num_public_values: usize,
    pub need_rot: bool,
    pub nodes: Vec<DagNode>,
    pub constraints: Vec<usize>,
    pub interactions: Vec<InteractionDesc>,
    pub logup_groups: Vec<LogUpGroup>,
}

impl AirVk {
    #[inline]
    pub fn total_cached_width(&self) -> usize {
        self.cached_widths.iter().sum()
    }

    /// Preprocessed width committed in `pre_commit`: `[cached_cols..., sel, first, last]`.
    #[inline]
    pub fn pre_width(&self) -> usize {
        self.total_cached_width() + 3
    }

    /// Number of base-field fraction columns committed in `fraction_commit`.
    #[inline]
    pub fn fr_base_width(&self) -> usize {
        4 * self.logup_groups.len()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct StackedSliceDesc {
    pub col_idx: usize,
    pub row_idx: usize,
    pub log_height: usize,
}

/// Greedy power-of-two stacked layout for `l_skip = 0` at height `2^{m_stack}`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct StackedLayoutDesc {
    pub m_stack: usize,
    pub width: usize,
    /// `(sorted_air_idx, col_idx_within_air, slice)` in sorted descending height order.
    pub sorted_cols: Vec<(usize, usize, StackedSliceDesc)>,
}

impl StackedLayoutDesc {
    pub fn build(m_stack: usize, sorted_meta: &[(usize, usize)]) -> eyre::Result<Self> {
        let height = 1usize << m_stack;
        let mut sorted_cols = Vec::new();
        let mut col_idx = 0usize;
        let mut row_idx = 0usize;
        for (mat_idx, &(width, log_ht)) in sorted_meta.iter().enumerate() {
            if width == 0 {
                continue;
            }
            eyre::ensure!(
                log_ht <= m_stack,
                "AIR log_height {log_ht} exceeds m_stack {m_stack}"
            );
            let slice_len = 1usize << log_ht;
            for j in 0..width {
                if row_idx + slice_len > height {
                    eyre::ensure!(
                        row_idx == height,
                        "stacked layout alignment overflow at col {col_idx}"
                    );
                    col_idx += 1;
                    row_idx = 0;
                }
                sorted_cols.push((
                    mat_idx,
                    j,
                    StackedSliceDesc {
                        col_idx,
                        row_idx,
                        log_height: log_ht,
                    },
                ));
                row_idx += slice_len;
            }
        }
        let width = col_idx + usize::from(row_idx != 0);
        Ok(Self {
            m_stack,
            width,
            sorted_cols,
        })
    }
}

/// Evaluate symbolic DAG in `EF` on a single point `(pre_cur, pre_nxt, main_cur, main_nxt)`.
#[inline]
pub fn eval_dag_ef(
    nodes: &[DagNode],
    publics: &[F],
    cached_len: usize,
    num_cached_parts: usize,
    pre_cur: &[EF],
    pre_nxt: &[EF],
    main_cur: &[EF],
    main_nxt: &[EF],
    out: &mut Vec<EF>,
) {
    out.clear();
    let sel_cur = pre_cur[cached_len];
    let first_cur = pre_cur[cached_len + 1];
    let last_cur = pre_cur[cached_len + 2];
    let trans_cur = sel_cur - last_cur;
    for node in nodes {
        let v = match *node {
            DagNode::Main { part, is_next, col } => {
                if part < num_cached_parts {
                    if is_next {
                        pre_nxt[col]
                    } else {
                        pre_cur[col]
                    }
                } else if is_next {
                    main_nxt[col]
                } else {
                    main_cur[col]
                }
            }
            DagNode::Public(i) => EF::from(publics[i]),
            DagNode::First => first_cur,
            DagNode::Last => last_cur,
            DagNode::Trans => trans_cur,
            DagNode::Const(c) => EF::from(F::from_u32(c)),
            DagNode::Add(x, y) => out[x] + out[y],
            DagNode::Sub(x, y) => out[x] - out[y],
            DagNode::Neg(x) => -out[x],
            DagNode::Mul(x, y) => out[x] * out[y],
        };
        out.push(v);
    }
}

#[inline]
pub fn eval_interaction_denom_num(
    it: &InteractionDesc,
    node_vals: &[EF],
    alpha: EF,
    beta_pows: &[EF],
) -> (EF, EF) {
    let num = node_vals[it.count];
    let mut acc = EF::ZERO;
    for (k, &m) in it.message.iter().enumerate() {
        acc += node_vals[m] * beta_pows[k];
    }
    acc += (EF::from_u16(it.bus) + EF::ONE) * beta_pows[it.message.len()];
    (alpha - acc, num)
}

/// Evaluate Committed LogUp group residual `R_G = fr_G * prod_l d_l - sum_l nu_l * prod_{j!=l} d_j`.
#[inline]
pub fn eval_group_rg(
    group: &LogUpGroup,
    interactions: &[InteractionDesc],
    node_vals: &[EF],
    fr_val: EF,
    alpha: EF,
    beta_pows: &[EF],
) -> EF {
    let k = group.interaction_indices.len();
    debug_assert!(k <= 8);
    let mut ds = [EF::ZERO; 8];
    let mut ns = [EF::ZERO; 8];
    for (idx, &ii) in group.interaction_indices.iter().enumerate() {
        let (d, n) = eval_interaction_denom_num(&interactions[ii], node_vals, alpha, beta_pows);
        ds[idx] = d;
        ns[idx] = n;
    }
    let mut prod_all = EF::ONE;
    for &d in ds.iter().take(k) {
        prod_all *= d;
    }
    let mut rhs = EF::ZERO;
    for i in 0..k {
        let mut p = ns[i];
        for (j, &dj) in ds.iter().take(k).enumerate() {
            if j != i {
                p *= dj;
            }
        }
        rhs += p;
    }
    fr_val * prod_all - rhs
}
