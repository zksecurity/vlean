//! Witness builder for K: an untrusted toy "tracer" plus trace generation.
//!
//! Honest methods build a correct derivation. `*_raw` methods push rows without any check; the
//! negative tests use them to build derivations the circuit must reject.

use std::{borrow::BorrowMut, collections::HashMap};

use openvm_stark_backend::keygen::types::MultiStarkVerifyingKey;
use openvm_stark_sdk::config::baby_bear_poseidon2::poseidon2_compress_with_capacity;
use p3_field::{Field, PrimeCharacteristicRing};
use p3_matrix::dense::RowMajorMatrix;

use super::{
    air_id, airs::*, bus, circuit::KernelCircuit, kind, N_EXPR_AIRS, RANGE_BITS, TAG_LEAF, TAG_NODE,
};
use crate::{
    interactions::{
        assign_multiplicities, collect_lookups, messages_on_bus, LookupCounts, Trace, Traces,
    },
    F, SC,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Node {
    BVar(u32),
    Const(u32),
    App(u32, u32),
    Lam(u32, u32),
}

impl Node {
    fn is_leaf(&self) -> bool {
        matches!(self, Node::BVar(_) | Node::Const(_))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RedFact {
    pub e: u32,
    pub out: u32,
    pub rank: u32,
}

#[derive(Clone, Copy, Debug)]
pub struct StoreRow {
    pub valid: bool,
    pub seq: u32,
    pub node: Node,
}

#[derive(Clone, Copy, Debug)]
pub enum InstRule {
    Skip,
    Var,
    App,
    Lam,
}

#[derive(Clone, Copy, Debug)]
pub struct InstRow {
    pub rule: InstRule,
    pub e: u32,
    pub x: u32,
    pub k: u32,
    pub out: u32,
}

#[derive(Clone, Copy, Debug)]
pub struct BetaRow {
    pub valid: bool,
    pub fact: RedFact,
}

#[derive(Clone, Copy, Debug)]
pub enum StepRow {
    Trans {
        fact: RedFact,
        mid: u32,
        q1: u32,
        q2: u32,
    },
    Head {
        fact: RedFact,
        f: u32,
        a: u32,
        f2: u32,
        q1: u32,
    },
    Delta {
        fact: RedFact,
        slot: u32,
        q1: u32,
    },
}

#[derive(Clone, Copy, Debug)]
pub struct ImportRow {
    pub valid: bool,
    pub slot: u32,
    pub value: u32,
}

#[derive(Clone, Debug, Default)]
pub struct Builder {
    next_seq: u32,
    pub leaf: Vec<StoreRow>,
    pub node: Vec<StoreRow>,
    info: HashMap<u32, (Node, u32)>,
    dedup: HashMap<Node, u32>,
    inst_memo: HashMap<(u32, u32, u32), u32>,
    pub inst: Vec<InstRow>,
    pub beta: Vec<BetaRow>,
    pub step: Vec<StepRow>,
    pub imports: Vec<ImportRow>,
    import_value: HashMap<u32, u32>,
    pub exports: Vec<RedFact>,
}

pub fn id_of(seq: u32, tag: u32) -> u32 {
    seq * N_EXPR_AIRS + tag
}

impl Builder {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn node_of(&self, id: u32) -> Node {
        self.info[&id].0
    }

    pub fn lbr(&self, id: u32) -> u32 {
        self.info[&id].1
    }

    fn compute_lbr(&self, node: Node) -> u32 {
        match node {
            Node::BVar(i) => i + 1,
            Node::Const(_) => 0,
            Node::App(f, a) => self.lbr(f).max(self.lbr(a)),
            Node::Lam(t, b) => self.lbr(t).max(self.lbr(b).saturating_sub(1)),
        }
    }

    /// Adds a store row with an explicit sequence number, without deduplication or ordering
    /// checks.
    pub fn store_raw(&mut self, seq: u32, node: Node) -> u32 {
        let lbr = self.compute_lbr(node);
        let row = StoreRow {
            valid: true,
            seq,
            node,
        };
        let id = if node.is_leaf() {
            self.leaf.push(row);
            id_of(seq, TAG_LEAF)
        } else {
            self.node.push(row);
            id_of(seq, TAG_NODE)
        };
        self.next_seq = self.next_seq.max(seq + 1);
        self.info.insert(id, (node, lbr));
        id
    }

    fn intern(&mut self, node: Node) -> u32 {
        if let Some(&id) = self.dedup.get(&node) {
            return id;
        }
        let seq = self.next_seq;
        let id = self.store_raw(seq, node);
        self.dedup.insert(node, id);
        id
    }

    pub fn bvar(&mut self, i: u32) -> u32 {
        self.intern(Node::BVar(i))
    }
    pub fn cnst(&mut self, slot: u32) -> u32 {
        self.intern(Node::Const(slot))
    }
    pub fn app(&mut self, f: u32, a: u32) -> u32 {
        self.intern(Node::App(f, a))
    }
    pub fn lam(&mut self, t: u32, b: u32) -> u32 {
        self.intern(Node::Lam(t, b))
    }

    /// `Inst(e, x, k)`, memoised. Panics when no rule applies (a bound variable above k).
    pub fn inst(&mut self, e: u32, x: u32, k: u32) -> u32 {
        if let Some(&out) = self.inst_memo.get(&(e, x, k)) {
            return out;
        }
        let (rule, out) = if self.lbr(e) <= k {
            (InstRule::Skip, e)
        } else {
            match self.node_of(e) {
                Node::BVar(j) if j == k => (InstRule::Var, x),
                Node::BVar(j) => panic!("Inst: bound variable {j} above {k}"),
                Node::Const(_) => unreachable!("constants have lbr 0"),
                Node::App(f, a) => {
                    let f2 = self.inst(f, x, k);
                    let a2 = self.inst(a, x, k);
                    (InstRule::App, self.app(f2, a2))
                }
                Node::Lam(t, b) => {
                    let t2 = self.inst(t, x, k);
                    let b2 = self.inst(b, x, k + 1);
                    (InstRule::Lam, self.lam(t2, b2))
                }
            }
        };
        self.inst.push(InstRow { rule, e, x, k, out });
        self.inst_memo.insert((e, x, k), out);
        out
    }

    pub fn import(&mut self, slot: u32, value: u32) {
        self.imports.push(ImportRow {
            valid: true,
            slot,
            value,
        });
        self.import_value.insert(slot, value);
    }

    pub fn beta(&mut self, e: u32) -> RedFact {
        let Node::App(f, a) = self.node_of(e) else {
            panic!("beta: not an application")
        };
        let Node::Lam(_, b) = self.node_of(f) else {
            panic!("beta: head is not a lambda")
        };
        let out = self.inst(b, a, 0);
        let fact = RedFact { e, out, rank: 1 };
        self.beta.push(BetaRow { valid: true, fact });
        fact
    }

    pub fn delta(&mut self, e: u32) -> RedFact {
        let Node::Const(slot) = self.node_of(e) else {
            panic!("delta: not a constant")
        };
        let out = self.import_value[&slot];
        let fact = RedFact { e, out, rank: 1 };
        self.step.push(StepRow::Delta { fact, slot, q1: 0 });
        fact
    }

    pub fn head(&mut self, e: u32, prem: RedFact) -> RedFact {
        let Node::App(f, a) = self.node_of(e) else {
            panic!("head: not an application")
        };
        assert_eq!(f, prem.e);
        let out = self.app(prem.out, a);
        let fact = RedFact {
            e,
            out,
            rank: prem.rank + 1,
        };
        self.step.push(StepRow::Head {
            fact,
            f,
            a,
            f2: prem.out,
            q1: prem.rank,
        });
        fact
    }

    pub fn trans(&mut self, p1: RedFact, p2: RedFact) -> RedFact {
        assert_eq!(p1.out, p2.e);
        let fact = RedFact {
            e: p1.e,
            out: p2.out,
            rank: p1.rank.max(p2.rank) + 1,
        };
        self.step.push(StepRow::Trans {
            fact,
            mid: p1.out,
            q1: p1.rank,
            q2: p2.rank,
        });
        fact
    }

    pub fn export(&mut self, fact: RedFact) {
        self.exports.push(fact);
    }

    // ---- raw rows for negative tests ----

    pub fn trans_raw(&mut self, fact: RedFact, mid: u32, q1: u32, q2: u32) {
        self.step.push(StepRow::Trans { fact, mid, q1, q2 });
    }

    pub fn beta_raw(&mut self, valid: bool, fact: RedFact) {
        self.beta.push(BetaRow { valid, fact });
    }

    // ---- trace generation ----

    /// Fills every column except multiplicities, runs `hook` (negative tests tamper with the
    /// traces here), then builds the Poseidon2 table from the looked-up compressions and assigns
    /// all provider multiplicities from the AIRs' own interactions. Returns the traces and the
    /// lookups that no row provides (empty for an honest derivation).
    pub fn build_traces(
        &self,
        circuit: &KernelCircuit,
        vk: &MultiStarkVerifyingKey<SC>,
        hook: impl FnOnce(&mut Traces),
    ) -> (Traces, LookupCounts) {
        let mut traces: Traces = vec![None; circuit.num_airs()];
        traces[air_id::RANGE] = Some(range_trace());
        traces[air_id::IMPORT] = Some(self.import_trace());
        traces[air_id::EXPORT] = Some(self.export_trace());
        traces[air_id::EXPR_LEAF] = self.leaf_trace();
        traces[air_id::EXPR_NODE] = self.node_trace();
        traces[air_id::INST] = self.inst_trace();
        traces[air_id::RED_BETA] = self.beta_trace();
        traces[air_id::RED_STEP] = self.step_trace();
        for i in 0..circuit.num_pad_airs {
            traces[air_id::FIRST_PAD + i] = Some(pad_trace());
        }
        hook(&mut traces);

        let mut counts = collect_lookups(vk, &traces);
        let mut inputs: Vec<[F; 16]> = messages_on_bus(&counts, bus::P2_COMPRESS)
            .into_iter()
            .map(|m| m[..16].try_into().unwrap())
            .collect();
        inputs.sort_by_key(|s| s.map(|x| x.as_canonical_u32_alias()));
        traces[air_id::POSEIDON2] = poseidon2_trace(circuit, inputs);
        assign_multiplicities(vk, &mut traces, &mut counts);
        (traces, counts)
    }

    fn leaf_trace(&self) -> Option<Trace> {
        store_trace::<ExprLeafCols<F>>(
            &self.leaf,
            |row, cols| {
                let (is_bvar, f1) = match row.node {
                    Node::BVar(i) => (true, i),
                    Node::Const(s) => (false, s),
                    _ => unreachable!(),
                };
                cols.is_bvar = F::from_bool(is_bvar);
                cols.f1 = F::from_u32(f1);
            },
            |cols, valid, has_next, seq| {
                cols.valid = valid;
                cols.has_next = has_next;
                cols.seq = seq;
            },
        )
    }

    fn msg(&self, id: u32) -> [F; 5] {
        let (node, lbr) = self.info[&id];
        let (k, x, y) = match node {
            Node::BVar(i) => (kind::BVAR, i, 0),
            Node::Const(s) => (kind::CONST, s, 0),
            Node::App(f, a) => (kind::APP, f, a),
            Node::Lam(t, b) => (kind::LAM, t, b),
        };
        [id, k, x, y, lbr].map(F::from_u32)
    }

    fn node_trace(&self) -> Option<Trace> {
        store_trace::<ExprNodeCols<F>>(
            &self.node,
            |row, cols| {
                let (is_lam, f1, f2) = match row.node {
                    Node::App(f, a) => (false, f, a),
                    Node::Lam(t, b) => (true, t, b),
                    _ => unreachable!(),
                };
                let [_, k1, x1, y1, l1] = self.msg(f1);
                let [_, k2, x2, y2, l2] = self.msg(f2);
                cols.is_lam = F::from_bool(is_lam);
                cols.f1 = F::from_u32(f1);
                cols.f2 = F::from_u32(f2);
                (cols.k1, cols.x1, cols.y1, cols.l1) = (k1, x1, y1, l1);
                (cols.k2, cols.x2, cols.y2, cols.l2) = (k2, x2, y2, l2);
                let l2u = self.lbr(f2);
                cols.nz2 = F::from_bool(l2u != 0);
                cols.inv2 = if l2u != 0 { l2.inverse() } else { F::ZERO };
                let lb2 = if is_lam { l2u.saturating_sub(1) } else { l2u };
                cols.lb2 = F::from_u32(lb2);
                cols.sel = F::from_bool(self.lbr(f1) >= lb2);
            },
            |cols, valid, has_next, seq| {
                cols.valid = valid;
                cols.has_next = has_next;
                cols.seq = seq;
            },
        )
    }

    fn inst_trace(&self) -> Option<Trace> {
        rows_trace::<InstCols<F>, _>(&self.inst, |r, c| {
            c.valid = F::ONE;
            match r.rule {
                InstRule::Skip => c.s_skip = F::ONE,
                InstRule::Var => c.s_var = F::ONE,
                InstRule::App => c.s_app = F::ONE,
                InstRule::Lam => c.s_lam = F::ONE,
            }
            c.e = F::from_u32(r.e);
            c.x = F::from_u32(r.x);
            c.k = F::from_u32(r.k);
            c.out = F::from_u32(r.out);
            let [_, ke, c1, c2, le] = self.msg(r.e);
            (c.ke, c.c1, c.c2, c.le) = (ke, c1, c2, le);
            if matches!(r.rule, InstRule::App | InstRule::Lam) {
                let k2 = r.k + matches!(r.rule, InstRule::Lam) as u32;
                let r1 = self.inst_memo[&(c1.as_canonical_u32_alias(), r.x, r.k)];
                let r2 = self.inst_memo[&(c2.as_canonical_u32_alias(), r.x, k2)];
                c.r1 = F::from_u32(r1);
                c.r2 = F::from_u32(r2);
                c.lo = F::from_u32(self.lbr(r.out));
            }
        })
    }

    fn beta_trace(&self) -> Option<Trace> {
        rows_trace::<RedBetaCols<F>, _>(&self.beta, |r, c| {
            c.valid = F::from_bool(r.valid);
            c.e = F::from_u32(r.fact.e);
            c.out = F::from_u32(r.fact.out);
            c.rank = F::from_u32(r.fact.rank);
            // Store data, when the subject has the expected shape (raw rows may not).
            if let Some(&(Node::App(f, a), _)) = self.info.get(&r.fact.e) {
                c.f = F::from_u32(f);
                c.a = F::from_u32(a);
                if let Some(&(Node::Lam(t, b), lf)) = self.info.get(&f) {
                    c.ta = F::from_u32(t);
                    c.b = F::from_u32(b);
                    c.lf = F::from_u32(lf);
                }
                let [_, ka, a1, a2, _] = self.msg(a);
                (c.ka, c.a1, c.a2) = (ka, a1, a2);
            }
        })
    }

    fn step_trace(&self) -> Option<Trace> {
        rows_trace::<RedStepCols<F>, _>(&self.step, |r, c| {
            c.valid = F::ONE;
            let fact = match *r {
                StepRow::Trans { fact, mid, q1, q2 } => {
                    c.s_trans = F::ONE;
                    c.w1 = F::from_u32(mid);
                    c.q1 = F::from_u32(q1);
                    c.q2 = F::from_u32(q2);
                    fact
                }
                StepRow::Head { fact, f, a, f2, q1 } => {
                    c.s_head = F::ONE;
                    c.w1 = F::from_u32(f);
                    c.w2 = F::from_u32(a);
                    c.w3 = F::from_u32(f2);
                    c.q1 = F::from_u32(q1);
                    c.lo = F::from_u32(self.lbr(fact.out));
                    fact
                }
                StepRow::Delta { fact, slot, q1 } => {
                    c.s_delta = F::ONE;
                    c.w1 = F::from_u32(slot);
                    c.q1 = F::from_u32(q1);
                    fact
                }
            };
            c.e = F::from_u32(fact.e);
            c.out = F::from_u32(fact.out);
            c.rank = F::from_u32(fact.rank);
        })
    }

    fn import_trace(&self) -> Trace {
        let rows: Vec<(bool, [F; DIGEST], ImportRow)> = self
            .imports
            .iter()
            .map(|r| {
                let mut core = [F::ZERO; DIGEST];
                core[0] = F::from_u32(r.slot);
                core[1] = F::from_u32(r.value);
                (r.valid, core, *r)
            })
            .collect();
        chain_trace::<ImportCols<F>, _>(
            &rows,
            |r, c| {
                c.valid = F::from_bool(r.2.valid);
                c.slot = F::from_u32(r.2.slot);
                c.value = F::from_u32(r.2.value);
                c.core = r.1;
            },
            |c| (&mut c.prev, &mut c.acc),
        )
    }

    fn export_trace(&self) -> Trace {
        let rows: Vec<(bool, [F; DIGEST], RedFact)> = self
            .exports
            .iter()
            .map(|f| (true, export_core(f), *f))
            .collect();
        chain_trace::<ExportCols<F>, _>(
            &rows,
            |r, c| {
                c.valid = F::ONE;
                c.e = F::from_u32(r.2.e);
                c.out = F::from_u32(r.2.out);
                c.rank = F::from_u32(r.2.rank);
            },
            |c| (&mut c.prev, &mut c.acc),
        )
    }

    /// The public value `imports` an honest proof of this witness exposes.
    pub fn imports_digest(&self) -> [F; DIGEST] {
        chain_digest(self.imports.iter().filter(|r| r.valid).map(|r| {
            let mut core = [F::ZERO; DIGEST];
            core[0] = F::from_u32(r.slot);
            core[1] = F::from_u32(r.value);
            core
        }))
    }

    /// The public value `exports` an honest proof of this witness exposes.
    pub fn exports_digest(&self) -> [F; DIGEST] {
        chain_digest(self.exports.iter().map(export_core))
    }
}

trait AsU32 {
    fn as_canonical_u32_alias(&self) -> u32;
}
impl AsU32 for F {
    fn as_canonical_u32_alias(&self) -> u32 {
        use p3_field::PrimeField32;
        self.as_canonical_u32()
    }
}

fn export_core(f: &RedFact) -> [F; DIGEST] {
    let mut core = [F::ZERO; DIGEST];
    core[0] = F::from_u32(f.e);
    core[1] = F::from_u32(f.out);
    core
}

pub fn compress(left: [F; DIGEST], right: [F; DIGEST]) -> [F; DIGEST] {
    poseidon2_compress_with_capacity(left, right).0
}

pub fn chain_digest(cores: impl IntoIterator<Item = [F; DIGEST]>) -> [F; DIGEST] {
    cores.into_iter().fold([F::ZERO; DIGEST], compress)
}

fn padded_height(n: usize) -> usize {
    n.max(1).next_power_of_two()
}

/// Rows of an AIR whose columns are a `#[repr(C)]` struct of `F`.
fn rows_trace<C, R>(rows: &[R], mut fill: impl FnMut(&R, &mut C)) -> Option<Trace>
where
    [F]: BorrowMut<C>,
    C: Sized,
{
    if rows.is_empty() {
        return None;
    }
    let width = std::mem::size_of::<C>() / std::mem::size_of::<F>();
    let h = padded_height(rows.len());
    let mut values = F::zero_vec(h * width);
    for (r, chunk) in rows.iter().zip(values.chunks_exact_mut(width)) {
        fill(r, chunk.borrow_mut());
    }
    Some(Trace {
        matrix: RowMajorMatrix::new(values, width),
        public_values: vec![],
    })
}

fn store_trace<C>(
    rows: &[StoreRow],
    mut fill: impl FnMut(&StoreRow, &mut C),
    mut set: impl FnMut(&mut C, F, F, F),
) -> Option<Trace>
where
    [F]: BorrowMut<C>,
{
    let mut t = rows_trace::<C, StoreRow>(rows, |r, c| fill(r, c))?;
    let width = t.matrix.width;
    let n = rows.len();
    for (i, chunk) in t.matrix.values.chunks_exact_mut(width).enumerate().take(n) {
        let r = &rows[i];
        let has_next = i + 1 < n && rows[i + 1].valid && r.valid;
        set(
            chunk.borrow_mut(),
            F::from_bool(r.valid),
            F::from_bool(has_next),
            F::from_u32(r.seq),
        );
    }
    Some(t)
}

fn chain_trace<C, R>(
    rows: &[(bool, [F; DIGEST], R)],
    mut fill: impl FnMut(&(bool, [F; DIGEST], R), &mut C),
    mut chain: impl FnMut(&mut C) -> (&mut [F; DIGEST], &mut [F; DIGEST]),
) -> Trace
where
    [F]: BorrowMut<C>,
{
    let width = std::mem::size_of::<C>() / std::mem::size_of::<F>();
    let h = padded_height(rows.len());
    let mut values = F::zero_vec(h * width);
    let mut acc = [F::ZERO; DIGEST];
    for (i, chunk) in values.chunks_exact_mut(width).enumerate() {
        let c: &mut C = chunk.borrow_mut();
        let prev = acc;
        if let Some(r) = rows.get(i) {
            fill(r, c);
            if r.0 {
                acc = compress(prev, r.1);
            }
        }
        let (p, a) = chain(c);
        *p = prev;
        *a = acc;
    }
    Trace {
        matrix: RowMajorMatrix::new(values, width),
        public_values: acc.to_vec(),
    }
}

fn range_trace() -> Trace {
    let h = 1usize << RANGE_BITS;
    let mut values = F::zero_vec(2 * h);
    for i in 0..h {
        values[2 * i] = F::from_usize(i);
    }
    Trace {
        matrix: RowMajorMatrix::new(values, 2),
        public_values: vec![],
    }
}

fn pad_trace() -> Trace {
    let h = 4;
    let mut values = F::zero_vec(4 * h);
    for i in 0..h {
        let c: &mut PadCols<F> = values[4 * i..4 * i + 4].borrow_mut();
        c.a = F::from_usize(i);
        c.b = F::ONE;
        c.c = F::from_usize(i);
    }
    Trace {
        matrix: RowMajorMatrix::new(values, 4),
        public_values: vec![],
    }
}

fn poseidon2_trace(circuit: &KernelCircuit, mut inputs: Vec<[F; 16]>) -> Option<Trace> {
    if inputs.is_empty() {
        return None;
    }
    let h = padded_height(inputs.len());
    inputs.resize(h, [F::ZERO; 16]);
    let inner = circuit.poseidon2.generate_trace(inputs);
    let inner_w = inner.width;
    let w = inner_w + 2; // permute_mult, compress_mult
    let mut values = F::zero_vec(h * w);
    for (row, inner_row) in values
        .chunks_exact_mut(w)
        .zip(inner.values.chunks_exact(inner_w))
    {
        row[..inner_w].copy_from_slice(inner_row);
    }
    Some(Trace {
        matrix: RowMajorMatrix::new(values, w),
        public_values: vec![],
    })
}
