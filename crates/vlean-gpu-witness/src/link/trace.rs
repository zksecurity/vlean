//! Ordered boundary witnesses and the corresponding verifier table requests.
use eyre::{ensure, eyre, Result};
use openvm_cpu_backend::CpuBackend;
use openvm_stark_backend::p3_maybe_rayon::prelude::*;
use openvm_stark_backend::prover::AirProvingContext;
use p3_field::{Field, PrimeCharacteristicRing};
use p3_matrix::dense::RowMajorMatrix;
use std::sync::LazyLock;
use std::{array::from_fn, borrow::BorrowMut};
use vlean_circuit::SC;
use vlean_hash::F;
use vlean_hash::{tag, Digest, ZERO};
use vlean_link::{air::*, Level};

// These are constants in the AIR. Computing them for every path level would
// add a third permutation to each two-compression tree node.
static CORE_START: LazyLock<Digest> = LazyLock::new(|| hash_start(tag::CORE));
static NODE_START: LazyLock<Digest> = LazyLock::new(|| hash_start(tag::NODE));
static LEAF_START: LazyLock<Digest> = LazyLock::new(|| hash_start(tag::LEAF));
static EXPORT_NODE_START: LazyLock<Digest> = LazyLock::new(|| hash_start(tag::EXPORT_NODE));

#[derive(Clone, Debug)]
/// One occurrence in the kernel import fold. Duplicate cores keep their own paths.
pub struct Opening {
    pub core: Digest,
    /// Ordered from the leaf to the before root.
    pub path: Vec<Level>,
}
/// Planner-supplied witness for one kernel proof, in its authenticated occurrence order.
pub struct Boundary<'a> {
    pub before: Digest,
    pub anchor: Digest,
    /// From the anchor up to `before`. Both folds use these levels.
    pub anchor_path: &'a [Level],
    /// Append places the exports on the right. Fill replaces the anchor.
    pub append: bool,
    pub imports: &'a [Opening],
    /// Ordered address, info and axiom-set digests in K export order.
    pub export_payloads: &'a [[Digest; 3]],
}
#[derive(Default)]
pub struct Requests {
    pub compress: Vec<[F; 16]>,
    pub bytes: Vec<usize>,
    pub powers: Vec<usize>,
}
impl Requests {
    pub fn hash(&mut self, x: Digest, y: Digest) -> Digest {
        self.compress
            .push(from_fn(|i| if i < 8 { x[i] } else { y[i - 8] }));
        vlean_hash::compress(&x, &y)
    }
    fn byte(&mut self, x: usize) -> F {
        self.bytes.push(x);
        F::from_usize(x)
    }
    pub fn bytes(&mut self, x: usize) -> [F; 3] {
        from_fn(|i| self.byte((x >> (8 * i)) & 255))
    }
}

type Ctx = AirProvingContext<CpuBackend<SC>>;
struct Rows {
    data: Vec<F>,
    width: usize,
}
impl Rows {
    fn new(width: usize) -> Self {
        Self {
            data: Vec::new(),
            width,
        }
    }
    fn push<T>(&mut self) -> &mut T
    where
        [F]: BorrowMut<T>,
    {
        let start = self.data.len();
        self.data.resize(start + self.width, F::ZERO);
        self.data[start..].borrow_mut()
    }
    fn finish(mut self, pvs: Vec<F>) -> Ctx {
        let height = (self.data.len() / self.width).next_power_of_two();
        self.data.resize(height * self.width, F::ZERO);
        AirProvingContext::simple(RowMajorMatrix::new(self.data, self.width), pvs)
    }
}

struct ExportTree {
    leaves: Rows,
    branches: Rows,
}
impl ExportTree {
    fn build(&mut self, req: &mut Requests, i: usize, qs: &[[Digest; 3]]) -> (Digest, Digest) {
        if let &[[address, info, axioms]] = qs {
            let first = req.hash(*CORE_START, address);
            let second = req.hash(first, info);
            let k = req.hash(second, axioms);
            let subject = req.hash(*LEAF_START, k);
            *self.leaves.push() = LeafRow {
                v: F::ONE,
                i: F::from_usize(i),
                address,
                info,
                axioms,
                first,
                second,
                k,
                subject,
            };
            return (k, subject);
        }
        let n = qs.len();
        let m = vlean_hash::largest_power_of_two_below(n);
        let (kl, sl) = self.build(req, i, &qs[..m]);
        let (kr, sr) = self.build(req, i + m, &qs[m..]);
        let ki = req.hash(*EXPORT_NODE_START, kl);
        let k = req.hash(ki, kr);
        let si = req.hash(*NODE_START, sl);
        let subject = req.hash(si, sr);
        let e = m.ilog2() as usize;
        req.powers.push(e);
        req.bytes.push(23 - e);
        *self.branches.push() = BranchRow {
            v: F::ONE,
            i: F::from_usize(i),
            e: F::from_usize(e),
            m: F::from_usize(m),
            n: req.bytes(n),
            gap: req.bytes(n - m - 1),
            slack: req.bytes(2 * m - n),
            kl,
            kr,
            sl,
            sr,
            ki,
            si,
            k,
            subject,
        };
        (k, subject)
    }
}

pub fn traces(boundary: &Boundary<'_>) -> Result<(Ctx, [Ctx; 5], Requests)> {
    let Boundary {
        before: context,
        anchor,
        anchor_path,
        append,
        imports: openings,
        export_payloads,
    } = *boundary;
    ensure!(export_payloads.len() < 1 << 24, "24-bit link statement");
    ensure!(openings.len() < 1 << 21, "import trace exceeds leaf preset");
    ensure!(
        export_payloads.len() <= 1 << 21,
        "export tree exceeds leaf preset"
    );
    let path_rows = openings
        .iter()
        .try_fold(0usize, |sum, o| sum.checked_add(o.path.len() + 1))
        .filter(|&n| n <= 1 << 21)
        .ok_or_else(|| eyre!("path table exceeds leaf preset"))?;
    let mut req = Requests::default();
    let mut items = Rows::new(ImportRow::<u8>::width());
    let mut paths = Rows::new(PathRow::<u8>::width());
    ensure!(anchor_path.len() <= 256, "anchor exceeds 256 levels");
    let total = F::from_usize(openings.len());
    let mut acc = req.hash(ZERO, header(tag::IMPORTS, total));
    // The accumulator is sequential. Each opening path is independent. Keep
    // the original order of rows and requests by collecting indexed chunks,
    // then merging in order. Bound temporary storage even for very deep paths.
    const CHUNK: usize = 64;
    const WAVE: usize = 4096;
    paths
        .data
        .reserve_exact(path_rows.next_power_of_two() * paths.width);
    req.compress
        .reserve_exact(2 * path_rows + export_payloads.len() * 8 + 4 * anchor_path.len() + 2);
    req.bytes.reserve_exact(
        path_rows - openings.len() + export_payloads.len() * 10 + anchor_path.len() + 3,
    );
    for (wave_index, wave) in openings.chunks(WAVE).enumerate() {
        let chunks: Vec<_> = wave
            .par_chunks(CHUNK)
            .enumerate()
            .map(|(chunk_index, chunk)| -> Result<_> {
                let base = wave_index * WAVE + chunk_index * CHUNK;
                let mut rows = Rows::new(PathRow::<u8>::width());
                let mut requests = Requests::default();
                let mut leaves = Vec::with_capacity(chunk.len());
                for (offset, opening) in chunk.iter().enumerate() {
                    ensure!(opening.path.len() <= 256, "path exceeds 256 levels");
                    let leaf = requests.hash(*LEAF_START, opening.core);
                    leaves.push(leaf);
                    append_path(
                        &mut rows,
                        &mut requests,
                        F::from_usize(base + offset),
                        leaf,
                        context,
                        &opening.path,
                    )?;
                }
                Ok((base, rows, requests, leaves))
            })
            .collect();
        for chunk in chunks {
            let (base, rows, requests, leaves) = chunk?;
            paths.data.extend(rows.data);
            req.bytes.extend(requests.bytes);
            let mut hashes = requests.compress.into_iter();
            for (offset, leaf) in leaves.into_iter().enumerate() {
                let index = base + offset;
                let opening = &openings[index];
                let d = opening.path.len();
                let next_acc = req.hash(acc, opening.core);
                // One leaf and two compression inputs per level follow the fold.
                req.compress.extend(hashes.by_ref().take(1 + 2 * d));
                *items.push() = ImportRow {
                    item: F::ONE,
                    total,
                    end: F::ZERO,
                    i: F::from_usize(index),
                    d: F::from_usize(d),
                    context,
                    acc,
                    core: opening.core,
                    next_acc,
                    leaf,
                    first: F::from_bool(index == 0),
                };
                acc = next_acc;
            }
            debug_assert_eq!(hashes.len(), 0);
        }
    }
    let end: &mut ImportRow<F> = items.push();
    end.end = F::ONE;
    end.first = F::from_bool(openings.is_empty());
    end.total = total;
    end.i = F::from_usize(openings.len());
    end.acc = acc;
    end.context = context;
    let mut tree = ExportTree {
        leaves: Rows::new(LeafRow::<u8>::width()),
        branches: Rows::new(BranchRow::<u8>::width()),
    };
    let n = export_payloads.len();
    let (exports, subject) = if n == 0 {
        (vlean_hash::export_empty(), vlean_hash::empty())
    } else {
        tree.build(&mut req, 0, export_payloads)
    };
    let mut stmt = Rows::new(Statement::<u8>::width());
    let (inner, replacement) = if append {
        let inner = req.hash(*NODE_START, anchor);
        (inner, req.hash(inner, subject))
    } else {
        (ZERO, subject)
    };
    let (double, reached, after) = double_path_trace(anchor, replacement, anchor_path, &mut req)?;
    ensure!(reached == context, "anchor opening does not reach before");
    *stmt.push() = Statement {
        v: F::ONE,
        b: F::from_bool(n != 0),
        n_inv: F::from_usize(n).try_inverse().unwrap_or(F::ZERO),
        imports: acc,
        exports,
        append: F::from_bool(append),
        depth: F::from_usize(anchor_path.len()),
        subtree: subject,
        anchor,
        inner,
        replacement,
        n: req.bytes(n),
    };
    let statement = stmt.finish(context.into_iter().chain(after).collect());
    Ok((
        statement,
        [
            items.finish(vec![]),
            paths.finish(vec![]),
            tree.leaves.finish(vec![]),
            tree.branches.finish(vec![]),
            double,
        ],
        req,
    ))
}

fn order(level: &Level, current: Digest) -> (Digest, Digest) {
    if level.current_on_right {
        (level.sibling, current)
    } else {
        (current, level.sibling)
    }
}
fn absorb(level: &Level, req: &mut Requests, current: Digest) -> (Digest, Digest) {
    let (left, right) = order(level, current);
    let inner = req.hash(*NODE_START, left);
    (inner, req.hash(inner, right))
}

fn append_path(
    paths: &mut Rows,
    req: &mut Requests,
    i: F,
    start: Digest,
    context: Digest,
    levels: &[Level],
) -> Result<()> {
    let d = levels.len();
    let mut current = start;
    for (j, level) in levels.iter().enumerate() {
        let r = d - j;
        req.bytes.push(r - 1);
        let sibling = level.sibling;
        let (inner, out) = absorb(level, req, current);
        *paths.push() = PathRow {
            step: F::ONE,
            done: F::ZERO,
            i,
            r: F::from_usize(r),
            dir: F::from_bool(level.current_on_right),
            context,
            current,
            sibling,
            inner,
            out,
        };
        current = out;
    }
    *paths.push() = PathRow {
        done: F::ONE,
        i,
        current,
        context,
        ..Default::default()
    };
    ensure!(current == context, "opening does not reach the context");
    Ok(())
}

/// Construct a double path with both endpoints derived from the same levels.
pub fn double_path_trace(
    start: Digest,
    end: Digest,
    levels: &[Level],
    req: &mut Requests,
) -> Result<(Ctx, Digest, Digest)> {
    let mut double = Rows::new(DoubleRow::<u8>::width());
    let mut a = start;
    let mut b = end;
    let depth = levels.len();
    ensure!(depth <= 256, "path exceeds 256 levels");
    let before = levels.iter().fold(start, |value, level| {
        let (left, right) = order(level, value);
        vlean_hash::node(&left, &right)
    });
    let after = levels.iter().fold(end, |value, level| {
        let (left, right) = order(level, value);
        vlean_hash::node(&left, &right)
    });
    for (j, level) in levels.iter().enumerate() {
        let r = depth - j;
        req.bytes.push(r - 1);
        let (m0, o0) = absorb(level, req, a);
        let (m1, o1) = absorb(level, req, b);
        *double.push() = DoubleRow {
            step: F::ONE,
            done: F::ZERO,
            r: F::from_usize(r),
            dir: F::from_bool(level.current_on_right),
            before,
            after,
            a,
            b,
            sibling: level.sibling,
            m0,
            m1,
            o0,
            o1,
        };
        (a, b) = (o0, o1);
    }

    *double.push() = DoubleRow {
        done: F::ONE,
        before,
        after,
        a,
        b,
        ..Default::default()
    };
    Ok((double.finish(vec![]), before, after))
}

pub fn item_paths<'a>(
    items: impl IntoIterator<Item = (usize, Digest, &'a [Level])>,
    target: Digest,
    req: &mut Requests,
) -> Result<Ctx> {
    let mut paths = Rows::new(PathRow::<u8>::width());
    for (index, start, levels) in items {
        ensure!(levels.len() <= 256, "item opening exceeds 256 levels");
        append_path(&mut paths, req, F::from_usize(index), start, target, levels)?;
    }
    Ok(paths.finish(vec![]))
}
