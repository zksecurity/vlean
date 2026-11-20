//! Ordered boundary witnesses and the corresponding verifier table requests.
use super::air::*;
use eyre::{ensure, Result};
use openvm_cpu_backend::CpuBackend;
use openvm_stark_backend::prover::AirProvingContext;
use p3_field::{Field, PrimeCharacteristicRing};
use p3_matrix::dense::RowMajorMatrix;
use std::{array::from_fn, borrow::BorrowMut};
use vlean_hash::{tag, Digest, ZERO};
use vlean_spike::{F, SC};

#[derive(Clone, Copy, Debug)]
pub struct Level {
    pub sibling: Digest,
    /// True when the current node is the right child.
    pub current_on_right: bool,
}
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
            let first = req.hash(header(tag::CORE, F::ZERO), address);
            let second = req.hash(first, info);
            let k = req.hash(second, axioms);
            let subject = req.hash(header(tag::LEAF, F::ZERO), k);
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
        let ki = req.hash(header(tag::EXPORT_NODE, F::ZERO), kl);
        let k = req.hash(ki, kr);
        let si = req.hash(header(tag::NODE, F::ZERO), sl);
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

pub(crate) fn traces(boundary: &Boundary<'_>) -> Result<(Ctx, [Ctx; 5], Requests)> {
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
        .try_fold(0usize, |sum, o| sum.checked_add(o.path.len() + 1));
    ensure!(
        path_rows.is_some_and(|n| n <= 1 << 21),
        "path table exceeds leaf preset"
    );
    let mut req = Requests::default();
    let mut items = Rows::new(ImportRow::<u8>::width());
    let mut paths = Rows::new(PathRow::<u8>::width());
    ensure!(anchor_path.len() <= 256, "anchor exceeds 256 levels");
    let total = F::from_usize(openings.len());
    let mut acc = if openings.is_empty() {
        vlean_hash::import_fold(&[])?
    } else {
        header(tag::IMPORTS, total)
    };
    for (i, opening) in openings.iter().enumerate() {
        let i = F::from_usize(i);
        let d = opening.path.len();
        ensure!(d <= 256, "path exceeds 256 levels");
        let next_acc = req.hash(acc, opening.core);
        let leaf = req.hash(header(tag::LEAF, F::ZERO), opening.core);
        *items.push() = ImportRow {
            item: F::ONE,
            total,
            end: F::ZERO,
            i,
            d: F::from_usize(d),
            context,
            acc,
            core: opening.core,
            next_acc,
            leaf,
        };
        acc = next_acc;
        append_path(&mut paths, &mut req, i, leaf, context, &opening.path)?;
    }
    let end: &mut ImportRow<F> = items.push();
    end.end = F::ONE;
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
        let inner = req.hash(header(tag::NODE, F::ZERO), anchor);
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

impl Level {
    fn order(&self, current: Digest) -> (Digest, Digest) {
        if self.current_on_right {
            (self.sibling, current)
        } else {
            (current, self.sibling)
        }
    }
    fn absorb(&self, req: &mut Requests, current: Digest) -> (Digest, Digest) {
        let (left, right) = self.order(current);
        let inner = req.hash(header(tag::NODE, F::ZERO), left);
        (inner, req.hash(inner, right))
    }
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
        let (inner, out) = level.absorb(req, current);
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
        let (left, right) = level.order(value);
        vlean_hash::node(&left, &right)
    });
    let after = levels.iter().fold(end, |value, level| {
        let (left, right) = level.order(value);
        vlean_hash::node(&left, &right)
    });
    for (j, level) in levels.iter().enumerate() {
        let r = depth - j;
        req.bytes.push(r - 1);
        let (m0, o0) = level.absorb(req, a);
        let (m1, o1) = level.absorb(req, b);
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

/// Construct the single-path rows for the indexed open items of a Rearrange.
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
