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
pub struct Opening {
    pub core: Digest,
    pub stratum: u32,
    /// Ordered from the leaf to the context.
    pub path: Vec<Level>,
}
pub struct Boundary<'a> {
    pub context: Digest,
    pub stratum: u32,
    pub imports: &'a [Opening],
    /// CORE payload chains in K export order.
    pub export_payloads: &'a [Digest],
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
    fn bytes(&mut self, x: usize) -> [F; 3] {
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
    fn build(&mut self, req: &mut Requests, i: usize, s: F, qs: &[Digest]) -> (Digest, Digest) {
        if let [q] = qs {
            let k = req.hash(header(tag::CORE, F::ZERO), *q);
            let subject = req.hash(header(tag::LEAF, s), k);
            *self.leaves.push() = LeafRow {
                v: F::ONE,
                i: F::from_usize(i),
                s,
                q: *q,
                k,
                subject,
            };
            return (k, subject);
        }
        let n = qs.len();
        let m = vlean_hash::largest_power_of_two_below(n);
        let (kl, sl) = self.build(req, i, s, &qs[..m]);
        let (kr, sr) = self.build(req, i + m, s, &qs[m..]);
        let ki = req.hash(kl, kr);
        let k = req.hash(header(tag::EXPORT_NODE, F::ZERO), ki);
        let si = req.hash(sl, sr);
        let subject = req.hash(header(tag::NODE, F::ZERO), si);
        let e = m.ilog2() as usize;
        req.powers.push(e);
        req.bytes.push(23 - e);
        *self.branches.push() = BranchRow {
            v: F::ONE,
            i: F::from_usize(i),
            s,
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

pub(crate) fn traces(boundary: &Boundary<'_>) -> Result<(Ctx, [Ctx; 4], Requests)> {
    let Boundary {
        context,
        stratum,
        imports: openings,
        export_payloads,
    } = *boundary;
    ensure!(
        stratum < 1 << 24 && export_payloads.len() < 1 << 24,
        "24-bit link statement"
    );
    ensure!(openings.len() < 1 << 21, "import trace exceeds leaf preset");
    ensure!(
        export_payloads.len() <= 1 << 21,
        "export tree exceeds leaf preset"
    );
    let path_rows = openings
        .iter()
        .try_fold(0usize, |sum, o| sum.checked_add(o.path.len()));
    ensure!(
        path_rows.is_some_and(|n| n <= 1 << 21),
        "path table exceeds leaf preset"
    );
    let mut req = Requests::default();
    let mut items = Rows::new(ImportRow::<u8>::width());
    let mut paths = Rows::new(PathRow::<u8>::width());
    let s = F::from_u32(stratum);
    let mut acc = ZERO;
    for (i, opening) in openings.iter().enumerate() {
        let i = F::from_usize(i);
        ensure!(
            opening.stratum < stratum,
            "import stratum must precede batch"
        );
        let d = opening.path.len();
        ensure!(d <= 256, "path exceeds 256 levels");
        let next_acc = req.hash(acc, opening.core);
        let leaf = req.hash(
            header(tag::LEAF, F::from_u32(opening.stratum)),
            opening.core,
        );
        *items.push() = ImportRow {
            short: F::from_bool(d == 0),
            long: F::from_bool(d != 0),
            end: F::ZERO,
            i,
            s,
            d: F::from_usize(d),
            t: req.bytes(opening.stratum as usize),
            gap: req.bytes((stratum - opening.stratum - 1) as usize),
            context,
            acc,
            core: opening.core,
            next_acc,
            leaf,
        };
        acc = next_acc;
        if d > 0 {
            req.bytes.push(d - 1);
        }
        append_path(&mut paths, &mut req, i, leaf, context, &opening.path)?;
    }
    let end: &mut ImportRow<F> = items.push();
    end.end = F::ONE;
    end.i = F::from_usize(openings.len());
    end.s = s;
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
        tree.build(&mut req, 0, s, export_payloads)
    };
    let mut stmt = Rows::new(Statement::<u8>::width());
    *stmt.push() = Statement {
        v: F::ONE,
        b: F::from_bool(n != 0),
        n_inv: F::from_usize(n).try_inverse().unwrap_or(F::ZERO),
        imports: acc,
        exports,
        s: req.bytes(stratum as usize),
        n: req.bytes(n),
    };
    let statement = stmt.finish(subject.into_iter().chain(context).collect());
    Ok((
        statement,
        [items, paths, tree.leaves, tree.branches].map(|t| t.finish(vec![])),
        req,
    ))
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
        if r > 1 {
            req.bytes.push(r - 2);
        }
        let sibling = level.sibling;
        let (l, h) = if level.current_on_right {
            (sibling, current)
        } else {
            (current, sibling)
        };
        let inner = req.hash(l, h);
        let out = req.hash(header(tag::NODE, F::ZERO), inner);
        *paths.push() = PathRow {
            more: F::from_bool(r > 1),
            last: F::from_bool(r == 1),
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
    ensure!(current == context, "opening does not reach the context");
    Ok(())
}

/// Generate the shared table and its external requests for the two join slots.
pub fn weakening_trace(
    children: &[(Digest, &[Level])],
    context: Digest,
) -> Result<(Ctx, Requests)> {
    ensure!(children.len() <= 2, "too many paths");
    let mut paths = Rows::new(PathRow::<u8>::width());
    let mut req = Requests::default();
    for (slot, (y, levels)) in children.iter().enumerate() {
        ensure!(levels.len() <= 256, "weakening exceeds 256 levels");
        if !levels.is_empty() {
            req.bytes.push(levels.len() - 1);
        }
        append_path(
            &mut paths,
            &mut req,
            -F::from_usize(slot + 1),
            *y,
            context,
            levels,
        )?;
    }
    Ok((paths.finish(vec![]), req))
}
