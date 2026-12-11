//! The stream comparison of right-hand sides
//! (`fv/Spec/Rules/Families/NestedPublicStreamComparison.lean`).

use super::compare::{compare_at, CompareAt, COMPARISON_LIMIT};
use super::infer::{infer_at, InferAt};
use super::{need, At, Check};
use crate::expr::{self, Expr};
use crate::Nat;

/// fv/Spec/Rules/Families/NestedPublicStreamComparison.lean LambdaTeleAt
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum LambdaTeleAt {
    Peel(CompareAt, Box<LambdaTeleAt>),
    /// The domain comparison, the opened left body's type and its inference.
    Stop(CompareAt, Expr, Box<InferAt>),
}

const J: &str = "LambdaTeleAt";

// fv/Spec/Rules/Families/NestedPublicStreamComparison.lean LambdaTeleAt
#[allow(clippy::too_many_arguments)]
pub fn lambda_tele_at(
    at: At,
    n: Nat,
    depth: Nat,
    fvs: &[Expr],
    t1: &Expr,
    b1: &Expr,
    t2: &Expr,
    b2: &Expr,
    t: &LambdaTeleAt,
) -> Check {
    let d1 = expr::instantiate_list(t1, fvs, 0);
    let d2 = expr::instantiate_list(t2, fvs, 0);
    let mut fvs2 = vec![expr::fvar(depth, d2.clone())];
    fvs2.extend(fvs.iter().cloned());
    match t {
        LambdaTeleAt::Peel(domain, rest) => match (b1, b2) {
            (Expr::Lam(a, c), Expr::Lam(a2, c2)) if n >= 1 => {
                compare_at(at, depth, &d1, &d2, domain)?;
                lambda_tele_at(at, n - 1, depth + 1, &fvs2, a, c, a2, c2, rest)
            }
            _ => need(false, J, "peel", "conclusion"),
        },
        LambdaTeleAt::Stop(domain, ty, typed) => {
            need(n == 0, J, "stop", "conclusion")?;
            compare_at(at, depth, &d1, &d2, domain)?;
            let terminal = !matches!((b1, b2), (Expr::Lam(..), Expr::Lam(..)));
            need(terminal, J, "stop", "terminal")?;
            let o1 = expr::instantiate_list(b1, &fvs2, 0);
            let o2 = expr::instantiate_list(b2, &fvs2, 0);
            need(o1 == o2, J, "stop", "equal")?;
            infer_at(at, depth + 1, &o1, ty, typed)
        }
    }
}

/// fv/Spec/Rules/Families/NestedPublicStreamComparison.lean StreamCompareAt
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum StreamCompareAt {
    Compare(CompareAt),
    /// The telescope length and its derivation.
    Lambda(Nat, LambdaTeleAt),
}

// fv/Spec/Rules/Families/NestedPublicStreamComparison.lean StreamCompareAt
pub fn stream_compare_at(at: At, depth: Nat, a: &Expr, b: &Expr, t: &StreamCompareAt) -> Check {
    super::observe::judge(
        super::observe::Seen::Stream {
            at,
            d: depth,
            a,
            b,
            t,
        },
        || stream_compare_at_unobserved(at, depth, a, b, t),
    )
}

fn stream_compare_at_unobserved(
    at: At,
    depth: Nat,
    a: &Expr,
    b: &Expr,
    t: &StreamCompareAt,
) -> Check {
    const S: &str = "StreamCompareAt";
    match t {
        StreamCompareAt::Compare(c) => compare_at(at, depth, a, b, c),
        StreamCompareAt::Lambda(n, tele) => {
            need(*n <= COMPARISON_LIMIT, S, "", "limit")?;
            match (a, b) {
                (Expr::Lam(t1, x1), Expr::Lam(t2, x2)) => {
                    lambda_tele_at(at, *n, depth, &[], t1, x1, t2, x2, tele)
                }
                _ => need(false, S, "", "lambdas"),
            }
        }
    }
}
