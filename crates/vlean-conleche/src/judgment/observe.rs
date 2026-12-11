//! An observer of the judgment checks, for producers that turn a checked certificate into rows:
//! while [`observing`] runs, every outermost successful check of an observed judgment is reported
//! with its judged values and its tree, exactly as the checker received them. Checks nested inside
//! an observed check are not reported (the tree of the outer one contains them). Observing changes
//! no verdict.

use std::cell::{Cell, RefCell};

use super::apart::ApartAt;
use super::compare::{CompareAt, LevelShape};
use super::infer::{InferAt, SpineAt};
use super::norm::{HeadNormal, NormalAt};
use super::select::RowSelectAt;
use super::stream::StreamCompareAt;
use super::{At, Check};
use crate::classes::{BlockShape, ClassRead, TargetMajor};
use crate::context::Context;
use crate::expr::Expr;
use crate::generator::ClassGen;
use crate::positivity::NestCtorNf;
use crate::{Name, Nat};

/// One successful check: the judgment, its fixed parameters, its judged values and its tree.
pub enum Seen<'a> {
    Infer {
        at: At<'a>,
        d: Nat,
        e: &'a Expr,
        ty: &'a Expr,
        t: &'a InferAt,
    },
    Spine {
        at: At<'a>,
        d: Nat,
        ty: &'a Expr,
        args: &'a [Expr],
        t: &'a SpineAt,
    },
    Compare {
        at: At<'a>,
        d: Nat,
        a: &'a Expr,
        b: &'a Expr,
        t: &'a CompareAt,
    },
    Stream {
        at: At<'a>,
        d: Nat,
        a: &'a Expr,
        b: &'a Expr,
        t: &'a StreamCompareAt,
    },
    Normal {
        at: At<'a>,
        e: &'a Expr,
        nf: &'a Expr,
        t: &'a NormalAt,
    },
    HeadNormal {
        stage: &'a Context,
        ps: &'a [Name],
        e: &'a Expr,
        nf: &'a Expr,
        t: &'a HeadNormal,
    },
    LevelShape {
        a: &'a Expr,
        b: &'a Expr,
        t: &'a LevelShape,
    },
    /// `RowSelectAt … ms e`: the class row selection of the constructor row `e`.
    RowSelect {
        at: At<'a>,
        p: &'a BlockShape,
        g: &'a ClassGen,
        rd: &'a ClassRead,
        ms: &'a [TargetMajor],
        e: &'a NestCtorNf,
        t: &'a RowSelectAt,
    },
    /// `ApartAt … d x y`.
    Apart {
        at: At<'a>,
        d: Nat,
        x: &'a Expr,
        y: &'a Expr,
        t: &'a ApartAt,
    },
}

type Callback = Box<dyn FnMut(&Seen<'_>)>;

thread_local! {
    static OBSERVER: RefCell<Option<Callback>> = const { RefCell::new(None) };
    static DEPTH: Cell<usize> = const { Cell::new(0) };
}

/// Restores the previous observer when `observing` returns or unwinds.
struct Restore(Option<Callback>, usize);

impl Drop for Restore {
    fn drop(&mut self) {
        OBSERVER.with(|o| *o.borrow_mut() = self.0.take());
        DEPTH.with(|d| d.set(self.1));
    }
}

/// Runs `body`, calling `f` on every outermost successful observed check it makes on this thread.
pub fn observing<R>(f: impl FnMut(&Seen<'_>) + 'static, body: impl FnOnce() -> R) -> R {
    let previous = OBSERVER.with(|o| o.borrow_mut().replace(Box::new(f)));
    let depth = DEPTH.with(|d| d.replace(0));
    let _restore = Restore(previous, depth);
    body()
}

/// Checks `check` and reports `seen` when it succeeds and no observed check encloses it.
pub(crate) fn judge(seen: Seen<'_>, check: impl FnOnce() -> Check) -> Check {
    if OBSERVER.with(|o| o.borrow().is_none()) {
        return check();
    }
    let outermost = DEPTH.with(|d| {
        let v = d.get();
        d.set(v + 1);
        v == 0
    });
    let r = check();
    DEPTH.with(|d| d.set(d.get() - 1));
    if outermost && r.is_ok() {
        OBSERVER.with(|o| {
            if let Some(f) = o.borrow_mut().as_mut() {
                f(&seen)
            }
        });
    }
    r
}
