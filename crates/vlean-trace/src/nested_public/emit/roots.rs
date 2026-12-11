//! The judgment checks `check_relaxed` makes on a certificate, found by observing it
//! (`vlean_conleche::judgment::observe`): each outermost successful check of an observed judgment,
//! with the bundles `b` its fixed parameters are equal to. Until the families that read these
//! judgments (`header`, `walk`, `select`, …) emit their own rows, these checks are the roots from
//! which the `infer` and `compare` rows are emitted.

use std::cell::RefCell;
use std::rc::Rc;

use vlean_conleche::check::check_relaxed;
use vlean_conleche::expr::Expr;
use vlean_conleche::judgment::apart::ApartAt;
use vlean_conleche::judgment::compare::{CompareAt, LevelShape};
use vlean_conleche::judgment::infer::{InferAt, SpineAt};
use vlean_conleche::judgment::norm::{HeadNormal, NormalAt};
use vlean_conleche::judgment::observe::{observing, Seen};
use vlean_conleche::judgment::select::RowSelectAt;
use vlean_conleche::judgment::stream::StreamCompareAt;
use vlean_conleche::judgment::walk::{RootCertAt, SeedCertAt};
use vlean_conleche::judgment::At;
use vlean_conleche::layout::{self, StageBundle};
use vlean_conleche::positivity::{NestCtorNf, NestKey};
use vlean_conleche::Nat;

use super::cx::B;
use crate::nested_public::Produced;

/// One observed check, owned.
#[allow(clippy::large_enum_variant)]
pub enum Root {
    Infer {
        b: Vec<B>,
        d: Nat,
        e: Expr,
        ty: Expr,
        t: InferAt,
    },
    Spine {
        b: Vec<B>,
        d: Nat,
        ty: Expr,
        args: Vec<Expr>,
        t: SpineAt,
    },
    Compare {
        b: Vec<B>,
        d: Nat,
        x: Expr,
        y: Expr,
        t: CompareAt,
    },
    Stream {
        b: Vec<B>,
        d: Nat,
        x: Expr,
        y: Expr,
        t: StreamCompareAt,
    },
    Normal {
        b: Vec<B>,
        e: Expr,
        nf: Expr,
        t: NormalAt,
    },
    /// `HeadNormalAt stage ps e nf`, with every stage index `s` and `ps` code it is equal to.
    HeadNormal {
        sps: Vec<(u64, u64)>,
        e: Expr,
        nf: Expr,
        t: HeadNormal,
    },
    LevelShape {
        x: Expr,
        y: Expr,
        t: LevelShape,
    },
    /// `RowSelectAt … w.classes e` at the ctorRow bundle, over the witness's shape, generator
    /// and class read.
    RowSelect {
        b: Vec<B>,
        e: NestCtorNf,
        t: RowSelectAt,
    },
    Apart {
        b: Vec<B>,
        d: Nat,
        x: Expr,
        y: Expr,
        t: ApartAt,
    },
    /// `RootCertAt` at the former bundle, over the relaxed context, the witness's parameters and
    /// holes.
    RootCert {
        t: RootCertAt,
    },
    /// `SeedCertAt … s` at the former bundle, for the seed `s`.
    Seed {
        s: (NestKey, Nat),
        t: SeedCertAt,
    },
    /// `RootSites` with the fuel of each root constructor.
    Sites {
        fuels: Vec<Vec<Nat>>,
    },
}

/// The bundles `b` whose stage, formals and view are those of `at`.
fn bundles_of(bundles: &[StageBundle], at: &At) -> Vec<B> {
    let bs: Vec<B> = (0..5)
        .filter(|&b| {
            let x = &bundles[b as usize];
            x.formals == at.ps && x.stage == *at.stage && x.view == *at.view
        })
        .collect();
    assert!(!bs.is_empty(), "a judgment at no bundle of the certificate");
    bs
}

/// Every outermost observed check of `check_relaxed` on `x`.
pub fn roots(x: &Produced, bundles: &[StageBundle]) -> Vec<Root> {
    let found = Rc::new(RefCell::new(vec![]));
    let sink = found.clone();
    let bundles = bundles.to_vec();
    let formals = [
        layout::formals(x.p.original.num_universes),
        layout::recursor_formals(&x.p.original),
    ];
    let stages = [0, 1, 2, 4].map(|b| bundles[b].stage.clone());
    let record = move |s: &Seen<'_>| {
        let root = match *s {
            Seen::Infer { at, d, e, ty, t } => Root::Infer {
                b: bundles_of(&bundles, &at),
                d,
                e: e.clone(),
                ty: ty.clone(),
                t: t.clone(),
            },
            Seen::Spine { at, d, ty, args, t } => Root::Spine {
                b: bundles_of(&bundles, &at),
                d,
                ty: ty.clone(),
                args: args.to_vec(),
                t: t.clone(),
            },
            Seen::Compare { at, d, a, b, t } => Root::Compare {
                b: bundles_of(&bundles, &at),
                d,
                x: a.clone(),
                y: b.clone(),
                t: t.clone(),
            },
            Seen::Stream { at, d, a, b, t } => Root::Stream {
                b: bundles_of(&bundles, &at),
                d,
                x: a.clone(),
                y: b.clone(),
                t: t.clone(),
            },
            Seen::Normal { at, e, nf, t } => Root::Normal {
                b: bundles_of(&bundles, &at),
                e: e.clone(),
                nf: nf.clone(),
                t: t.clone(),
            },
            Seen::HeadNormal {
                stage,
                ps,
                e,
                nf,
                t,
            } => {
                let sps: Vec<(u64, u64)> = (0..4u64)
                    .filter(|&s| stages[s as usize] == *stage)
                    .flat_map(|s| {
                        (0..2u64)
                            .filter(|&p| formals[p as usize] == ps)
                            .map(move |p| (s, p))
                    })
                    .collect();
                assert!(!sps.is_empty(), "a head normal form at no stage");
                Root::HeadNormal {
                    sps,
                    e: e.clone(),
                    nf: nf.clone(),
                    t: t.clone(),
                }
            }
            Seen::LevelShape { a, b, t } => Root::LevelShape {
                x: a.clone(),
                y: b.clone(),
                t: t.clone(),
            },
            Seen::RowSelect { at, e, t, .. } => Root::RowSelect {
                b: bundles_of(&bundles, &at),
                e: e.clone(),
                t: t.clone(),
            },
            Seen::Apart { at, d, x, y, t } => Root::Apart {
                b: bundles_of(&bundles, &at),
                d,
                x: x.clone(),
                y: y.clone(),
                t: t.clone(),
            },
            Seen::Root { t, .. } => Root::RootCert { t: t.clone() },
            Seen::Seed { s, t, .. } => Root::Seed {
                s: s.clone(),
                t: t.clone(),
            },
            Seen::Sites { fuels, .. } => Root::Sites {
                fuels: fuels.to_vec(),
            },
        };
        sink.borrow_mut().push(root);
    };
    let verdict = observing(record, || {
        check_relaxed(&x.h, &x.before, &x.p, &x.src, &x.w, &x.t)
    });
    verdict.expect("the produced certificate is accepted");
    Rc::try_unwrap(found)
        .ok()
        .expect("the observer is dropped")
        .into_inner()
}
