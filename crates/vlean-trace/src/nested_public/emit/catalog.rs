//! Rows of the main catalog's relations that the `header` and `view` rules read besides those of
//! [`super::main`]: `LevelParams`, `PiTail`, `IndMember`, `CtorOf` and `BlockSpecPrefix`
//! (`docs/rules.md`). Each function emits the whole chain that derives its fact.

use vlean_cert::Field;
use vlean_conleche::Name;

use super::cx::Cx;
use super::sink::Id;

/// `LevelParams(us, start)` for `us = [param start, …, param (start + n - 1)]`: `lparams-nil`,
/// then one `lparams-snoc` per entry. Returns `us`.
pub fn level_params(cx: &mut Cx, start: u64, n: u64) -> Id {
    let ps: Vec<Id> = (0..n).map(|i| cx.param(start + i)).collect();
    let nil = cx.la(&[]);
    cx.row("lparams-nil", &[("us", nil), ("start", start)]);
    for j in 1..=ps.len() {
        let (us, p) = (cx.la(&ps[..j]), cx.la(&ps[..j - 1]));
        cx.row(
            "lparams-snoc",
            &[("us", us), ("start", start), ("p", p), ("u", ps[j - 1])],
        );
    }
    cx.la(&ps)
}

/// `PiTail(t, n, tail)` of the stored term `t` (`.pi` binders only): `pi-tail-nil` at the tail,
/// then one `pi-tail-step` per binder. `ts` lists `t` and its bodies, outermost first, ending at
/// the tail (`n + 1` terms). Returns the tail.
pub fn pi_tail(cx: &mut Cx, ts: &[Id]) -> Id {
    let tail = *ts.last().expect("a tail");
    cx.row("pi-tail-nil", &[("t", tail)]);
    let n = ts.len() - 1;
    for i in (0..n).rev() {
        cx.row(
            "pi-tail-step",
            &[
                ("t", ts[i]),
                ("body", ts[i + 1]),
                ("tail", tail),
                ("n", (n - i) as u64),
            ],
        );
    }
    tail
}

/// `IndMember(c, block, bit)` over the block names `names` (each `const(slot, [])`, with slots
/// `slots`): `ind-member-nil`, then one `ind-member-snoc` per name. Returns `bit`.
pub fn ind_member(cx: &mut Cx, c: Id, names: &[Id], slots: &[Id]) -> u64 {
    let nil = cx.ea(&[]);
    cx.row("ind-member-nil", &[("block", nil), ("c", c)]);
    let mut bit = 0;
    for j in 1..=names.len() {
        let (block, p) = (cx.ea(&names[..j]), cx.ea(&names[..j - 1]));
        let inner = bit;
        bit = inner | u64::from(slots[j - 1] == c);
        cx.row(
            "ind-member-snoc",
            &[
                ("bit", bit),
                ("block", block),
                ("c", c),
                ("entry", names[j - 1]),
                ("inner", inner),
                ("p", p),
                ("t", slots[j - 1]),
            ],
        );
    }
    bit
}

/// `CtorOf(k, ind, j)`: the `ctor-parent` row of constructor `j` of `ind`, member `i` of its
/// block, under the block's bound root.
pub fn ctor_of(cx: &mut Cx, k: Name, ind: Name, i: u64, j: u64) {
    let root = cx.source_block(ind).bound();
    let (c, k) = (cx.slot(ind), cx.slot(k));
    cx.row_with(
        "ctor-parent",
        &[("c", c), ("k", k), ("i", i), ("j", j)],
        &[("root", Field::Digest(root))],
        None,
    );
}

/// `BlockSpecPrefix(u, np, count, i, ·)` for `i ≤ count` over the member specifications of the
/// block of `ind`: one `block-spec-prefix` row.
pub fn block_spec_prefix(cx: &mut Cx, ind: Name) {
    let b = cx.source_block(ind);
    cx.row_with(
        "block-spec-prefix",
        &[
            ("u", b.universes),
            ("params", b.params),
            ("count", b.specs.len() as u64),
        ],
        &[("specs", Field::Digests(b.specs.clone()))],
        None,
    );
}
