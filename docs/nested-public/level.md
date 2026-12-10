# Nested public certificate: `level` rules

Rule inventory of the `level` family, in the format of `docs/rules.md` section 14.1. The schema
of each rule is in `level.json` next to this file; `crates/vlean-cert/tests/schema.rs` checks
that the two agree.

| Rule | Required base fields by type | Conclusion | Ranked premises in index order |
|---|---|---|---|
| `np-level-neq-kind` | L: `l, r` | `ClNeq(l,r)` | — |
| `np-level-neq-param` | L: `l, r` | `ClNeq(l,r)` | — |
| `np-level-neq-succ` | L: `l, r` | `ClNeq(l,r)` | — |
| `np-level-neq-max-l` | L: `l, r` | `ClNeq(l,r)` | — |
| `np-level-neq-max-r` | L: `l, r` | `ClNeq(l,r)` | — |
| `np-level-neq-imax-l` | L: `l, r` | `ClNeq(l,r)` | — |
| `np-level-neq-imax-r` | L: `l, r` | `ClNeq(l,r)` | — |
| `np-level-lvneqa-len` | LA: `us, vs` | `NpLvNeqA(us,vs)` | — |
| `np-level-lvneqa-at` | L: `a, b`; LA: `us, vs`; N: `i` | `NpLvNeqA(us,vs)` | — |
| `np-level-subst-zero` | L: `l, out`; LA: `us` | `NpLSubst(l,us)=out` | — |
| `np-level-subst-succ` | L: `l, out`; LA: `us` | `NpLSubst(l,us)=out` | — |
| `np-level-subst-max` | L: `l, out`; LA: `us` | `NpLSubst(l,us)=out` | — |
| `np-level-subst-imax` | L: `l, out`; LA: `us` | `NpLSubst(l,us)=out` | — |
| `np-level-subst-hit` | L: `l, out`; LA: `us` | `NpLSubst(l,us)=out` | — |
| `np-level-subst-keep` | L: `l, out`; LA: `us` | `NpLSubst(l,us)=out` | — |
| `np-level-substa-nil` | LA: `out, us, vs` | `NpLSubstA(vs,us)=out` | — |
| `np-level-substa-snoc` | LA: `out, us, vs` | `NpLSubstA(vs,us)=out` | — |
| `np-level-subst1-zero` | L: `l, out, v`; N: `p` | `NpLSubst1(l,p,v)=out` | — |
| `np-level-subst1-succ` | L: `l, out, v`; N: `p` | `NpLSubst1(l,p,v)=out` | — |
| `np-level-subst1-max` | L: `l, out, v`; N: `p` | `NpLSubst1(l,p,v)=out` | — |
| `np-level-subst1-imax` | L: `l, out, v`; N: `p` | `NpLSubst1(l,p,v)=out` | — |
| `np-level-subst1-hit` | L: `l, v`; N: `p` | `NpLSubst1(l,p,v)=v` | — |
| `np-level-subst1-keep` | L: `l, out, v`; N: `p` | `NpLSubst1(l,p,v)=out` | — |
