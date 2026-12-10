# Nested public certificate: `shift` rules

Rule inventory of the `shift` family, in the format of `docs/rules.md` section 14.1. The schema
of each rule is in `shift.json` next to this file; `crates/vlean-cert/tests/schema.rs` checks
that the two agree.

| Rule | Required base fields by type | Conclusion | Ranked premises in index order |
|---|---|---|---|
| `np-shift-inst1-skip` | E: `e, v`; N: `d` | `NpInst1(e,v,d)=e` | — |
| `np-shift-inst1-eq` | E: `e, v`; N: `d` | `NpInst1(e,v,d)=v` | — |
| `np-shift-inst1-gt` | E: `e, out, v`; N: `d, i` | `NpInst1(e,v,d)=out` | — |
| `np-shift-inst1-app` | E: `a, a_prime, e, f, f_prime, out, v`; N: `d` | `NpInst1(e,v,d)=out` | — |
| `np-shift-inst1-lam` | E: `b, b_prime, e, out, t, t_prime, v`; N: `d` | `NpInst1(e,v,d)=out` | — |
| `np-shift-inst1-pi` | E: `b, b_prime, e, out, t, t_prime, v`; N: `d` | `NpInst1(e,v,d)=out` | — |
| `np-shift-inst1-let` | E: `b, b_prime, e, out, t, t_prime, v, x, x_prime`; N: `d` | `NpInst1(e,v,d)=out` | — |
| `np-shift-inst1-proj` | E: `e, out, t, t_prime, v`; N: `d` | `NpInst1(e,v,d)=out` | — |
