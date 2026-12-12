# Nested public certificate: `tele` rules

Rule inventory of the `tele` family, in the format of `docs/rules.md` section 14.1. The schema
of each rule is in `tele.json` next to this file; `crates/vlean-cert/tests/schema.rs` checks
that the two agree.

| Rule | Required base fields by type | Conclusion | Ranked premises in index order |
|---|---|---|---|
| `np-tele-take-zero` | EA: `p, xs` | `NpTake(xs,0)=p` | — |
| `np-tele-take-nil` | EA: `p, xs`; N: `n` | `NpTake(xs,n+1)=p` | — |
| `np-tele-take-cons` | E: `a`; EA: `nil, p, q, single, tail, xs`; N: `n` | `NpTake(xs,n+1)=p` | — |
| `np-tele-dropl-zero` | EA: `xs` | `NpDropL(xs,0)=xs` | — |
| `np-tele-dropl-nil` | EA: `xs, ys`; N: `n` | `NpDropL(xs,n+1)=ys` | — |
| `np-tele-dropl-cons` | E: `a`; EA: `nil, single, tail, xs, ys`; N: `n` | `NpDropL(xs,n+1)=ys` | — |
| `np-tele-strip-zero` | E: `e`; EA: `ds` | `NpStrip(e,0)=(ds,e)` | — |
| `np-tele-strip-step` | E: `b, body, e, ty`; EA: `bs, ds, nil, single`; N: `k` | `NpStrip(e,k+1)=(ds,body)` | — |
| `np-tele-stripl-zero` | E: `e`; EA: `ds` | `NpStripL(e,0)=(ds,e)` | — |
| `np-tele-stripl-step` | E: `b, body, e, ty`; EA: `bs, ds, nil, single`; N: `k` | `NpStripL(e,k+1)=(ds,body)` | — |
| `np-tele-piall-step` | E: `b, e, res, ty`; EA: `bs, ds, nil, single`; N: `k` | `NpPiAll(e)=(k+1,ds,res)` | — |
| `np-tele-piall-stop` | E: `e`; EA: `ds` | `NpPiAll(e)=(0,ds,e)` | — |
| `np-tele-open-zero` | E: `e`; EA: `fvs`; N: `i` | `NpOpen(e,0,i)=(fvs,e)` | — |
| `np-tele-open-step` | E: `b, b_prime, body, dom, e, fv`; EA: `fvs, nil, rest, single`; N: `i, k` | `NpOpen(e,k+1,i)=(fvs,body)` | — |
| `np-tele-instpis-nil` | E: `e`; EA: `xs` | `NpInstPis(xs,e)=e` | — |
| `np-tele-instpis-step` | E: `a, b, b_prime, e, out`; EA: `nil, single, tail, xs` | `NpInstPis(xs,e)=out` | — |
| `np-tele-pdw-nil` | E: `e`; EA: `ds, xs` | `NpPiDomsWith(xs,e)=(ds,e)` | — |
| `np-tele-pdw-step` | E: `b, b_prime, d, e, rest, x`; EA: `d_single, ds, nil, single, tail, ws, xs` | `NpPiDomsWith(xs,e)=(ds,rest)` | — |
| `np-tele-bvarseq-nil` | EA: `xs`; N: `top` | `NpBvarSeq(xs,top)` | — |
| `np-tele-bvarseq-snoc` | E: `x`; EA: `p, xs`; N: `top` | `NpBvarSeq(xs,top)` | — |
| `np-tele-fvarseq-nil` | EA: `xs`; N: `base` | `NpFvarSeq(xs,base)` | — |
| `np-tele-fvarseq-snoc` | E: `s, x`; L: `l`; EA: `p, xs`; N: `base` | `NpFvarSeq(xs,base)` | — |
