# Nested public certificate: `occur` rules

Rule inventory of the `occur` family, in the format of `docs/rules.md` section 14.1. The schema
of each rule is in `occur.json` next to this file; `crates/vlean-cert/tests/schema.rs` checks
that the two agree.

| Rule | Required base fields by type | Conclusion | Ranked premises in index order |
|---|---|---|---|
| `np-occur-occ-bvar` | EA: `names`; E: `e`; N: `hi, lo` | `NpOcc(e,names,lo,hi)=0` | — |
| `np-occur-occ-sort` | EA: `names`; E: `e`; N: `hi, lo` | `NpOcc(e,names,lo,hi)=0` | — |
| `np-occur-occ-lit` | EA: `names`; E: `e`; N: `hi, lo` | `NpOcc(e,names,lo,hi)=0` | — |
| `np-occur-occ-fvar` | EA: `names`; E: `e`; N: `bit, hi, lo` | `NpOcc(e,names,lo,hi)=bit` | — |
| `np-occur-occ-const` | EA: `names`; E: `e`; N: `bit, hi, lo` | `NpOcc(e,names,lo,hi)=bit` | — |
| `np-occur-occ-app` | EA: `names`; E: `e`; N: `b0, b1, bit, hi, lo` | `NpOcc(e,names,lo,hi)=bit` | — |
| `np-occur-occ-lam` | EA: `names`; E: `e`; N: `b0, b1, bit, hi, lo` | `NpOcc(e,names,lo,hi)=bit` | — |
| `np-occur-occ-pi` | EA: `names`; E: `e`; N: `b0, b1, bit, hi, lo` | `NpOcc(e,names,lo,hi)=bit` | — |
| `np-occur-occ-let` | EA: `names`; E: `e`; N: `b0, b1, b2, bit, hi, lo` | `NpOcc(e,names,lo,hi)=bit` | — |
| `np-occur-occ-proj` | EA: `names`; E: `e`; N: `b0, bit, hi, lo` | `NpOcc(e,names,lo,hi)=bit` | — |
| `np-occur-occany-end` | EA: `names, xs`; N: `hi, j, lo` | `NpOccAny(xs,names,lo,hi,j)=0` | — |
| `np-occur-occany-step` | EA: `names, xs`; E: `e`; N: `b0, b1, bit, hi, j, lo` | `NpOccAny(xs,names,lo,hi,j)=bit` | — |
| `np-occur-ment-const` | EA: `slots`; E: `e`; N: `bit` | `NpMent(e,slots)=bit` | — |
| `np-occur-ment-fvar` | EA: `slots`; E: `e`; N: `bit` | `NpMent(e,slots)=bit` | — |
| `np-occur-ment-app` | EA: `slots`; E: `e`; N: `b0, b1, bit` | `NpMent(e,slots)=bit` | — |
| `np-occur-ment-lam` | EA: `slots`; E: `e`; N: `b0, b1, bit` | `NpMent(e,slots)=bit` | — |
| `np-occur-ment-pi` | EA: `slots`; E: `e`; N: `b0, b1, bit` | `NpMent(e,slots)=bit` | — |
| `np-occur-ment-let` | EA: `slots`; E: `e`; N: `b0, b1, b2, bit` | `NpMent(e,slots)=bit` | — |
| `np-occur-ment-proj` | EA: `slots`; E: `e`; N: `b0, b1, bit` | `NpMent(e,slots)=bit` | — |
| `np-occur-ment-leaf` | EA: `slots`; E: `e` | `NpMent(e,slots)=0` | — |
| `np-occur-pdm-pi` | EA: `slots`; E: `e`; N: `b0, b1, bit` | `NpPiDomMent(e,slots)=bit` | — |
| `np-occur-pdm-other` | EA: `slots`; E: `e` | `NpPiDomMent(e,slots)=0` | — |
| `np-occur-pdo-zero` | EA: `names`; E: `e`; N: `hi, lo` | `NpPiDomsOcc(e,names,lo,hi,0)=0` | — |
| `np-occur-pdo-pi` | EA: `names`; E: `e`; N: `b0, b1, bit, hi, lo, n` | `NpPiDomsOcc(e,names,lo,hi,n)=bit` | — |
| `np-occur-pdo-short` | EA: `names`; E: `e`; N: `hi, lo, n` | `NpPiDomsOcc(e,names,lo,hi,n)=0` | — |
| `np-occur-bocc-skip` | E: `e`; N: `i` | `NpBOcc(e,i)=0` | — |
| `np-occur-bocc-bvar` | E: `e`; N: `bit, i` | `NpBOcc(e,i)=bit` | — |
| `np-occur-bocc-fvar` | E: `e`; N: `i` | `NpBOcc(e,i)=0` | — |
| `np-occur-bocc-sort` | E: `e`; N: `i` | `NpBOcc(e,i)=0` | — |
| `np-occur-bocc-const` | E: `e`; N: `i` | `NpBOcc(e,i)=0` | — |
| `np-occur-bocc-lit` | E: `e`; N: `i` | `NpBOcc(e,i)=0` | — |
| `np-occur-bocc-app` | E: `e`; N: `b0, b1, bit, i` | `NpBOcc(e,i)=bit` | — |
| `np-occur-bocc-lam` | E: `e`; N: `b0, b1, bit, i` | `NpBOcc(e,i)=bit` | — |
| `np-occur-bocc-pi` | E: `e`; N: `b0, b1, bit, i` | `NpBOcc(e,i)=bit` | — |
| `np-occur-bocc-let` | E: `e`; N: `b0, b1, b2, bit, i` | `NpBOcc(e,i)=bit` | — |
| `np-occur-bocc-proj` | E: `e`; N: `b0, bit, i` | `NpBOcc(e,i)=bit` | — |
| `np-occur-depth-app` | E: `e`; N: `n, n0, n1` | `NpDepth(e)=n` | — |
| `np-occur-depth-lam` | E: `e`; N: `n, n0, n1` | `NpDepth(e)=n` | — |
| `np-occur-depth-pi` | E: `e`; N: `n, n0, n1` | `NpDepth(e)=n` | — |
| `np-occur-depth-let` | E: `e`; N: `n, n0, n1, n2` | `NpDepth(e)=n` | — |
| `np-occur-depth-proj` | E: `e`; N: `n, n0` | `NpDepth(e)=n` | — |
| `np-occur-depth-leaf` | E: `e` | `NpDepth(e)=1` | — |
| `np-occur-wsc-fvar` | E: `e`; N: `d` | `NpWsc(e,d)` | — |
| `np-occur-wsc-app` | E: `e`; N: `d` | `NpWsc(e,d)` | — |
| `np-occur-wsc-lam` | E: `e`; N: `d` | `NpWsc(e,d)` | — |
| `np-occur-wsc-pi` | E: `e`; N: `d` | `NpWsc(e,d)` | — |
| `np-occur-wsc-let` | E: `e`; N: `d` | `NpWsc(e,d)` | — |
| `np-occur-wsc-proj` | E: `e`; N: `d` | `NpWsc(e,d)` | — |
| `np-occur-wsc-bvar` | E: `e`; N: `d` | `NpWsc(e,d)` | — |
| `np-occur-wsc-sort` | E: `e`; N: `d` | `NpWsc(e,d)` | — |
| `np-occur-wsc-const` | E: `e`; N: `d` | `NpWsc(e,d)` | — |
| `np-occur-wsc-lit` | E: `e`; N: `d` | `NpWsc(e,d)` | — |
| `np-occur-wsca-end` | EA: `xs`; N: `d, j` | `NpWscA(xs,d,j)` | — |
| `np-occur-wsca-step` | EA: `xs`; E: `e`; N: `d, j` | `NpWscA(xs,d,j)` | — |
| `np-occur-lplow-bvar` | E: `e`; N: `hi, lo` | `NpLpIn(e,lo,hi)` | — |
| `np-occur-lplow-fvar` | E: `e`; N: `hi, lo` | `NpLpIn(e,lo,hi)` | — |
| `np-occur-lplow-sort` | E: `e`; N: `hi, lo` | `NpLpIn(e,lo,hi)` | — |
| `np-occur-lplow-const` | E: `e`; N: `hi, lo` | `NpLpIn(e,lo,hi)` | — |
| `np-occur-lplow-app` | E: `e`; N: `hi, lo` | `NpLpIn(e,lo,hi)` | — |
| `np-occur-lplow-lam` | E: `e`; N: `hi, lo` | `NpLpIn(e,lo,hi)` | — |
| `np-occur-lplow-pi` | E: `e`; N: `hi, lo` | `NpLpIn(e,lo,hi)` | — |
| `np-occur-lplow-let` | E: `e`; N: `hi, lo` | `NpLpIn(e,lo,hi)` | — |
| `np-occur-lplow-lit` | E: `e`; N: `hi, lo` | `NpLpIn(e,lo,hi)` | — |
| `np-occur-lplow-proj` | E: `e`; N: `hi, lo` | `NpLpIn(e,lo,hi)` | — |
| `np-occur-lvlow-zero` | L: `l`; N: `hi, lo` | `NpLvIn(l,lo,hi)` | — |
| `np-occur-lvlow-succ` | L: `l`; N: `hi, lo` | `NpLvIn(l,lo,hi)` | — |
| `np-occur-lvlow-max` | L: `l`; N: `hi, lo` | `NpLvIn(l,lo,hi)` | — |
| `np-occur-lvlow-imax` | L: `l`; N: `hi, lo` | `NpLvIn(l,lo,hi)` | — |
| `np-occur-lvlow-param` | L: `l`; N: `hi, lo` | `NpLvIn(l,lo,hi)` | — |
| `np-occur-lvlowa-nil` | LA: `us`; N: `hi, lo` | `NpLvInA(us,lo,hi)` | — |
| `np-occur-lvlowa-cons` | L: `a`; LA: `nil, rest, single, us`; N: `hi, lo` | `NpLvInA(us,lo,hi)` | — |
| `np-occur-lbb-bvar` | E: `e`; N: `k` | `NpLBB(e,k)` | — |
| `np-occur-lbb-fvar` | E: `e`; N: `k` | `NpLBB(e,k)` | — |
| `np-occur-lbb-sort` | E: `e`; N: `k` | `NpLBB(e,k)` | — |
| `np-occur-lbb-const` | E: `e`; N: `k` | `NpLBB(e,k)` | — |
| `np-occur-lbb-lit` | E: `e`; N: `k` | `NpLBB(e,k)` | — |
| `np-occur-lbb-app` | E: `e`; N: `k` | `NpLBB(e,k)` | — |
| `np-occur-lbb-lam` | E: `e`; N: `k` | `NpLBB(e,k)` | — |
| `np-occur-lbb-pi` | E: `e`; N: `k` | `NpLBB(e,k)` | — |
| `np-occur-lbb-let` | E: `e`; N: `k` | `NpLBB(e,k)` | — |
| `np-occur-lbb-proj` | E: `e`; N: `k` | `NpLBB(e,k)` | — |
| `np-occur-nofv-bvar` | E: `e` | `NpNoFv(e)` | — |
| `np-occur-nofv-sort` | E: `e` | `NpNoFv(e)` | — |
| `np-occur-nofv-const` | E: `e` | `NpNoFv(e)` | — |
| `np-occur-nofv-lit` | E: `e` | `NpNoFv(e)` | — |
| `np-occur-nofv-app` | E: `e` | `NpNoFv(e)` | — |
| `np-occur-nofv-lam` | E: `e` | `NpNoFv(e)` | — |
| `np-occur-nofv-pi` | E: `e` | `NpNoFv(e)` | — |
| `np-occur-nofv-let` | E: `e` | `NpNoFv(e)` | — |
| `np-occur-nofv-proj` | E: `e` | `NpNoFv(e)` | — |
| `np-occur-scopea-nil` | EA: `xs`; N: `d, j` | `NpScopeA(xs,d,j)` | — |
| `np-occur-scopea-cons` | EA: `xs`; E: `x`; N: `d, j` | `NpScopeA(xs,d,j)` | — |
| `np-occur-neq-bvar` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-fvar-level` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-fvar-type` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-sort` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-const-slot` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-const-levels` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-app-f` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-app-a` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-lam-d` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-lam-b` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-pi-d` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-pi-b` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-let-t` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-let-v` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-let-b` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-nat` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-str` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-lit-kind` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-proj-slot` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-proj-idx` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-proj-e` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-kind` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-lbb-bound` | E: `e`; N: `k` | `NpLBB(e,k)` | — |
| `np-occur-nofv-bound` | E: `e` | `NpNoFv(e)` | — |
| `np-occur-lplow-bound` | E: `e`; N: `hi, lo` | `NpLpIn(e,lo,hi)` | — |
