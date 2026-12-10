# Nested public certificate: `apps` rules

Rule inventory of the `apps` family, in the format of `docs/rules.md` section 14.1. The schema
of each rule is in `apps.json` next to this file; `crates/vlean-cert/tests/schema.rs` checks
that the two agree.

| Rule | Required base fields by type | Conclusion | Ranked premises in index order |
|---|---|---|---|
| `np-apps-repf-bvar` | E: `e`; EA: `f` | `NpRepF(e,f)=e` | — |
| `np-apps-repf-hit` | E: `e, x`; EA: `f`; N: `i` | `NpRepF(e,f)=x` | — |
| `np-apps-repf-keep` | E: `e, x`; EA: `f`; N: `i` | `NpRepF(e,f)=e` | — |
| `np-apps-repf-high` | E: `e`; EA: `f`; N: `i` | `NpRepF(e,f)=e` | — |
| `np-apps-repf-sort` | E: `e`; EA: `f` | `NpRepF(e,f)=e` | — |
| `np-apps-repf-const` | E: `e`; EA: `f` | `NpRepF(e,f)=e` | — |
| `np-apps-repf-app` | E: `a, a_prime, e, h, h_prime, out`; EA: `f` | `NpRepF(e,f)=out` | — |
| `np-apps-repf-lam` | E: `body, body_prime, e, out, t, t_prime`; EA: `f` | `NpRepF(e,f)=out` | — |
| `np-apps-repf-pi` | E: `body, body_prime, e, out, t, t_prime`; EA: `f` | `NpRepF(e,f)=out` | — |
| `np-apps-repf-let` | E: `body, body_prime, e, out, t, t_prime, x, x_prime`; EA: `f` | `NpRepF(e,f)=out` | — |
| `np-apps-repf-lit` | E: `e`; EA: `f` | `NpRepF(e,f)=e` | — |
| `np-apps-repf-proj` | E: `e, out, t, t_prime`; EA: `f` | `NpRepF(e,f)=out` | — |
| `np-apps-erase-bvar` | E: `e` | `NpErase(e)=e` | — |
| `np-apps-erase-fvar` | E: `e, out, s`; L: `l`; N: `i` | `NpErase(e)=out` | — |
| `np-apps-erase-sort` | E: `e` | `NpErase(e)=e` | — |
| `np-apps-erase-const` | E: `e` | `NpErase(e)=e` | — |
| `np-apps-erase-app` | E: `a, a_prime, e, h, h_prime, out` | `NpErase(e)=out` | — |
| `np-apps-erase-lam` | E: `body, body_prime, e, out, t, t_prime` | `NpErase(e)=out` | — |
| `np-apps-erase-pi` | E: `body, body_prime, e, out, t, t_prime` | `NpErase(e)=out` | — |
| `np-apps-erase-let` | E: `body, body_prime, e, out, t, t_prime, x, x_prime` | `NpErase(e)=out` | — |
| `np-apps-erase-lit` | E: `e` | `NpErase(e)=e` | — |
| `np-apps-erase-proj` | E: `e, out, t, t_prime` | `NpErase(e)=out` | — |
| `np-apps-phapp-const` | E: `e`; LA: `us`; C: `c`; N: `b` | `NpPhApp(e,b,0)=(1,c,us)` | — |
| `np-apps-phapp-step` | E: `e, f, x`; N: `b, c, k, ok, us` | `NpPhApp(e,b,k+1)=(ok,c,us)` | — |
| `np-apps-phapp-badidx` | E: `e, f, x`; N: `b, j, k` | `NpPhApp(e,b,k+1)=(0,0,0)` | — |
| `np-apps-phapp-badkind` | E: `e, f, x`; N: `b, k` | `NpPhApp(e,b,k+1)=(0,0,0)` | — |
| `np-apps-phapp-zero` | E: `e`; N: `b` | `NpPhApp(e,b,0)=(0,0,0)` | — |
| `np-apps-phapp-constn` | E: `e`; N: `b, k` | `NpPhApp(e,b,k+1)=(0,0,0)` | — |
| `np-apps-phapp-other` | E: `e`; N: `b, n` | `NpPhApp(e,b,n)=(0,0,0)` | — |
| `np-apps-repapps-app-hit` | E: `e, entry, out, s`; L: `l`; EA: `names, pre`; LA: `us`; C: `c`; N: `b, m, n` | `NpRepApps(e,names,us,b,n)=out` | — |
| `np-apps-repapps-app-nophapp` | E: `a, a_prime, e, h, h_prime, out`; EA: `names`; LA: `us`; N: `b, n` | `NpRepApps(e,names,us,b,n)=out` | — |
| `np-apps-repapps-app-levels` | E: `a, a_prime, e, h, h_prime, out`; EA: `names`; LA: `us, v`; C: `c`; N: `b, n` | `NpRepApps(e,names,us,b,n)=out` | — |
| `np-apps-repapps-app-member` | E: `a, a_prime, e, h, h_prime, out`; EA: `names`; LA: `us`; C: `c`; N: `b, n` | `NpRepApps(e,names,us,b,n)=out` | — |
| `np-apps-repapps-const-hit` | E: `e, entry, out, s`; L: `l`; EA: `names, pre`; LA: `us`; C: `c`; N: `b, m, n` | `NpRepApps(e,names,us,b,n)=out` | — |
| `np-apps-repapps-const-nophapp` | E: `e`; EA: `names`; LA: `us`; N: `b, n` | `NpRepApps(e,names,us,b,n)=e` | — |
| `np-apps-repapps-const-levels` | E: `e`; EA: `names`; LA: `us, v`; C: `c`; N: `b, n` | `NpRepApps(e,names,us,b,n)=e` | — |
| `np-apps-repapps-const-member` | E: `e`; EA: `names`; LA: `us`; C: `c`; N: `b, n` | `NpRepApps(e,names,us,b,n)=e` | — |
| `np-apps-repapps-lam` | E: `body, body_prime, e, out, t, t_prime`; EA: `names`; LA: `us`; N: `b, n` | `NpRepApps(e,names,us,b,n)=out` | — |
| `np-apps-repapps-pi` | E: `body, body_prime, e, out, t, t_prime`; EA: `names`; LA: `us`; N: `b, n` | `NpRepApps(e,names,us,b,n)=out` | — |
| `np-apps-repapps-let` | E: `body, body_prime, e, out, t, t_prime, x, x_prime`; EA: `names`; LA: `us`; N: `b, n` | `NpRepApps(e,names,us,b,n)=out` | — |
| `np-apps-repapps-proj` | E: `e, out, t, t_prime`; EA: `names`; LA: `us`; N: `b, n` | `NpRepApps(e,names,us,b,n)=out` | — |
| `np-apps-repapps-bvar` | E: `e`; EA: `names`; LA: `us`; N: `b, n` | `NpRepApps(e,names,us,b,n)=e` | — |
| `np-apps-repapps-fvar` | E: `e`; EA: `names`; LA: `us`; N: `b, n` | `NpRepApps(e,names,us,b,n)=e` | — |
| `np-apps-repapps-sort` | E: `e`; EA: `names`; LA: `us`; N: `b, n` | `NpRepApps(e,names,us,b,n)=e` | — |
| `np-apps-repapps-lit` | E: `e`; EA: `names`; LA: `us`; N: `b, n` | `NpRepApps(e,names,us,b,n)=e` | — |
| `np-apps-repconst-bvar` | E: `e`; EA: `holes, names`; LA: `us` | `NpRepConst(e,names,us,holes)=e` | — |
| `np-apps-repconst-fvar` | E: `e`; EA: `holes, names`; LA: `us` | `NpRepConst(e,names,us,holes)=e` | — |
| `np-apps-repconst-sort` | E: `e`; EA: `holes, names`; LA: `us` | `NpRepConst(e,names,us,holes)=e` | — |
| `np-apps-repconst-lit` | E: `e`; EA: `holes, names`; LA: `us` | `NpRepConst(e,names,us,holes)=e` | — |
| `np-apps-repconst-hit` | E: `e, entry, out`; EA: `holes, names, pre`; LA: `us`; C: `c`; N: `t` | `NpRepConst(e,names,us,holes)=out` | — |
| `np-apps-repconst-miss-range` | E: `e, entry`; EA: `holes, names, pre`; LA: `us`; C: `c`; N: `t` | `NpRepConst(e,names,us,holes)=e` | — |
| `np-apps-repconst-miss-member` | E: `e`; EA: `holes, names`; LA: `us`; C: `c` | `NpRepConst(e,names,us,holes)=e` | — |
| `np-apps-repconst-miss-levels` | E: `e`; EA: `holes, names`; LA: `us, v` | `NpRepConst(e,names,us,holes)=e` | — |
| `np-apps-repconst-app` | E: `a, a_prime, e, h, h_prime, out`; EA: `holes, names`; LA: `us` | `NpRepConst(e,names,us,holes)=out` | — |
| `np-apps-repconst-lam` | E: `body, body_prime, e, out, t, t_prime`; EA: `holes, names`; LA: `us` | `NpRepConst(e,names,us,holes)=out` | — |
| `np-apps-repconst-pi` | E: `body, body_prime, e, out, t, t_prime`; EA: `holes, names`; LA: `us` | `NpRepConst(e,names,us,holes)=out` | — |
| `np-apps-repconst-let` | E: `body, body_prime, e, out, t, t_prime, x, x_prime`; EA: `holes, names`; LA: `us` | `NpRepConst(e,names,us,holes)=out` | — |
| `np-apps-repconst-proj` | E: `e, out, t, t_prime`; EA: `holes, names`; LA: `us` | `NpRepConst(e,names,us,holes)=out` | — |
