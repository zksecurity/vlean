# Nested public certificate: `generator` rules

Rule inventory of the `generator` family, in the format of `docs/rules.md` section 14.1. The schema
of each rule is in `generator.json` next to this file; `crates/vlean-cert/tests/schema.rs` checks
that the two agree.

| Rule | Required base fields by type | Conclusion | Ranked premises in index order |
|---|---|---|---|
| `np-generator-scan-nil` | EA: `block`; C: `ctor`; N: `c, first` | `NpMinorScan(block,first,c,ctor,0,0,0)` | — |
| `np-generator-scan-hit` | EA: `block, ds`; LA: `lvls`; C: `ctor, ind`; N: `at, c, first, hits, n_ihs, s` | `NpMinorScan(block,first,c,ctor,s+1,hits+1,s)` | — |
| `np-generator-scan-miss` | EA: `block, ds`; LA: `lvls`; C: `ctor, ind, sctor`; N: `at, c, cls, first, hits, n_ihs, s` | `NpMinorScan(block,first,c,ctor,s+1,hits,at)` | — |
| `np-generator-scan-motive` | EA: `block, ds`; LA: `lvls`; C: `ctor, ind, sctor`; N: `at, c, cls, first, hits, n_ihs, s` | `NpMinorScan(block,first,c,ctor,s+1,hits,at)` | — |
| `np-generator-minorslot` | L: `hdr_sort`; EA: `block`; C: `ctor`; N: `c, first, hdr_is_prop, hdr_k, hdr_large, hdr_n_aux, hdr_n_cls, hdr_n_minors, hdr_n_p, hdr_n_recs, hdr_n_rules_tot, hdr_n_slots, hdr_n_tbls, hdr_nu, hdr_q, hdr_rec_prefix, hdr_recursive, s` | `NpMinorSlot(block,first,c,ctor,s)` | — |
| `np-generator-ihscan-nil` | EA: `block`; N: `first, i, s` | `NpIhScan(block,first,s,i,0,0,0)` | — |
| `np-generator-ihscan-hit` | EA: `block`; N: `cls, field, first, hits, i, l, s, t` | `NpIhScan(block,first,s,i,l+1,hits+1,cls)` | — |
| `np-generator-ihscan-miss` | EA: `block`; N: `cls, field, first, hits, i, l, s, t` | `NpIhScan(block,first,s,i,l+1,hits,t)` | — |
