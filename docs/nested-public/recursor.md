# Nested public certificate: `recursor` rules

Rule inventory of the `recursor` family, in the format of `docs/rules.md` section 14.1. The schema
of each rule is in `recursor.json` next to this file; `crates/vlean-cert/tests/schema.rs` checks
that the two agree.

| Rule | Required base fields by type | Conclusion | Ranked premises in index order |
|---|---|---|---|
| `np-recursor-rec-outside` | E: `c_former_ty, g_ty, gty, inf_ty, ty`; EA: `block, c_ds`; L: `h_sort`; LA: `c_lvls`; C: `c_ind, slot`; N: `c_member, c_n_ctors, c_n_idx, c_n_pc, cls, first, g_h, h_is_prop, h_k, h_large, h_n_aux, h_n_cls, h_n_minors, h_n_p, h_n_recs, h_n_rules_tot, h_n_slots, h_n_tbls, h_nu, h_q, h_rec_prefix, h_recursive, inf_h, n_idx, n_rules, r, tgt` | `NpRecOk(block,first,r)` | — |
| `np-recursor-rec-many` | E: `c_former_ty, g_ty, gty, inf_ty, ty`; EA: `block, c_ds`; L: `h_sort`; LA: `c_lvls`; C: `c_ind, slot`; N: `c_member, c_n_ctors, c_n_idx, c_n_pc, cls, first, g_h, h_is_prop, h_k, h_large, h_n_aux, h_n_cls, h_n_minors, h_n_p, h_n_recs, h_n_rules_tot, h_n_slots, h_n_tbls, h_nu, h_q, h_rec_prefix, h_recursive, inf_h, n_idx, n_rules, r, tgt` | `NpRecOk(block,first,r)` | — |
| `np-recursor-rec-k` | E: `c_former_ty, g_ty, gty, inf_ty, ty`; EA: `block, c_ds`; L: `h_sort`; LA: `c_lvls`; C: `c_ind, slot`; N: `c_member, c_n_ctors, c_n_idx, c_n_pc, cls, first, g_h, h_is_prop, h_k, h_large, h_n_aux, h_n_cls, h_n_minors, h_n_p, h_n_recs, h_n_rules_tot, h_n_slots, h_n_tbls, h_nu, h_q, h_rec_prefix, h_recursive, inf_h, n_idx, n_rules, r, tgt` | `NpRecOk(block,first,r)` | — |
| `np-recursor-rec-prop` | E: `c_former_ty, g_ty, gty, inf_ty, ty`; EA: `block, c_ds`; L: `h_sort`; LA: `c_lvls`; C: `c_ind, slot`; N: `c_member, c_n_ctors, c_n_idx, c_n_pc, cls, first, g_h, h_is_prop, h_k, h_large, h_n_aux, h_n_cls, h_n_minors, h_n_p, h_n_recs, h_n_rules_tot, h_n_slots, h_n_tbls, h_nu, h_q, h_rec_prefix, h_recursive, inf_h, n_idx, n_rules, r, tgt` | `NpRecOk(block,first,r)` | — |
| `np-recursor-rec-fields` | E: `c_former_ty, g_ty, gty, inf_ty, ty`; EA: `block, c_ds`; L: `h_sort`; LA: `c_lvls`; C: `c_ind, k0_slot, slot`; N: `c_member, c_n_ctors, c_n_idx, c_n_pc, cls, first, g_h, h_is_prop, h_k, h_large, h_n_aux, h_n_cls, h_n_minors, h_n_p, h_n_recs, h_n_rules_tot, h_n_slots, h_n_tbls, h_nu, h_q, h_rec_prefix, h_recursive, inf_h, k0_nf, n_idx, n_rules, r, tgt` | `NpRecOk(block,first,r)` | — |
| `np-recursor-shape-nil` | EA: `block`; N: `first, r` | `NpShape(block,first,r,0)` | — |
| `np-recursor-shape-step` | E: `gen, gty, rhs, ty`; EA: `block`; C: `ctor, slot`; N: `cls, first, j, n_idx, n_rules, nf, r, tgt` | `NpShape(block,first,r,j+1)` | — |
| `np-recursor-keys-nil` | EA: `block`; N: `first, j, r` | `NpKeys(block,first,r,j,0)` | — |
| `np-recursor-keys-step` | E: `gen, gen2, rhs, rhs2`; EA: `block`; C: `ctor, ctor2`; N: `first, j, j2, nf, nf2, r` | `NpKeys(block,first,r,j,j2+1)` | — |
| `np-recursor-nested-plain` | E: `c_former_ty, gty, ty`; EA: `block, c_ds`; LA: `c_lvls`; C: `c_ind, slot`; N: `c_member, c_n_ctors, c_n_idx, c_n_pc, cls, first, n_idx, n_rules, r, tgt` | `NpNestedOk(block,first,r)` | — |
| `np-recursor-nested-aux` | E: `body, c_former_ty, dom, gty, head, ty`; EA: `args, block, bv, c_ds, ea, lifted, pins, pre`; L: `h_sort`; LA: `c_lvls, la`; C: `c_ind, slot`; N: `c_member, c_n_ctors, c_n_idx, c_n_pc, cls, first, h_is_prop, h_k, h_large, h_n_aux, h_n_cls, h_n_minors, h_n_p, h_n_recs, h_n_rules_tot, h_n_slots, h_n_tbls, h_nu, h_q, h_rec_prefix, h_recursive, n_idx, n_rules, r, tgt` | `NpNestedOk(block,first,r)` | — |
| `np-recursor-recty` | E: `grest, gty, inf_ty, srest, ty`; EA: `block, gfvs, sfvs`; L: `h_sort`; C: `slot`; N: `cls, first, h_is_prop, h_k, h_large, h_n_aux, h_n_cls, h_n_minors, h_n_p, h_n_recs, h_n_rules_tot, h_n_slots, h_n_tbls, h_nu, h_q, h_rec_prefix, h_recursive, inf_h, n_idx, n_rules, r, st_h, tgt` | `NpRecTy(block,first,r)` | — |
| `np-recursor-rectydom-nil` | EA: `block`; N: `first, r` | `NpRecTyDom(block,first,r,0)` | — |
| `np-recursor-rectydom-step` | E: `grest, gty, srest, ty, x, y`; EA: `block, gfvs, sfvs`; L: `h_sort`; C: `slot`; N: `cls, first, h_is_prop, h_k, h_large, h_n_aux, h_n_cls, h_n_minors, h_n_p, h_n_recs, h_n_rules_tot, h_n_slots, h_n_tbls, h_nu, h_q, h_rec_prefix, h_recursive, j, n_idx, n_rules, r, st_h, tgt` | `NpRecTyDom(block,first,r,j+1)` | — |
| `np-recursor-rule` | E: `gbody, gen, gty, inf_ty, rbody, rhs, ty, x_ty_d, x_ty_n`; EA: `a_chs, a_holes, a_member_apps, a_names, a_params, a_phs, a_recs, a_t_holes, block, rbs, rds`; L: `a_elim, h_sort`; LA: `a_id_lv, a_rec_lv, a_sh_lv`; C: `ctor, slot, x_slot`; N: `cls, first, h_is_prop, h_k, h_large, h_n_aux, h_n_cls, h_n_minors, h_n_p, h_n_recs, h_n_rules_tot, h_n_slots, h_n_tbls, h_nu, h_q, h_rec_prefix, h_recursive, inf_h, j, n_idx, n_rules, nf, r, tgt, x_nf, x_s` | `NpRuleOk(block,first,r,j)` | — |
| `np-recursor-resall-nil` | EA: `block, rbs`; N: `first, j, len, r` | `NpResAll(block,first,r,j,rbs,len)` | — |
| `np-recursor-resall-step` | E: `b`; EA: `block, rbs`; N: `first, i, j, r` | `NpResAll(block,first,r,j,rbs,i)` | — |
| `np-recursor-agree` | E: `gen, rhs, tg, ts`; EA: `block`; L: `h_sort`; C: `ctor`; N: `first, h1, h2, h3, h4, h_is_prop, h_k, h_large, h_n_aux, h_n_cls, h_n_minors, h_n_p, h_n_recs, h_n_rules_tot, h_n_slots, h_n_tbls, h_nu, h_q, h_rec_prefix, h_recursive, j, nf, r` | `NpRuleAgree(block,first,r,j)` | — |
| `np-recursor-recsstep-nil` | EA: `block`; N: `first` | `NpRecsStep(block,first,0,0)` | — |
| `np-recursor-recsstep-rule` | EA: `block`; N: `first, j, r` | `NpRecsStep(block,first,r,j+1)` | — |
| `np-recursor-recsstep-next` | E: `gty, ty`; EA: `block`; C: `slot`; N: `cls, first, j, n_idx, n_rules, r, tgt` | `NpRecsStep(block,first,r+1,0)` | — |
| `np-recursor-done` | EA: `block`; L: `h_sort`; N: `first, h_is_prop, h_k, h_large, h_n_aux, h_n_cls, h_n_minors, h_n_p, h_n_recs, h_n_rules_tot, h_n_slots, h_n_tbls, h_nu, h_q, h_rec_prefix, h_recursive` | `NpRecsDone(block,first)` | — |
