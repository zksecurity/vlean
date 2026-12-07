import ConLeche.Semantics.Inductives.DeclBlock

set_option autoImplicit false
namespace VLean.Families.NestedPublicRun
open ConLeche ConLeche.Semantics

/-- Rejecting at the generated recursor stage is a failure of the run relation,
not only a choice the executable driver could have made differently. -/
theorem noRunOfRecursorError {env : Env} {block : List ConstantInfo} {p : BlockShape}
    {ms : List MemberShape} {q : BlockPass Env} {err : CheckError}
    (reduce : reduceMembers (m := CheckM) (pureOps .verified) env p.nP p.members = .ok ms)
    (pass : checkBlockPass (m := CheckM) (pureOps .verified) env { p with members := ms }
      (blockIsRec { p with members := ms }) = .ok q)
    (rejected : checkBlockRec (m := CheckM) (pureOps .verified)
      (consBlockCtors q.p.nP q.p.ctorGroups q.env₁) q.p (blockNestedBit q.p q.kinds)
      q.params q.tbl.toList q.rd q.cls block = .error err) :
    ¬ ∃ after, BlockRun env block p after := by
  rintro ⟨after, ms', reduce', _, _, run⟩
  have hm := Except.ok.inj (reduce'.symm.trans reduce)
  subst ms'
  obtain ⟨_, _, _, isRec, env₁, p₁, _, ctx, holes, rd, Ms, kinds, _, pos, st, _, out, _,
    hInd, _, hCtx, hCls, hPos, hSeeds, hIsRec, _, hRec, _, _, _, _, _⟩ := run
  subst isRec
  obtain ⟨_, _, qc, qh, qp, qs, qInd, _, qCtx, qCls, qPos, qSeeds, qParams, qTable⟩ :=
    checkBlockPass_inv pass
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (hInd.symm.trans qInd))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (hCtx.symm.trans qCtx))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (hCls.symm.trans qCls))
  obtain ⟨os, hp, hk, _⟩ := hPos
  obtain ⟨qsOut, hqp, hqk, _⟩ := qPos
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (hp.symm.trans hqp))
  have hs := Except.ok.inj (hSeeds.symm.trans qSeeds)
  rw [hk, ← hqk, hs, ← qTable, ← qParams, rejected] at hRec
  cases hRec

end VLean.Families.NestedPublicRun
