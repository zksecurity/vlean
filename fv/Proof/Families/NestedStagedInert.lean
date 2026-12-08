import Proof.Families.NestedFormerNames
import Proof.Families.NestedSourcesBridge
import Spec.Rules.Families.NestedPublicWalk

/-!
Inert leaves see the prior families and the block's newly staged formers.
The old records survive the stage, and new formers are read as inductives.
The internal naming gives both kinds of head names that are not Nat operations.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedStagedInert
open VLean.Core VLean.Core.Admission VLean.Core.Families VLean.Core.Families.Nested
  VLean.CoreSoundness VLean.TermAdmission VLean.TermAdmission.PublicRename
  VLean.FamilySoundness.NestedInertBridge VLean.FamilySoundness.NestedFormerNames
  VLean.FamilySoundness.NestedSourceEnv VLean.FamilySoundness.NestedSourcesBridge
  VLean.Families.NestedLiteralWalk VLean.Families.NestedLiteralWhnf

theorem isInd_formerStage {before : Context} {p : PublicBlock} {roles : Roles} {i : Nat}
    (h : (PublicCheck.formerStage before p roles).2.isInd i = true) :
    before.2.isInd i = true ∨ ∃ m ∈ p.original.members, m.former.index = i :=
  isInd_published (roles := roles) (b := p.original) h

theorem former_name_not_natOp {xs : List Declaration} {Γ₀ : Context} (full : Admits xs Γ₀)
    {p : PublicBlock} (seen : Declaration.nested p ∈ xs) (base : ConLeche.Env)
    {m : Member} (hm : m ∈ p.original.members) :
    ¬ NatOpName ((historyNames xs (base.consts.map (·.name))).constant m.former.index) := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
  have entry := former_entry hi
  have mem : (m.former.index, m.former.name) ∈ (Declaration.nested p).constants := by
    exact List.mem_map.mpr ⟨m.former,
      List.mem_append_left _ (List.mem_map_of_mem entry), rfl⟩
  rw [historyNamesNested full seen mem]
  exact not_natOp_scoped _ _

theorem Inert.translate_staged {V : Type _} [ConLeche.SetTheory V]
    {xs prior : List Declaration} {Γ₀ before : Context} {p : PublicBlock}
    (full : Admits xs Γ₀) (suffix : prior <:+ xs) (previous : Admits prior before)
    (seen : Declaration.nested p ∈ xs) (base : ConLeche.Env)
    {a : Nat → List Nat → V}
    (s : HistoryModel V prior before (historyNames xs (base.consts.map (·.name))) a base)
    (ready : s.NestedReady) {env : ConLeche.Env} (keep : Keeps s.env env)
    (new : ∀ m ∈ p.original.members, ∃ cv caps,
      env.find? ((historyNames xs (base.consts.map (·.name))).constant m.former.index) =
        some (.indInfo cv caps))
    (roles : Roles) (ps : List ConLeche.Name) {e : Expr}
    (h : PublicCheck.Inert (PublicCheck.formerStage before p roles) e) :
    WalkWhnf env (term (declarationNames (historyNames xs (base.consts.map (·.name))) ps) id e) := by
  apply VLean.FamilySoundness.NestedInertBridge.Inert.translate _ ?_ ?_ h
  · intro i ind
    rcases isInd_formerStage ind with old | ⟨m, hm, rfl⟩
    · obtain ⟨cv, caps, hit⟩ := isInd_stored s ready previous old
      exact ⟨⟨cv, caps, keep _ _ hit⟩, formerName_not_natOp full suffix previous base old⟩
    · exact ⟨new m hm, former_name_not_natOp full seen base hm⟩
  · intro i k
    have old := kind_withTypes k
    obtain ⟨cv, hit⟩ := axiom_stored s previous old
    exact ⟨⟨cv, keep _ _ hit⟩, axiomName_not_natOp full suffix previous base old⟩

theorem RawInert.rename_staged {V : Type _} [ConLeche.SetTheory V]
    {xs prior : List Declaration} {Γ₀ before : Context} {p : PublicBlock}
    (full : Admits xs Γ₀) (suffix : prior <:+ xs) (previous : Admits prior before)
    (seen : Declaration.nested p ∈ xs) (base : ConLeche.Env)
    {a : Nat → List Nat → V}
    (s : HistoryModel V prior before (historyNames xs (base.consts.map (·.name))) a base)
    (ready : s.NestedReady) {env : ConLeche.Env} (keep : Keeps s.env env)
    (new : ∀ m ∈ p.original.members, ∃ cv caps,
      env.find? ((historyNames xs (base.consts.map (·.name))).constant m.former.index) =
        some (.indInfo cv caps))
    (r : ConLeche.Name → ConLeche.Name)
    (hr : ∀ i, r (PublicCheck.indexNames.constant i) =
      (historyNames xs (base.consts.map (·.name))).constant i)
    (roles : Roles) (ps : List ConLeche.Name) {e : ConLeche.Expr}
    (h : PublicCheck.RawInert (PublicCheck.formerStage before p roles) ps e) :
    WalkWhnf env (renameExpr r id e) := by
  obtain ⟨raw, rfl, inert⟩ := h
  rw [PublicCheck.encode, rename_term_decl r _ hr]
  exact Inert.translate_staged full suffix previous seen base s ready keep new roles ps inert

end VLean.FamilySoundness.NestedStagedInert
