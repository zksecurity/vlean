import Proof.Families.ProjectionBodies
import ConLeche.Model.Inductives.BlockTables
import ConLeche.Model.Rules.OpenKit

set_option autoImplicit false
namespace VLean.Core.Families
open VLean.TermAdmission ConLeche.Model

private theorem lastDomain (i : Nat) {t rest : ConLeche.Expr} {ds : List ConLeche.Expr}
    (cut : t.stripPis (i+1) = some (ds,rest)) : ds[i]? = some (piDom i t) := by
  induction i generalizing t ds with
  | zero =>
    cases t <;> try contradiction
    case forallE a body =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj cut)
      rfl
  | succ i ih =>
    cases t <;> try contradiction
    case forallE a body =>
      obtain ⟨⟨tail,_⟩,ht,h⟩ := Option.map_eq_some_iff.mp cut
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ih ht

/-- At every field position the stored projection body is the domain of
the corresponding constructor binder, with the earlier projections supplied. -/
theorem storedField {tbl : ConLeche.ProjTable} {T : ConLeche.Expr}
    (fields : ConLeche.structProjBodies tbl.structName tbl.numParams tbl.numFields T = some tbl.bodies)
    (raw : (T.stripPis (tbl.numParams+tbl.numFields)).isSome = true) (bounded : T.looseBVarsBounded 0 = true)
    {i : Nat} (hi : i < tbl.numFields) (us : List ConLeche.Level) (ps : List ConLeche.Expr) (x : ConLeche.Expr)
    (len : ps.length = tbl.numParams) (cx : x.looseBVarsBounded 0 = true)
    (cp : ∀ a ∈ ps, a.looseBVarsBounded 0 = true) {a b : ConLeche.Expr}
    (res : ConLeche.piResidual (T.instantiateLevelParams tbl.levelParams us)
      (ps ++ ConLeche.etaProjs tbl.structName x i) = some (.forallE a b)) : (tbl.entry i).typeAt us ps x = a := by
  obtain ⟨⟨ds,endBody⟩,cut⟩ := Option.isSome_iff_exists.mp (Rules.stripPis_mono raw
    (show tbl.numParams+i+1 ≤ tbl.numParams+tbl.numFields by omega))
  apply generatedProjectionBody bounded cut (lastDomain _ cut) _ us ps x len cx cp res
  change tbl.bodies.getD i default = _
  rw [array_getD_toList,structProjBodies_getD fields hi]
  simp [projArgs,List.reverse_append]

end VLean.Core.Families
