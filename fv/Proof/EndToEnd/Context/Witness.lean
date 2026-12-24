import Proof.EndToEnd.Context
import Proof.EndToEnd.ModelTransfer.False
import ConLeche.Semantics.IsModelBasis

/-! The context theorems are not vacuous. The raw `False` claim resolves to
its one-declaration context. Adding an unrelated header `stray : False`
leaves no joint model, and the resolver rejects it because the target type
does not reach the header. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open ConLeche

open private resolveClaim indexContext visit declNames declDeps exprDeps checkDeclaration checkPins
  Owners reservedTarget arithmeticPins interfacePins annotationPins rootName
  from Proof.EndToEnd.Encoder
open private falseFormer falseRec from Proof.EndToEnd.ModelTransfer.False

/-- The resolver accepts the raw `False` claim and schedules its context. -/
theorem rawFalseClaim_resolves : resolveClaim rawFalseClaim = some rawFalseClaim.context := by
  have context : rawFalseClaim.context =
      [.indDecl [falseFormer {}, falseRec (.num .anonymous 0)] 0] := rfl
  have target : rawFalseClaim.target.name = .str .anonymous "falseId" := rfl
  have names : declNames (.indDecl [falseFormer {}, falseRec (.num .anonymous 0)] 0) =
      [falseName, falseName.str "rec"] := rfl
  have roots : exprDeps [] rawFalseClaim.target.type = [falseName] := by decide
  have deps : declDeps (.indDecl [falseFormer {}, falseRec (.num .anonymous 0)] 0) = [] := by
    decide
  have reserved : reservedTarget (.str .anonymous "falseId") = false := by decide
  have owner : ∀ h, ((Std.HashMap.insert (∅ : Owners) falseName 0).insert
      (falseName.str "rec") 0)[falseName]'h = 0 := by
    intro h
    simp +decide [Std.HashMap.getElem_insert]
  unfold resolveClaim indexContext
  rw [roots, context, target, reserved]
  simp +decide [List.forIn_cons, List.forIn_nil, names, deps, visit, checkDeclaration, checkPins,
    arithmeticPins, interfacePins, annotationPins, rootName, owner, Std.HashSet.size_insert]

/-- A satisfiable instance of the main hypothesis with a nonempty context. -/
theorem rawFalseClaim_resolved : Resolved rawFalseClaim rawFalseClaim.context :=
  resolveClaim_resolved rawFalseClaim_resolves

/-- The whole claim program succeeds on it as well. -/
theorem rawFalseClaim_encodes : (claimProgram rawFalseClaim).isSome := by
  rw [claimProgram, rawFalseClaim_resolves]
  cbv

/-- A theorem header with the statement `False` that nothing refers to. -/
def strayHeader : Declaration :=
  .thmDecl ⟨.str .anonymous "stray", [], .const falseName []⟩ (.bvar 0)

/-- The raw `False` claim with the unrelated header added to its context. -/
def strayClaim : Claim :=
  { rawFalseClaim with context := rawFalseClaim.context ++ [strayHeader] }

/-- The extra header makes the claim unsatisfiable. -/
theorem strayClaim_noModel (V : Type _) [SetTheory V] : ¬ HasModel V strayClaim := by
  rintro ⟨model, modeled⟩
  have empty := modeled.false_empty
    ⟨.num .anonymous 0, falseRec (.num .anonymous 0), by decide, rfl⟩
  have stray := modeled.mem_of_hasRecord (n := .str .anonymous "stray") (ps := [])
    (T := .const falseName [])
    ⟨.thmInfo ⟨.str .anonymous "stray", [], .const falseName []⟩, by decide, rfl⟩ [] rfl
  simp only [Expr.eval, List.map_nil] at stray
  rw [empty] at stray
  exact SetTheory.not_mem_empty _ stray

/-- Only the `False` block is reachable from the target type. -/
theorem strayClaim_reachable {d : Declaration} (h : Reachable strayClaim d) :
    d = .indDecl [falseFormer {}, falseRec (.num .anonymous 0)] 0 := by
  have roots : exprDeps [] strayClaim.target.type = [falseName] := by decide
  have deps : declDeps (.indDecl [falseFormer {}, falseRec (.num .anonymous 0)] 0) = [] := by
    decide
  induction h with
  | root mem dep owns =>
    rw [roots] at dep
    obtain rfl := List.mem_singleton.mp dep
    change _ ∈ [.indDecl [falseFormer {}, falseRec (.num .anonymous 0)] 0, strayHeader] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · rfl
    · obtain rfl := List.mem_singleton.mp mem
      revert owns
      decide
  | step _ _ dep _ ih =>
    rw [ih, deps] at dep
    cases dep

theorem strayHeader_unreachable : ¬ Reachable strayClaim strayHeader := fun h => by
  have := strayClaim_reachable h
  revert this
  decide

/-- The resolver rejects the claim, by the reachability theorem alone. -/
theorem strayClaim_rejected : resolveClaim strayClaim = none :=
  resolveClaim_eq_none_of_unreachable (d := strayHeader) (by decide) strayHeader_unreachable

theorem strayClaim_not_encoded : encode strayClaim = pure none :=
  encode_eq_none_of_unreachable (d := strayHeader) (by decide) strayHeader_unreachable

#print axioms rawFalseClaim_resolves
#print axioms rawFalseClaim_resolved
#print axioms rawFalseClaim_encodes
#print axioms strayClaim_noModel
#print axioms strayHeader_unreachable
#print axioms strayClaim_rejected
#print axioms strayClaim_not_encoded

end VLean.EndToEnd.Encoder
