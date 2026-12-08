import Proof.TermAdmission.AutoParamPoint
import Proof.Families.AutoParamFamily
import Proof.Families.NestedSyntaxBlock

/-!
# The `autoParam` point and its ordinary family, as admitted declarations

At the activated dispatcher a point named `autoParam` is authenticated by `autoParamMatches` over the
preceding nested blocks. Over an admitted history `prior` with a nested `Lean.Syntax` witness at slot `s`,
and the prior `Syntax` and `missing` slots typed in its context:

* `admits_autoParam`: the wrapper point extends the history;
* `admits_autoParam_family`: the ordinary family `S : Type | mk : autoParam Syntax Syntax.missing → S`
  extends it in turn, its `autoParam` binder read through the role column the new point itself populates.
-/

set_option autoImplicit false
namespace VLean.TermAdmission.AutoParamAdmits
open Core Core.Admission Core.Families
open VLean.TermAdmission.AutoParamPoint
open VLean.FamilySoundness.NestedRelaxedAutoSlots (SyntaxWitnessAt)

/-- **The wrapper point extends an admitted history** that has a nested `Lean.Syntax` at `s`. -/
theorem admits_autoParam {prior : List Declaration} {before : Context} (prev : Admits prior before)
    {i s q : Nat} (fresh : Fresh before i) (names : NewNames prior (.point (point i s)))
    (hS : before.1.constType s 0 syntaxType q) (w : SyntaxWitnessAt prior s) :
    Admits (.point (point i s) :: prior) (publishPoint before (point i s)) :=
  .point prev names (autoParam_step fresh
    (fun _ => ReservedPointMatches.of_auto (autoParam_matches w)) hS)

theorem fresh_publish {before : Context} {i s f : Nat} (fresh : Fresh before f) (ne : f ≠ i) :
    Fresh (publishPoint before (point i s)) f := by
  intro n t q h
  rcases h with h | ⟨e, -, -⟩
  · exact fresh n t q h
  · exact ne e

/-- The wrapper point is canonical as `autoParam` at its own slot. -/
theorem canonical_auto {prior : List Declaration} {i s : Nat} (w : SyntaxWitnessAt prior s) :
    canonical (.point (point i s) :: prior) i = some Reserved.autoParamName := by
  have matched : Reserved.pointMatchesWithAutoParam (nestedBlocks prior) (canonical prior) (point i s) = true :=
    ReservedPointMatches.of_auto (autoParam_matches (i := i) w)
  have e : (i == (point i s).index) = true := beq_self_eq_true i
  unfold canonical
  simp only [Declaration.constants, List.lookup, e]
  simp only [matched]
  rfl

/-- The role column the new point populates: it reads `autoParam` at the point's slot. -/
theorem annotation_auto {prior : List Declaration} {i s : Nat}
    (w : SyntaxWitnessAt prior s) :
    Reserved.annotations (canonical (.point (point i s) :: prior)) i = some 2 := by
  unfold Reserved.annotations
  rw [canonical_auto w]
  simp [Reserved.autoParamName]

theorem annotation_not_zero (h : Reserved.History) (s : Nat) : Reserved.annotations h s ≠ some 0 := by
  unfold Reserved.annotations
  cases h s <;> simp <;> split <;> simp <;> split <;> simp

open Core.Families.Example.AutoParamFamily in
/-- **The ordinary family after the wrapper point.** -/
theorem admits_autoParam_family {prior : List Declaration} {before : Context} (prev : Admits prior before)
    {i s m q₁ q₂ f k r : Nat} (fresh : Fresh before i) (names : NewNames prior (.point (point i s)))
    (hS : before.1.constType s 0 syntaxType q₁) (hM : before.1.constType m 0 (.const s []) q₂)
    (w : SyntaxWitnessAt prior s)
    (hf : Fresh before f) (hk : Fresh before k) (hr : Fresh before r)
    (hsf : s ≠ f) (hmf : m ≠ f) (hfk : f ≠ k) (hfr : f ≠ r) (hkr : k ≠ r)
    (hik : i ≠ k) (hir : i ≠ r) (hif : i ≠ f)
    (familyNames : NewNames (.point (point i s) :: prior) (.family (block f k r i s m))) :
    Admits (.family (block f k r i s m) :: .point (point i s) :: prior)
      (published (Reserved.roles (canonical (.point (point i s) :: prior)))
        (publishPoint before (point i s)) (block f k r i s m)) := by
  refine .family (admits_autoParam prev fresh names hS w) ?_ familyNames ?_ ?_
  · intro e he
    change e ∈ [formerEntry f k r i s m, ctorEntry f k i s m, recEntry f k r i s m] at he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact fresh_publish hf hif.symm
    · exact fresh_publish hk hik.symm
    · exact fresh_publish hr hir.symm
  · intro e he prot
    exfalso
    change e ∈ [formerEntry f k r i s m, ctorEntry f k i s m, recEntry f k r i s m] at he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact absurd prot (show ¬ (name ∈ Reserved.protectedNames) by decide)
    · exact absurd prot (show ¬ (ConLeche.Name.str name "mk" ∈ Reserved.protectedNames) by decide)
    · exact absurd prot (show ¬ (ConLeche.Name.str name "rec" ∈ Reserved.protectedNames) by decide)
  · exact familyAfterPoint _ hS hM (annotation_auto w) (annotation_not_zero _ _) hif hsf hmf hik hir hfk hfr hkr

/-- **The toy `Lean.Syntax` block witnesses its slot** (the former at index `4`, `missing` at `5`): any history
holding it as a nested step has the `SyntaxWitnessAt` the `autoParam` point reads. -/
theorem syntaxWitness_toy {xs : List Declaration}
    (mem : Declaration.nested VLean.FamilySoundness.NestedSyntax.block ∈ xs) : SyntaxWitnessAt xs 4 :=
  ⟨_, mem, rfl, rfl, _, List.mem_singleton_self _, rfl, rfl, _, List.mem_cons_self, rfl, rfl, rfl⟩

end VLean.TermAdmission.AutoParamAdmits
