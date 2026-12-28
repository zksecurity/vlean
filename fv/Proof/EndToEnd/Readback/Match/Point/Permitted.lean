import Proof.EndToEnd.Context

/-! The resolver accepts an axiom only as a copy of one of the three
permitted records. In particular the consumer's `Quot.sound` is the
quotient pin that the public reader puts at that name. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open ConLeche
open private checkDeclaration resolveClaim Visit.order from Proof.EndToEnd.Encoder
open private forM_eq_some from Proof.EndToEnd.Context

theorem Resolved.permitted {claim : Claim} {order : List Declaration} {cv : ConstantVal}
    (resolved : resolveClaim claim = some order) (mem : .axiomDecl cv ∈ claim.context) :
    ∃ p ∈ claim.allowed, matchesConstant cv (permissionRecord p) = true := by
  have scheduled := (resolveClaim_resolved resolved).mem_iff.mpr mem
  unfold resolveClaim at resolved
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp resolved
  obtain ⟨⟨owners, entries⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨done, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, checked, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl : (Visit.order done).reverse = order := Option.some.inj h
  have one := forM_eq_some _ _ checked _ (List.mem_reverse.mp scheduled)
  unfold checkDeclaration at one
  obtain ⟨_, _, one⟩ := Option.bind_eq_some_iff.mp one
  obtain ⟨p, found, _⟩ := Option.bind_eq_some_iff.mp one
  exact ⟨p, List.mem_of_find?_eq_some found,
    List.find?_some (p := fun p => matchesConstant cv (permissionRecord p)) found⟩

/-- The constants of a permitted axiom are its own record. -/
theorem permitted_constants {cv : ConstantVal} {p : Permission}
    (ok : matchesConstant cv (permissionRecord p) = true) :
    (Declaration.axiomDecl cv).constants = [.axiomInfo cv] := by
  have eq : cv = (permissionRecord p).atLps cv.levelParams :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  have name : cv.name = (permissionRecord p).name :=
    (congrArg ConstantVal.name eq :)
  have plain (h : (permissionRecord p).name ≠ quotSoundName ∧
      (permissionRecord p).name ≠ sorryAxName) :
      (Declaration.axiomDecl cv).constants = [.axiomInfo cv] := by
    rw [Declaration.constants, ite_eq_right (name ▸ h.1), ite_eq_right (name ▸ h.2)]
  cases p
  · exact plain (by decide)
  · exact plain (by decide)
  · have sound : cv.name = quotSoundName := name.trans (by decide)
    rw [Declaration.constants, ite_eq_left sound]
    exact congrArg (fun x => [ConstantInfo.axiomInfo x]) eq.symm

end VLean.EndToEnd.Encoder
