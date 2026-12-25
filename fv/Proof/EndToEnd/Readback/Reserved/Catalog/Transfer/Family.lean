import Proof.EndToEnd.Readback.Reserved.Catalog.Transfer.Terms
import Proof.K.History.Stage.Context
import Proof.Families.NestedRelaxedRoleSlots

/-! A generated or built-in family identity mentions its own former and
earlier declarations of the catalog. It never mentions its constructors or
its recursor, so matching it over the names of the slots suffices. -/
set_option autoImplicit false
namespace VLean.EndToEnd.ReservedNames.Catalog
open Core Core.Admission Core.Families TermAdmission
open K.History (Assignment Admitted)
open K.History.Closure (familyKept formerEntry entryMember)
open FamilySoundness.NestedRelaxedRoleSlots (recNames_of_step)

/-- The names that a family may mention: its former, and any name of the
catalog which is not a constructor or the recursor of the family. -/
def outside (id : Reserved.FamilyIdentity) (n : ConLeche.Name) : Bool :=
  n == id.former.1 || (scope.contains n && !(id.constructors.map (·.1)).contains n &&
    !(n == id.former.1.str "rec"))

private def termOk (id : Reserved.FamilyIdentity) (e : ConLeche.Expr) : Bool :=
  within (outside id) e && projectionFree e

private def familyOk (id : Reserved.FamilyIdentity) : Bool :=
  termOk id id.former.2 && id.constructors.all fun c => termOk id c.2

private def identity (name : ConLeche.Name) : Option Reserved.FamilyIdentity :=
  (Reserved.familyRecord name).orElse fun _ => Reserved.generatedFamilies.lookup name

private theorem generated : Reserved.generatedFamilies.all (fun e => familyOk e.2) = true := by
  decide +kernel

private theorem identity_ok {name : ConLeche.Name} {id : Reserved.FamilyIdentity}
    (found : identity name = some id) : familyOk id = true := by
  unfold identity at found
  cases record : Reserved.familyRecord name with
  | some x =>
    obtain rfl : x = id := by simpa [record] using found
    unfold Reserved.familyRecord at record
    dsimp only at record
    split at record <;> try split at record <;> try split at record <;> try split at record <;>
      try split at record <;> try split at record
    all_goals first
      | (obtain rfl := Option.some.inj record.symm; subst_vars; decide +kernel)
      | contradiction
  | none =>
    obtain ⟨l, r, eq, _⟩ := List.lookup_eq_some_iff.mp (by simpa [record] using found)
    exact List.all_eq_true.mp generated _ (eq ▸ List.mem_append_right l (.head r))

private def localNames (h : Reserved.History) (m : Member) (i : Nat) : Option ConLeche.Name :=
  if i = m.former.index then some m.former.name else h i

private theorem matches_iff {h : Reserved.History} {B : Core.Families.Block} {m : Member}
    (only : B.members = [m]) : Reserved.blockMatches h B = true ↔
    ∃ id, identity m.former.name = some id ∧ id.numParams = B.numParams ∧
      Reserved.matchesType (localNames h m) m.former B.numUniverses
        ⟨id.former.1, id.levelParams, id.former.2⟩ = true ∧
      id.constructors.length = m.ctors.length ∧
      ∀ p ∈ m.ctors.zip id.constructors, Reserved.matchesType (localNames h m) p.1.toConstant
        B.numUniverses ⟨p.2.1, id.levelParams, p.2.2⟩ = true := by
  cases found : identity m.former.name with
  | none =>
    unfold identity at found
    simp only [Reserved.blockMatches, only, found, reduceCtorEq, false_and, exists_false, iff_false]
    exact Bool.false_ne_true
  | some id =>
    unfold identity at found
    simp only [Reserved.blockMatches, only, found, Option.some.injEq, exists_eq_left']
    change ((_ && _ && _ && _) = true) ↔ _
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, and_assoc]
    rfl

variable {ids : Assignment} {log : J0.Log} {ds : List Declaration} {Γ after : Context}
  {B : Core.Families.Block} {roles : Roles} {ann : Nat → Option Nat}

/-- A family that matches its record over the names of all slots also
matches it over the canonical names of the earlier history. -/
theorem Covered.family (covered : Covered ds) (admitted : Admitted ids log ds Γ)
    (step : FamilyStep roles ann Γ B after)
    (labels : ∀ e ∈ B.entries, ids.name e.constant.index = e.constant.name)
    (matched : Reserved.blockMatches (AllNamed ids) B = true) :
    Reserved.blockMatches (canonical ds) B = true := by
  obtain ⟨m, _, only, _⟩ := FamilySoundness.NestedRelaxedRoleSlots.blockMatches_decode matched
  have single : m ∈ B.members := only ▸ List.mem_singleton_self m
  obtain ⟨id, found, size, former, len, ctors⟩ := (matches_iff only).mp matched
  have formerName : m.former.name = id.former.1 := by
    simp only [Reserved.matchesType, Bool.and_eq_true, beq_iff_eq] at former
    exact former.1.1
  have ctorName : ∀ c ∈ m.ctors, c.name ∈ id.constructors.map (·.1) := by
    intro c hc
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hc
    have lt := (List.getElem?_eq_some_iff.mp hj).1
    have hit := List.getElem?_eq_getElem (l := id.constructors) (i := j) (by omega)
    have eq := ctors (c, id.constructors[j])
      (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hj, hit⟩))
    simp only [Reserved.matchesType, Bool.and_eq_true, beq_iff_eq] at eq
    exact List.mem_map.mpr ⟨_, List.mem_of_getElem? hit, eq.1.1.symm⟩
  have recursor := recNames_of_step step m single
  have good := identity_ok found
  simp only [familyOk, termOk, Bool.and_eq_true, List.all_eq_true] at good
  have kept := familyKept (K := K.History.Stage.Scope Γ B) step
    ⟨fun _ h => .inl h, fun x hx => .inr ⟨x, hx, rfl⟩⟩ m single
  have agree : ∀ i, K.History.Stage.Scope Γ B i →
      outside id ((localNames (AllNamed ids) m i).getD .anonymous) = true →
      localNames (AllNamed ids) m i = localNames (canonical ds) m i := by
    intro i typed inside
    unfold localNames at inside ⊢
    split
    · rfl
    · rename_i other
      rw [ite_eq_right other] at inside
      change outside id (ids.name i) = true at inside
      simp only [outside, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
        List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not,
        beq_eq_false_iff_ne] at inside
      rcases inside with own | ⟨⟨earlier, noCtor⟩, noRec⟩
      · obtain ⟨x, hx, eq⟩ := formerEntry single
        have label := labels x hx
        rw [eq, formerName, ← own] at label
        exact absurd (ids.labels label).symm other
      · rcases typed with old | ⟨x, hx, rfl⟩
        · exact covered.typed admitted old earlier
        · rw [labels x hx] at noCtor noRec
          obtain ⟨m', hm, eq⟩ := entryMember hx
          obtain rfl : m' = m := by simpa [only] using hm
          rcases eq with eq | eq | ⟨c, hc, eq⟩
          · exact absurd (congrArg Constant.index eq) other
          · exact absurd (by rw [eq, recursor, formerName]) noRec
          · exact absurd (eq ▸ ctorName c hc) noCtor
  have transfer {c : Constant} {n : ConLeche.Name} {e : ConLeche.Expr}
      (kept : CoreSoundness.Locality.Kept (K.History.Stage.Scope Γ B) c.type)
      (inside : within (outside id) e = true ∧ projectionFree e = true)
      (eq : Reserved.matchesType (localNames (AllNamed ids) m) c B.numUniverses
        ⟨n, id.levelParams, e⟩ = true) :
      Reserved.matchesType (localNames (canonical ds) m) c B.numUniverses
        ⟨n, id.levelParams, e⟩ = true := by
    have read := eq
    simp only [Reserved.matchesType, Bool.and_eq_true, beq_iff_eq] at read
    exact type_congr agree
      (references_of_kept kept (by rw [← read.2] at inside; exact inside.2)) inside.1 eq
  refine (matches_iff only).mpr ⟨id, found, size, transfer kept.former good.1 former, len, ?_⟩
  intro p hp
  have parts := List.of_mem_zip hp
  exact transfer (kept.ctors _ parts.1).1 (good.2 _ parts.2) (ctors p hp)

end VLean.EndToEnd.ReservedNames.Catalog
