import Spec.TermAdmission.Admitted

/-! The constants mentioned by the identities of the protected families. Only
Char and String mention declarations outside their own block, and none of
those four declarations has a protected name. -/
set_option autoImplicit false
namespace VLean.K.History.Stage.Canonical
open Core.Admission

/-- The declarations outside the block that a protected family mentions. -/
def externals (former : ConLeche.Name) : List ConLeche.Name :=
  let root := ConLeche.Name.str .anonymous
  if former = ConLeche.charName then [root "UInt32", (root "UInt32").str "isValidChar"]
  else if former = ConLeche.stringName then [root "ByteArray", (root "ByteArray").str "IsValidUTF8"]
  else []

/-- Every constant of the term is in the list, and the term has no projections. -/
def within (names : List ConLeche.Name) : ConLeche.Expr → Bool
  | .const n _ => names.contains n
  | .fvar _ t => within names t
  | .app f a | .lam f a | .forallE f a => within names f && within names a
  | .letE t v b => within names t && within names v && within names b
  | .proj .. => false
  | _ => true

def identity (name : ConLeche.Name) : Option Reserved.FamilyIdentity :=
  (Reserved.familyRecord name).orElse fun _ => Reserved.generatedFamilies.lookup name

/-- The names of a family's former and constructors. Recursor names are never protected. -/
def names (id : Reserved.FamilyIdentity) : List ConLeche.Name :=
  id.former.1 :: id.constructors.map (·.1)

structure Scoped (id : Reserved.FamilyIdentity) : Prop where
  former : within (id.former.1 :: externals id.former.1) id.former.2 = true
  ctors : ∀ c ∈ id.constructors, within (id.former.1 :: externals id.former.1) c.2 = true
  own : ∀ c ∈ id.constructors, c.1 ∉ id.former.1 :: externals id.former.1
  recursor : id.former.1.str "rec" ∉ id.former.1 :: externals id.former.1

private def check (id : Reserved.FamilyIdentity) : Bool :=
  let scope := id.former.1 :: externals id.former.1
  !(names id).any Reserved.protectedNames.contains ||
    (within scope id.former.2 && id.constructors.all (fun c => within scope c.2 && !scope.contains c.1) &&
      !scope.contains (id.former.1.str "rec"))

private theorem scoped_of_check {id : Reserved.FamilyIdentity} (ok : check id = true)
    {n : ConLeche.Name} (mem : n ∈ names id) (locked : n ∈ Reserved.protectedNames) : Scoped id := by
  have hit : (names id).any Reserved.protectedNames.contains = true :=
    List.any_eq_true.mpr ⟨n, mem, List.contains_iff_mem.mpr locked⟩
  simp only [check, hit, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true,
    Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at ok
  exact ⟨ok.1.1, fun c h => (ok.1.2 c h).1, fun c h => (ok.1.2 c h).2, ok.2⟩

set_option maxRecDepth 10000 in
private theorem generated : Reserved.generatedFamilies.all (fun e => check e.2) = true := by decide

theorem identity_scoped {name n : ConLeche.Name} {id : Reserved.FamilyIdentity}
    (found : identity name = some id) (mem : n ∈ names id)
    (locked : n ∈ Reserved.protectedNames) : Scoped id := by
  refine scoped_of_check ?_ mem locked
  unfold identity at found
  cases record : Reserved.familyRecord name with
  | some x =>
    obtain rfl : x = id := by simpa [record] using found
    unfold Reserved.familyRecord at record
    dsimp only at record
    split at record <;> try split at record <;> try split at record <;> try split at record <;>
      try split at record <;> try split at record
    all_goals first
      | (obtain rfl := Option.some.inj record.symm; subst_vars; decide)
      | contradiction
  | none =>
    obtain ⟨l, r, eq, _⟩ := List.lookup_eq_some_iff.mp (by simpa [record] using found)
    exact List.all_eq_true.mp generated _ (eq ▸ List.mem_append_right l (.head r))

private def recursorName : ConLeche.Name → Bool
  | .str _ s => s == "rec"
  | _ => false

theorem recursor_unprotected (n : ConLeche.Name) : n.str "rec" ∉ Reserved.protectedNames := by
  intro mem
  have none : Reserved.protectedNames.all (fun n => !recursorName n) = true := by decide
  have := List.all_eq_true.mp none _ mem
  simp [recursorName] at this

end VLean.K.History.Stage.Canonical
