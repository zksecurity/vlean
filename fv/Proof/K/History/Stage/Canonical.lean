import Proof.K.History.Stage.Canonical.Identities
import Proof.K.History.Stage.Context
import Proof.K.History.Stage.Admissions

/-! A family whose names match a reserved identity also matches it over the
canonical names of the earlier history. The step types every constant that
the block mentions, so each one is the former itself or a published slot.
Char and String mention two earlier declarations with unprotected names. An
admitted history can contain other declarations under those names, so that
part of the history has to be authenticated separately. -/
set_option autoImplicit false
namespace VLean.K.History

open Core Core.Admission Core.Families CoreSoundness TermAdmission
open CoreSoundness.Locality (Kept)
open Stage.Canonical
open FamilySoundness.NestedRelaxedRoleSlots (recNames_of_step)

/-- The earlier declarations that a reserved family with the names of `B`
mentions are themselves authentic. This holds trivially for every family
except Char and String. -/
def ExternalsMatched (ds : List Declaration) (B : Core.Families.Block) : Prop :=
  ∀ m ∈ B.members, ∀ {i n}, (i, n) ∈ historyEntries ds → n ∈ externals m.former.name →
    canonical ds i = some n

theorem ExternalsMatched.of_closed {ds : List Declaration} {B : Core.Families.Block}
    (other : ∀ m ∈ B.members, m.former.name ≠ ConLeche.charName ∧ m.former.name ≠ ConLeche.stringName) :
    ExternalsMatched ds B := by
  intro m mem i n _ inside
  simp [externals, other m mem] at inside

namespace Stage.Canonical

private theorem level_congr {a b : Names} (params : a.levelParam = b.levelParam) (l : Level) :
    level a l = level b l := by
  induction l <;> simp_all [level]

/-- Replacing the names of constants does not change a term when the names
agree at the constants that it can mention. -/
theorem term_congr {K : Nat → Prop} {a b : Names} {scope : List ConLeche.Name}
    (agree : ∀ i, K i → a.constant i ∈ scope → a.constant i = b.constant i)
    (params : a.levelParam = b.levelParam) {e : Expr} (kept : Kept K e)
    (inside : within scope (term a id e) = true) : term a id e = term b id e := by
  have levels : level a = level b := funext (level_congr params)
  induction e with
  | const i us =>
    simp only [term, within, List.contains_iff_mem] at inside
    simp only [term, agree i kept inside, levels]
  | proj => simp [term, within] at inside
  | _ => simp_all [term, within, Kept]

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

private theorem type_congr {K : Nat → Prop} {h h' : Reserved.History} {scope : List ConLeche.Name}
    {d : Constant} {u : Nat} {cv : ConLeche.ConstantVal}
    (agree : ∀ i, K i → (h i).getD .anonymous ∈ scope → h i = h' i)
    (kept : Kept K d.type) (inside : within scope cv.type = true)
    (matched : Reserved.matchesType h d u cv = true) : Reserved.matchesType h' d u cv = true := by
  simp only [Reserved.matchesType, Bool.and_eq_true, beq_iff_eq] at matched ⊢
  refine ⟨matched.1, Eq.trans (Eq.symm ?_) matched.2⟩
  let read (g : Reserved.History) : Names :=
    ⟨fun i => (g i).getD .anonymous, fun i => cv.levelParams[i]?.getD .anonymous⟩
  refine term_congr (K := K) (a := read h) (b := read h') (scope := scope) ?_ rfl kept ?_
  · exact fun i k mem => congrArg (·.getD .anonymous) (agree i k mem)
  · exact (congrArg (within scope) matched.2).trans inside

end Stage.Canonical

variable {ids : Assignment} {log : J0.Log} {ds : List Declaration} {Γ after : Context}
  {B : Core.Families.Block} {roles : Roles} {ann : Nat → Option Nat}

/-- `labels` gives the block the names of its slots, and `external` covers
the two dependencies of Char and of String. The roles and annotations of the
step are arbitrary. -/
theorem Batch.authentic_of_step (ok : Admitted ids log ds Γ)
    (step : FamilyStep roles ann Γ B after)
    (labels : ∀ e ∈ B.entries, ids.name e.constant.index = e.constant.name)
    (external : ExternalsMatched ds B)
    (matched : ∀ e ∈ B.entries, e.constant.name ∈ Reserved.protectedNames →
      Reserved.blockMatches (fun i => some (ids.name i)) B = true) : Batch.Authentic ds B := by
  intro e he locked
  have named := matched e he locked
  obtain ⟨m, _, only, _⟩ := FamilySoundness.NestedRelaxedRoleSlots.blockMatches_decode named
  have single : m ∈ B.members := only ▸ List.mem_singleton_self m
  obtain ⟨id, found, size, former, len, ctors⟩ := (matches_iff only).mp named
  have formerName : m.former.name = id.former.1 := by
    simp only [Reserved.matchesType, Bool.and_eq_true, beq_iff_eq] at former
    exact former.1.1
  have paired : ∀ c ∈ m.ctors, ∃ ct ∈ id.constructors, (c, ct) ∈ m.ctors.zip id.constructors ∧
      c.name = ct.1 := by
    intro c hc
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hc
    have lt := (List.getElem?_eq_some_iff.mp hj).1
    have hit := List.getElem?_eq_getElem (l := id.constructors) (i := j) (by omega)
    have mem : (c, id.constructors[j]) ∈ m.ctors.zip id.constructors :=
      List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hj, hit⟩)
    have eq := ctors _ mem
    simp only [Reserved.matchesType, Bool.and_eq_true, beq_iff_eq] at eq
    exact ⟨_, List.mem_of_getElem? hit, mem, eq.1.1⟩
  have cases_entry : ∀ x ∈ B.entries, x.constant = m.former ∨ x.constant = m.recursor ∨
      ∃ c ∈ m.ctors, x.constant = c.toConstant := by
    intro x hx
    obtain ⟨m', hm, eq⟩ := Closure.entryMember hx
    obtain rfl : m' = m := by simpa [only] using hm
    exact eq
  have recursor := recNames_of_step step m single
  have ownNames : Scoped id := by
    rcases cases_entry e he with eq | eq | ⟨c, hc, eq⟩
    · exact identity_scoped found (.head _) (formerName ▸ eq ▸ locked)
    · rw [eq, recursor] at locked
      exact absurd locked (Stage.Canonical.recursor_unprotected _)
    · obtain ⟨ct, mem, _, name⟩ := paired c hc
      rw [eq] at locked
      exact identity_scoped found (.tail _ (List.mem_map_of_mem mem)) (name ▸ locked)
  have kept := Closure.familyKept (K := Stage.Scope Γ B) step
    ⟨fun _ h => .inl h, fun x hx => .inr ⟨x, hx, rfl⟩⟩ m single
  have agree : ∀ i, Stage.Scope Γ B i →
      (localNames (fun i => some (ids.name i)) m i).getD .anonymous ∈
        id.former.1 :: externals id.former.1 →
      localNames (fun i => some (ids.name i)) m i = localNames (canonical ds) m i := by
    intro i typed inside
    unfold localNames at inside ⊢
    split
    · rfl
    · rename_i other
      rw [ite_eq_right other] at inside
      change ids.name i ∈ _ at inside
      rcases List.mem_cons.mp inside with own | outside
      · obtain ⟨x, hx, eq⟩ := Closure.formerEntry single
        have label := labels x hx
        rw [eq, formerName, ← own] at label
        exact absurd (ids.labels label).symm other
      · rcases typed with old | ⟨x, hx, rfl⟩
        · obtain ⟨n, entry⟩ := (typeInHistory ok.reaches i).mp old
          cases ok.recorded.named entry
          exact (external m single entry (formerName ▸ outside)).symm
        · rw [labels x hx] at inside
          rcases cases_entry x hx with eq | eq | ⟨c, hc, eq⟩
          · exact absurd (congrArg Constant.index eq) other
          · rw [eq, recursor, formerName] at inside
            exact absurd inside ownNames.recursor
          · obtain ⟨ct, mem, _, name⟩ := paired c hc
            rw [eq] at inside
            exact absurd (name ▸ inside) (ownNames.own ct mem)
  refine (matches_iff only).mpr ⟨id, found, size, ?_, len, ?_⟩
  · exact type_congr agree kept.former ownNames.former former
  · intro p hp
    have parts := List.of_mem_zip hp
    exact type_congr agree (kept.ctors _ parts.1).1 (ownNames.ctors _ parts.2) (ctors p hp)

/-- No condition on the earlier declarations is needed for the other
reserved families, which mention only themselves. -/
theorem Batch.authentic_of_step_closed (ok : Admitted ids log ds Γ)
    (step : FamilyStep roles ann Γ B after)
    (labels : ∀ e ∈ B.entries, ids.name e.constant.index = e.constant.name)
    (other : ∀ m ∈ B.members, m.former.name ≠ ConLeche.charName ∧ m.former.name ≠ ConLeche.stringName)
    (matched : ∀ e ∈ B.entries, e.constant.name ∈ Reserved.protectedNames →
      Reserved.blockMatches (fun i => some (ids.name i)) B = true) : Batch.Authentic ds B :=
  authentic_of_step ok step labels (.of_closed other) matched

end VLean.K.History
