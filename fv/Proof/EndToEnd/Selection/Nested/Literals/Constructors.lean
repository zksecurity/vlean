import Proof.EndToEnd.Selection.Literal.Names
import Proof.K.History.Projection

/-! The constructor pins of `Nat` in an admitted history. A typed slot with a
constructor pin has the name of that constructor. A history that declares
`Nat` declares both constructors, because the block matches the reserved
record of `Nat`. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested
open Core Core.Families Core.Admission TermAdmission
open Core.Families.Nested (PublicBlock)
open K.History.Projection (Owns own own_scoped placed nameRole nameRoles entryPosition
  entry_found entry_missing)
open FamilySoundness.NestedRelaxedRoleSlots (blockMatches_decode recNames_of_step)
open ConLeche (natName natZeroName natSuccName)

variable {ds : List Declaration} {Γ : Context} {i : Nat} {b : Bool}

def natCtorName (b : Bool) : ConLeche.Name := if b then natSuccName else natZeroName

private theorem role_name {n : ConLeche.Name} {r : ReservedRole} (hit : nameRole n = some r)
    (pin : r.natCtorAddress = some b) : n = natCtorName b := by
  unfold nameRole at hit
  split at hit
  · obtain rfl := Option.some.inj hit
    dsimp only at pin
    split at pin
    · cases pin; exact beq_iff_eq.mp ‹_›
    · split at pin
      · cases pin; exact beq_iff_eq.mp ‹_›
      · contradiction
  · contradiction

private theorem block_name {B : Families.Block}
    (pin : (published nameRoles Admission.empty B).1.natCtorAddress i = some b) :
    ∃ e ∈ B.entries, e.constant.index = i ∧ e.constant.name = natCtorName b := by
  by_cases inside : ∃ e ∈ B.entries, e.constant.index = i
  · obtain ⟨e, mem, found⟩ := entry_found inside
    have index : e.constant.index = i :=
      beq_iff_eq.mp (List.find?_some (p := fun c : Entry => c.constant.index == i) found)
    simp only [published, withTypes, found, Option.map_some, Option.getD_some, nameRoles,
      entryPosition mem, Option.bind_some] at pin
    cases role : nameRole e.constant.name with
    | none => simp [role] at pin
    | some r => exact ⟨e, mem, index, role_name role (by simpa [role] using pin)⟩
  · simp [published, withTypes, entry_missing inside, Admission.empty] at pin

private theorem own_name {d : Declaration} (pin : (own d).1.natCtorAddress i = some b) :
    (i, natCtorName b) ∈ d.constants := by
  cases d with
  | point d => simp [own, publishPoint, publish, Admission.empty] at pin
  | quotient d =>
    cases part : d.part <;> simp [own, publishQuotient, publish, Admission.empty, part] at pin
  | family B =>
    obtain ⟨e, mem, index, name⟩ := block_name pin
    exact List.mem_map.mpr ⟨e, mem, Prod.ext index name⟩
  | nested p =>
    cases aux : p.auxiliary.find? (fun r => r.constant.index == i) with
    | some r => simp [own, PublicBlock.published, PublicBlock.auxTypes, aux] at pin
    | none =>
      simp only [own, PublicBlock.published, PublicBlock.auxTypes, aux, Option.map_none,
        Option.getD_none] at pin
      obtain ⟨e, mem, index, name⟩ := block_name pin
      exact List.mem_map.mpr
        ⟨e.constant, List.mem_append_left _ (List.mem_map_of_mem mem), Prod.ext index name⟩

/-- A typed slot with a constructor pin of `Nat` has the name of the constructor. -/
theorem ctor_in_history (ok : Admits ds Γ) (pin : Γ.1.natCtorAddress i = some b)
    (typed : HasType Γ i) : (i, natCtorName b) ∈ historyEntries ds := by
  obtain ⟨n, t, q, read⟩ := typed
  obtain ⟨d, mem, here⟩ := ((placed ok).constType ..).mp read
  have same := (placed ok).total d mem i (((own_scoped d).typed i).mp ⟨n, t, q, here⟩)
  exact List.mem_flatMap.mpr
    ⟨d, mem, own_name ((congrArg (·.natCtorAddress) same).symm.trans pin)⟩

/-- A record contains `Nat` only as the former, and then has both constructors. -/
private def complete (id : Reserved.FamilyIdentity) : Bool :=
  !(id.constructors.map Prod.fst).contains natName &&
    (id.former.1 != natName ||
      (id.constructors.map Prod.fst).contains natZeroName &&
        (id.constructors.map Prod.fst).contains natSuccName)

private theorem record_complete {n : ConLeche.Name} {id : Reserved.FamilyIdentity}
    (found : Reserved.familyRecord n = some id ∨ Reserved.generatedFamilies.lookup n = some id) :
    complete id = true := by
  rcases found with found | found
  · unfold Reserved.familyRecord at found
    dsimp only at found
    repeat' first | split at found | contradiction
    all_goals obtain rfl := Option.some.inj found.symm; subst_vars; decide
  · have check : Reserved.generatedFamilies.all (fun r => complete r.2) = true := by decide
    obtain ⟨l, r, eq, _⟩ := List.lookup_eq_some_iff.mp found
    exact List.all_eq_true.mp check _ (eq ▸ List.mem_append_right l (.head r))

private theorem block_ctors {B : Families.Block} {roles : Roles} {ann : Nat → Option Nat}
    {before after : Context} {h : Reserved.History} (step : FamilyStep roles ann before B after)
    (matched : Reserved.blockMatches h B = true) {e : Entry} (member : e ∈ B.entries)
    (nat : e.constant.name = natName) (b : Bool) :
    ∃ f ∈ B.entries, f.constant.name = natCtorName b := by
  obtain ⟨m, id, only, found, former, size, ctor⟩ := blockMatches_decode matched
  have all := record_complete found
  simp only [complete, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not, decide_eq_true_eq] at all
  obtain ⟨m', mem, entry⟩ := K.History.Closure.entryMember member
  obtain rfl : m' = m := by simpa [only] using mem
  rcases entry with same | recursor | ⟨c, hc, eq⟩
  · have named : id.former.1 = natName :=
      former.symm.trans ((congrArg Constant.name same).symm.trans nat)
    have both := all.2.resolve_left (not_not.mpr named)
    have present : natCtorName b ∈ id.constructors.map Prod.fst := by
      cases b
      · exact both.1
      · exact both.2
    obtain ⟨ct, hct, eq⟩ := List.mem_map.mp present
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hct
    have bound : j < m'.ctors.length := by rw [← size]; exact (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨f, hf, feq⟩ := K.History.Closure.ctorEntry mem (List.getElem_mem bound)
    exact ⟨f, hf, (congrArg Constant.name feq).trans
      ((ctor _ _ _ (List.getElem?_eq_getElem bound) hj).trans eq)⟩
  · rw [recursor, recNames_of_step step m' mem] at nat
    simp [ConLeche.natName] at nat
  · obtain ⟨k, get⟩ := List.mem_iff_getElem?.mp hc
    have lt : k < id.constructors.length := by rw [size]; exact (List.getElem?_eq_some_iff.mp get).1
    have name := ctor k c _ get (List.getElem?_eq_getElem lt)
    exact (all.1 (List.mem_map.mpr
      ⟨_, List.getElem_mem lt, name.symm.trans ((congrArg Constant.name eq).symm.trans nat)⟩)).elim

/-- A history that declares `Nat` declares its two constructors. -/
theorem ctors_of_nat (ok : Admits ds Γ) (nat : (i, natName) ∈ historyEntries ds) (b : Bool) :
    ∃ j, (j, natCtorName b) ∈ historyEntries ds := by
  have prot : natName ∈ Reserved.protectedNames := by decide
  induction ok with
  | empty => contradiction
  | @point prior before after d prev _ step ih =>
    rcases List.mem_append.mp nat with now | old
    · cases step with
      | admit _ auth =>
        have name : d.name = natName := (congrArg Prod.snd (List.mem_singleton.mp now)).symm
        exact (K.History.PublishedPins.point_name_exclusion auth (name ▸ (by decide :
          natName ∈ K.History.PublishedPins.familyNames ++
            K.History.PublishedPins.quotientNames))).elim
    · exact (ih old).imp fun _ => List.mem_append_right _
  | @quotient prior before after d prev _ step ih =>
    rcases List.mem_append.mp nat with now | old
    · have ne (p : QuotientPackage.Part) : natName ≠ QuotientPackage.memberName p := by
        cases p <;> decide
      exact (ne d.part (congrArg Prod.snd (List.mem_singleton.mp now))).elim
    · exact (ih old).imp fun _ => List.mem_append_right _
  | @family prior before after B prev _ _ auth step ih =>
    rcases List.mem_append.mp nat with now | old
    · obtain ⟨e, mem, eq⟩ := List.mem_map.mp now
      have name : e.constant.name = natName := congrArg Prod.snd eq
      obtain ⟨f, hf, named⟩ := block_ctors step (auth e mem (name ▸ prot)) mem name b
      exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨f, hf, Prod.ext rfl named⟩)⟩
    · exact (ih old).imp fun _ => List.mem_append_right _
  | @nested prior before after p src w prev _ unprotected step ih =>
    rcases List.mem_append.mp nat with now | old
    · obtain ⟨c, mem, eq⟩ := List.mem_map.mp now
      have name : c.name = natName := congrArg Prod.snd eq
      exact (unprotected c mem (name ▸ prot)).elim
    · exact (ih old).imp fun _ => List.mem_append_right _

end VLean.EndToEnd.Selection.Nested

#print axioms VLean.EndToEnd.Selection.Nested.ctor_in_history
#print axioms VLean.EndToEnd.Selection.Nested.ctors_of_nat
