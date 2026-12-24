import Proof.Families.NestedRelaxedRoleSlots
import Proof.TermAdmission.NestedHistoryInstall

/-! The declaration kinds that can publish the names read by the literal
and quotient rules. The exclusions inspect the existing reserved records. -/

set_option autoImplicit false
namespace VLean.K.History.PublishedPins
open Core Core.Admission Core.Families TermAdmission
open FamilySoundness.NestedRelaxedRoleSlots (blockMatches_decode recNames_of_step)

def familyNames : List ConLeche.Name :=
  [ConLeche.natName, ConLeche.natZeroName, ConLeche.natSuccName, ConLeche.stringName, ConLeche.charName,
   ConLeche.listNilName, ConLeche.listConsName, ConLeche.boolTrueName, ConLeche.boolFalseName]

def pointNames : List ConLeche.Name := [ConLeche.stringOfListName, ConLeche.charOfNatName]

def quotientNames : List ConLeche.Name :=
  [ConLeche.quotMkName, ConLeche.quotLiftName, ConLeche.quotIndName]

theorem protectedName {name : ConLeche.Name}
    (mem : name ∈ familyNames ++ pointNames ++ quotientNames) :
    name ∈ Reserved.protectedNames := by
  have check : (familyNames ++ pointNames ++ quotientNames).all
      (fun n => Reserved.protectedNames.contains n) = true := by decide
  exact List.contains_iff_mem.mp (List.all_eq_true.mp check _ mem)

theorem point_name_exclusion {prior : List Declaration} {d : Point}
    (auth : d.name ∈ Reserved.protectedNames →
      Reserved.pointMatchesWithAutoParam (nestedBlocks prior) (canonical prior) d = true) :
    d.name ∉ familyNames ++ quotientNames := by
  intro mem
  have absent (name : ConLeche.Name) (listed : name ∈ familyNames ++ quotientNames) :
      name ≠ Reserved.autoParamName ∧ Reserved.record name = none ∧
        Reserved.generatedPoints.lookup name = none := by
    simp only [familyNames, quotientNames, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨notAuto, record, generated⟩ := absent _ mem
  have matched := auth (protectedName (by
    simp only [List.mem_append] at mem ⊢
    exact mem.imp Or.inl id))
  have plain := ReservedPointMatches.old_of_non_auto notAuto matched
  simp [Reserved.pointMatches, Reserved.generatedPointMatches, record, generated] at plain

private def outsideFamily (name : ConLeche.Name) : Bool :=
  !(pointNames ++ quotientNames).contains name

private def allowedIdentity (id : Reserved.FamilyIdentity) : Bool :=
  outsideFamily id.former.1 && id.constructors.all (fun c => outsideFamily c.1)

private theorem familyRecord_allowed {name : ConLeche.Name} {id : Reserved.FamilyIdentity}
    (found : Reserved.familyRecord name = some id) : allowedIdentity id = true := by
  unfold Reserved.familyRecord at found
  dsimp only at found
  split at found <;> try split at found <;> try split at found <;> try split at found <;>
    try split at found <;> try split at found
  all_goals first
    | (obtain rfl := Option.some.inj found.symm; subst_vars; decide)
    | contradiction

private theorem generatedFamily_allowed {name : ConLeche.Name} {id : Reserved.FamilyIdentity}
    (found : Reserved.generatedFamilies.lookup name = some id) : allowedIdentity id = true := by
  have check : Reserved.generatedFamilies.all (fun record => allowedIdentity record.2) = true := by
    decide
  obtain ⟨l, r, eq, _⟩ := List.lookup_eq_some_iff.mp found
  exact List.all_eq_true.mp check _ (eq ▸ List.mem_append_right l (.head r))

theorem family_name_exclusion {h : Reserved.History} {b : Block} {roles : Roles}
    {ann : Nat → Option Nat} {before after : Context} (step : FamilyStep roles ann before b after)
    (matched : Reserved.blockMatches h b = true) {e : Entry} (member : e ∈ b.entries) :
    e.constant.name ∉ pointNames ++ quotientNames := by
  obtain ⟨m, id, only, identity, former, size, ctor⟩ := blockMatches_decode matched
  have allowed := identity.elim familyRecord_allowed generatedFamily_allowed
  simp only [allowedIdentity, outsideFamily, Bool.and_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not, List.all_eq_true] at allowed
  simp only [Block.entries, Block.formers, Block.constructors, Block.recursors, List.mem_append,
    List.mem_map, List.mem_flatMap] at member
  rcases member with
    (⟨⟨m', j⟩, hm, rfl⟩ | ⟨⟨m', j⟩, hm, ⟨⟨c, k⟩, hc, rfl⟩⟩) | ⟨⟨m', j⟩, hm, rfl⟩
  · have same : m' = m := by
      simpa [only] using List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hm)
    subst m'
    simpa only [former] using allowed.1
  · have same : m' = m := by
      simpa [only] using List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hm)
    subst m'
    have get := List.mk_mem_zipIdx_iff_getElem?.mp hc
    have bound : k < id.constructors.length := size.symm ▸ (List.getElem?_eq_some_iff.mp get).1
    have named := ctor k c _ get (List.getElem?_eq_getElem bound)
    exact named ▸ allowed.2 _ (List.getElem_mem bound)
  · change m'.recursor.name ∉ pointNames ++ quotientNames
    rw [recNames_of_step step m' (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hm))]
    simp [pointNames, quotientNames, ConLeche.stringOfListName, ConLeche.charOfNatName,
      ConLeche.quotMkName, ConLeche.quotLiftName, ConLeche.quotIndName]

end VLean.K.History.PublishedPins
