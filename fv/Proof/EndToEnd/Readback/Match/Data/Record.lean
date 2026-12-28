import Proof.EndToEnd.PointHistory
import Proof.EndToEnd.BlockMembers.Fields

/-! The public record of a block member against the record of the consumer.

`Signature` is the agreement of the name, the universe arity and the type. A
former needs nothing else, because `ConstantMatch` erases its capabilities. A
constructor also needs its two counts and the name of its parent. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Match
open Core.Admission TermAdmission TermAdmission.PublicRename CoreSoundness
open Core.Families (Constant)
open ConLeche (Name ConstantVal ConstantInfo)
open Encoder (inspectBlock BlockShape)

/-- A constant of the history with `universes` parameters and the header of a
consumer constant agree. The type is read with the names of the consumer. -/
structure Signature (history : List Declaration) (names : Name → Name) (x : Constant)
    (universes : Nat) (cv : ConstantVal) : Prop where
  label : names x.name = cv.name
  distinct : cv.levelParams.Nodup
  count : universes = cv.levelParams.length
  bound : Core.exprLpb x.type ≤ universes
  type : term (declarationNames (consumerNames history names) cv.levelParams) id x.type = cv.type

variable {history : List Declaration} {names : Name → Name} {x : Constant} {universes : Nat}
  {cv : ConstantVal}

/-- The renaming maps the header in the translated history to the header of the
consumer. -/
theorem Signature.header (h : Signature history names x universes cv) :
    let source := inputValue (inputNames history) x.name universes x.type
    renameConstantVal names (renameParams source.levelParams cv.levelParams) source = cv := by
  have references : References (fun _ => True) x.type := by
    generalize x.type = e
    induction e <;> simp_all only [References, and_true]
  have renamed := renameTranslatedTerm (f := names) (fun _ _ => rfl)
    (renameLevelParamAt (inputNames history) (consumerNames history names) universes _ h.count.symm)
    id references
  change (⟨names x.name, (universeNames universes).map (renameParams (universeNames universes)
    cv.levelParams), renameExpr names (renameParams (universeNames universes) cv.levelParams)
      (term (declarationNames (inputNames history) (universeNames universes)) id x.type)⟩ :
      ConstantVal) = cv
  rw [h.label, renameParams_map (universeNames_nodup _) ((universeNames_length _).trans h.count),
    renamed, h.type]

private theorem Signature.levels (h : Signature history names x universes cv) :
    (inputValue (inputNames history) x.name universes x.type).type.allLevelParamsDefined
      (universeNames universes) = true :=
  termLevelsDefined _ _ _ (h.bound.trans_eq (universeNames_length _).symm)

/-- The capabilities can differ. -/
theorem Signature.former (h : Signature history names x universes cv)
    (caps caps' : ConLeche.IndCaps) :
    ConstantMatch names (.indInfo (inputValue (inputNames history) x.name universes x.type) caps)
      (.indInfo cv caps') :=
  ⟨h.levels, universeNames_nodup _, h.distinct, (universeNames_length _).trans h.count,
    congrArg (fun v => ConstantInfo.indInfo v {}) h.header⟩

theorem Signature.constructor (h : Signature history names x universes cv) {params fields : Nat}
    {owner parent : Name} (same : names owner = parent) :
    ConstantMatch names
      (.ctorInfo (inputValue (inputNames history) x.name universes x.type) params fields owner)
      (.ctorInfo cv params fields parent) :=
  ⟨h.levels, universeNames_nodup _, h.distinct, (universeNames_length _).trans h.count,
    congrArg₂ (fun v n => ConstantInfo.ctorInfo v params fields n) h.header same⟩

/-- The parser puts a constructor in the group of the former that its record
names as the parent. -/
theorem inspected_parent {records : List ConstantInfo} {n i j : Nat} {b : BlockShape}
    {former m : Encoder.Member} {cs : List Encoder.Member} {params fields : Nat} {parent : Name}
    (inspected : inspectBlock records n = some b) (at_ : b.formers[i]? = some former)
    (group : b.constructors[i]? = some cs) (listed : cs[j]? = some m)
    (kind : m.record = .ctorInfo cv params fields parent) : parent = former.cv.name := by
  obtain ⟨_, _, _, formers, constructors, _⟩ := Encoder.BlockMembers.inspect_eq inspected
  rw [constructors, ← formers, List.getElem?_map, at_] at group
  obtain rfl := Option.some.inj group
  have record := List.mem_map_of_mem (f := Encoder.Member.record) (List.mem_of_getElem? listed)
  rw [Encoder.BlockMembers.map_ctor_record, kind] at record
  exact beq_iff_eq.mp (List.mem_filter.mp record).2

end VLean.EndToEnd.Match

#print axioms VLean.EndToEnd.Match.Signature.header
#print axioms VLean.EndToEnd.Match.Signature.former
#print axioms VLean.EndToEnd.Match.Signature.constructor
#print axioms VLean.EndToEnd.Match.inspected_parent
