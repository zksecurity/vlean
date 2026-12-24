import Proof.K.Nested.Typing.Scope
import Proof.Families.NestedCheckedInstall

/-! The environment in which the certificate reads its rule equations.

The `iota` clause looks up constructors in the source environment extended
with the constants of the block. This environment keeps every source entry,
stores the block, and every constructor in it has the formal universe
parameters and a type which only mentions them. -/

set_option autoImplicit false
namespace VLean.K.Nested.Iota
open Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open ConLeche (ConstantInfo)
open FamilySoundness.NestedCheckedInstall (Aligned stored_of_push keeps_pushDelta)

variable {before : Context} {groups : List SourceGroup}

/-- The environment of the certificate's `iota` clause. -/
def installed (src : Sources before groups) (p : PublicBlock) (s : ConLeche.Level)
    (tables : List ConLeche.ProjTable) : ConLeche.Env :=
  src.environment.pushDelta (ConLeche.blockConstants (shape p s)) tables

private theorem map_zipIdx {α β : Type} (f : α → β) (l : List α) : l.zipIdx.map (fun x => f x.1) = l.map f :=
  List.map_map.symm.trans (congrArg (List.map f) (List.zipIdx_map_fst 0 l))

theorem shape_aligned (p : PublicBlock) (s : ConLeche.Level) : Aligned p indexNames (shape p s) where
  nP := rfl
  names := by
    simp only [shape, ConLeche.BlockShape.memberNames, List.map_map]
    rfl
  members i m at_ := by
    refine ⟨_, by simp only [shape, List.getElem?_map, at_, Option.map_some]; rfl, rfl, rfl, rfl⟩
  recs := by
    simp only [shape, List.map_map]
    exact map_zipIdx (fun r : RecursorRecord =>
      (encodeConstant (recursorFormals p.original) r.constant, p.recPrefix + r.numIndices, p.recPrefix, false,
        r.rules.map fun row => (⟨indexNames.constant row.ctor, row.numFields, .plain,
          encode (recursorFormals p.original) row.rhs⟩ : ConLeche.RecRule))) _

private theorem recs_names (q : ConLeche.BlockShape) :
    ∀ L : List ConLeche.RecShape, (ConLeche.blockRecs q L).map (·.name) = L.map (·.cvR.name)
  | [] => rfl
  | _ :: rest => by
    simp only [ConLeche.blockRecs, List.map_cons, recs_names q rest]
    rfl

private theorem zipIdx_flatMap {α β : Type} (f : α → List β) (l : List α) :
    l.zipIdx.flatMap (fun x => f x.1) = l.flatMap f := by
  rw [List.flatMap_def, List.flatMap_def, map_zipIdx]

/-- The names of the installed constants, in the order of the block. -/
theorem blockConstants_names (p : PublicBlock) (s : ConLeche.Level) :
    (ConLeche.blockConstants (shape p s)).map (·.name) =
      (p.constants.map (·.index)).map indexNames.constant := by
  have formers : (ConLeche.blockFormers (shape p s) (ConLeche.blockIsRec (shape p s))).map (·.name) =
      p.original.members.map fun m => indexNames.constant m.former.index := by
    simp only [ConLeche.blockFormers, List.map_map]
    refine (map_zipIdx (fun cv : ConLeche.ConstantVal => cv.name) _).trans ?_
    simp only [shape, List.map_map]
    rfl
  have ctors : (ConLeche.blockCtors (shape p s)).map (·.name) =
      p.original.members.flatMap fun m => m.ctors.map fun x => indexNames.constant x.index := by
    simp only [ConLeche.blockCtors, ConLeche.BlockShape.ctorGroups, shape, List.map_flatMap, List.map_map,
      List.flatMap_map]
    exact congrArg (List.flatMap · _) (funext fun m => List.map_map)
  have recs : (ConLeche.blockRecs (shape p s) (shape p s).recs).map (·.name) =
      p.recursors.map fun r => indexNames.constant r.constant.index := by
    rw [recs_names]
    simp only [shape, List.map_map]
    exact map_zipIdx (fun r : RecursorRecord => indexNames.constant r.constant.index) _
  have formerEntries : p.original.formers.map (fun e => indexNames.constant e.constant.index) =
      p.original.members.map fun m => indexNames.constant m.former.index := by
    simp only [Block.formers, List.map_map]
    exact map_zipIdx (fun m : Core.Families.Member => indexNames.constant m.former.index) _
  have ctorEntries : p.original.constructors.map (fun e => indexNames.constant e.constant.index) =
      p.original.members.flatMap fun m => m.ctors.map fun x => indexNames.constant x.index := by
    simp only [Block.constructors, List.map_flatMap, List.map_map]
    refine Eq.trans ?_ (zipIdx_flatMap (fun m : Core.Families.Member =>
      m.ctors.map fun x => indexNames.constant x.index) _)
    exact congrArg (List.flatMap · _) (funext fun x =>
      map_zipIdx (fun x : Constructor => indexNames.constant x.index) x.1.ctors)
  have recEntries : p.original.recursors.map (fun e => indexNames.constant e.constant.index) =
      p.original.members.map fun m => indexNames.constant m.recursor.index := by
    simp only [Block.recursors, List.map_map]
    exact map_zipIdx (fun m : Core.Families.Member => indexNames.constant m.recursor.index) _
  simp only [ConLeche.blockConstants, List.map_append, formers, ctors, recs, PublicBlock.constants,
    PublicBlock.recursors, Block.entries, List.map_map, Function.comp_def, List.append_assoc]
  rw [← formerEntries, ← ctorEntries, ← recEntries]

variable {src : Sources before groups} {p : PublicBlock}

theorem installed_stores (scope : Typing.BlockScope before p) (s : ConLeche.Level)
    (tables : List ConLeche.ProjTable) :
    TermAdmission.StoredNested indexNames (installed src p s tables) p := by
  refine stored_of_push (shape_aligned p s) ?_ rfl
  rw [blockConstants_names]
  exact scope.distinct.map fun _ _ h => (ConLeche.Name.num.inj h).2

theorem installed_keeps (scope : Typing.BlockScope before p) (s : ConLeche.Level)
    (tables : List ConLeche.ProjTable) :
    TermAdmission.Keeps src.environment (installed src p s tables) := by
  refine keeps_pushDelta fun ci among => ?_
  have name : ci.name ∈ (p.constants.map (·.index)).map indexNames.constant :=
    blockConstants_names p s ▸ List.mem_map_of_mem among
  obtain ⟨i, listed, named⟩ := List.mem_map.mp name
  obtain ⟨x, new, rfl⟩ := List.mem_map.mp listed
  by_contra some_
  obtain ⟨found, hit⟩ := Option.ne_none_iff_exists'.mp some_
  obtain ⟨e, source, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hit)
  have same : e.record.name = ci.name := by simpa using List.find?_some hit
  have entry : e.record.name = indexNames.constant e.index := by cases e <;> rfl
  have index : e.index = x.index := (ConLeche.Name.num.inj (entry.symm.trans (same.trans named.symm))).2
  obtain ⟨q, typed⟩ := (src.valid e source).1
  exact scope.fresh x new _ _ _ (index ▸ typed)

private theorem not_ctor_of_recs (q : ConLeche.BlockShape) {ci : ConstantInfo} :
    ∀ {L : List ConLeche.RecShape}, ci ∈ ConLeche.blockRecs q L → ∀ cv np nf parent, ci ≠ .ctorInfo cv np nf parent
  | [], mem => absurd mem (by simp [ConLeche.blockRecs])
  | _ :: _, mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · intros
      simp
    · exact not_ctor_of_recs q mem

/-- Every constructor of the installed environment has formal universe
parameters, which cover its type. -/
theorem installed_ctor (scope : Typing.BlockScope before p) {s : ConLeche.Level}
    {tables : List ConLeche.ProjTable} {n : ConLeche.Name} {cv : ConLeche.ConstantVal} {np nf : Nat}
    {parent : ConLeche.Name}
    (found : (installed src p s tables).find? n = some (.ctorInfo cv np nf parent)) :
    cv.levelParams = formals cv.levelParams.length ∧
      cv.type.allLevelParamsDefined cv.levelParams = true := by
  have mem : ConstantInfo.ctorInfo cv np nf parent ∈
      (ConLeche.blockConstants (shape p s)).reverse ++ src.environment.consts :=
    List.mem_of_find?_eq_some found
  rcases List.mem_append.mp mem with mem | mem
  · have mem := List.mem_reverse.mp mem
    simp only [ConLeche.blockConstants, List.mem_append] at mem
    rcases mem with (mem | mem) | mem
    · obtain ⟨x, _, eq⟩ := List.mem_map.mp mem
      cases eq
    · simp only [ConLeche.blockCtors, ConLeche.BlockShape.ctorGroups, shape, List.map_map, List.mem_flatMap,
        List.mem_map, Function.comp_apply] at mem
      obtain ⟨_, ⟨m, member, rfl⟩, c, inner, eq⟩ := mem
      obtain ⟨x, ctor, rfl⟩ := List.mem_map.mp inner
      cases eq
      have listed : ∃ e ∈ p.original.constructors, e.constant = x.toConstant := by
        obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem member
        obtain ⟨j, inside', rfl⟩ := List.getElem_of_mem ctor
        exact ⟨_, FamilySoundness.NestedSourceEnv.ctor_constructors (List.getElem?_eq_getElem inside)
          (List.getElem?_eq_getElem inside'), rfl⟩
      obtain ⟨e, among, same⟩ := listed
      have bound := (scope.bounds e (List.mem_append_right _ among)).2.2
      rw [same] at bound
      exact ⟨by simp [encodeConstant, Typing.formals_length],
        encodeLevelsDefined _ _ (bound.trans_eq (Typing.formals_length _).symm)⟩
    · exact absurd rfl (not_ctor_of_recs _ mem cv np nf parent)
  · have declared := Typing.sourceEntry_declared mem
    obtain ⟨e, _, same⟩ := List.mem_map.mp mem
    have value : e.record.toConstantVal = e.value := by cases e <;> rfl
    rw [same] at value
    change cv = e.value at value
    refine ⟨?_, declared.covered⟩
    rw [value]
    simp [SourceEntry.value, Typing.formals_length]

end VLean.K.Nested.Iota
