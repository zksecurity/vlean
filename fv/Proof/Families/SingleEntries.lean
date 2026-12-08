import Proof.Families.StoredMembers
import Proof.Families.HistoryLookups

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model

def memberEntries (b : Block) (m : Member) : List Entry :=
  [⟨m.former,.former 0,b.numUniverses⟩] ++
    m.ctors.zipIdx.map (fun (c,i) => ⟨c.toConstant,.ctor 0 i,b.numUniverses⟩) ++
    [⟨m.recursor,.recursor 0,b.numUniverses+b.large.toNat⟩]

theorem entriesSingle {b : Block} {m : Member} (one : b.members = [m]) :
    b.entries = memberEntries b m := by
  simp [Block.entries,Block.formers,Block.constructors,Block.recursors,memberEntries,one,List.zipIdx]

theorem entriesIndices {b : Block} {m : Member} (one : b.members = [m]) :
    b.entries.map (·.constant.index) = m.former.index :: m.ctors.map (·.index) ++ [m.recursor.index] := by
  rw [entriesSingle one]
  simp [memberEntries,List.map_append,List.map_map,Function.comp_def]

  apply List.ext_getElem <;> simp

structure SingleIndices (m : Member) : Prop where
  distinct : (m.ctors.map (·.index)).Nodup
  apart : ∀ c ∈ m.ctors, c.index ≠ m.former.index
  recFormer : m.recursor.index ≠ m.former.index
  recCtor : ∀ c ∈ m.ctors, m.recursor.index ≠ c.index

theorem singleIndices {b : Block} {m : Member} (one : b.members = [m])
    (all : (b.entries.map (·.constant.index)).Nodup) : SingleIndices m := by
  rw [entriesIndices one] at all
  have rest := List.nodup_cons.mp all
  obtain ⟨nd,_,apart⟩ := List.pairwise_append.mp rest.2
  refine ⟨nd,?_,?_,?_⟩
  · intro c mem same
    exact rest.1 (List.mem_append_left _ (same ▸ List.mem_map_of_mem (f := fun c : Constructor => c.index) mem))
  · intro same
    exact rest.1 (List.mem_append_right _ (List.mem_singleton.mpr same.symm))
  · intro c mem clash
    exact apart _ (List.mem_map_of_mem (f := fun c : Constructor => c.index) mem) _ List.mem_cons_self clash.symm

theorem formerEntry {b : Block} {m : Member} (one : b.members = [m]) :
    (⟨m.former,.former 0,b.numUniverses⟩ : Entry) ∈ b.entries := by
  rw [entriesSingle one]; simp [memberEntries]

theorem ctorEntryAt {b : Block} {m : Member} (one : b.members = [m]) {j : Nat} {c : Constructor}
    (atC : m.ctors[j]? = some c) : (⟨c.toConstant,.ctor 0 j,b.numUniverses⟩ : Entry) ∈ b.constructors := by
  have mem := List.mk_mem_zipIdx_iff_getElem?.mpr atC
  apply List.mem_flatMap.mpr
  exact ⟨(m,0),List.mk_mem_zipIdx_iff_getElem?.mpr (by simp [one]),
    List.mem_map.mpr ⟨(c,j),mem,rfl⟩⟩

theorem recEntry {b : Block} {m : Member} (one : b.members = [m]) :
    (⟨m.recursor,.recursor 0,b.numUniverses+b.large.toNat⟩ : Entry) ∈ b.entries := by
  rw [entriesSingle one]; simp [memberEntries]

theorem FormerOpening.carrierLookups {ann Γ b member} (o : FormerOpening ann Γ b member)
    (n : Names) (inj : Function.Injective n.constant) (idx : SingleIndices member) (E : ConLeche.Env) :
    let EC := carrierEnv o n E
    (EC.find? (n.constant member.former.index) = some (formerInfo o n)) ∧
    (∀ j : Fin member.ctors.length, EC.find? (n.constant member.ctors[j].index) = some (.ctorInfo
      (member.ctors[j].translate n (familyFormals b.numUniverses)) b.numParams member.ctors[j].numFields
      (n.constant member.former.index))) ∧
    EC.find? (n.constant member.recursor.index) = E.find? (n.constant member.recursor.index) := by
  intro EC
  let EF := E.consC (formerInfo o n)
  have miss (i) (apart : ∀ c ∈ member.ctors, c.index ≠ i) :
      EC.find? (n.constant i) = EF.find? (n.constant i) := by
    have ne (ci) (hc : ci ∈ (ctorRecords o n).reverse) : ci.name ≠ n.constant i := by
      have names := List.mem_map_of_mem (f := ConLeche.ConstantInfo.name) (List.mem_reverse.mp hc)
      rw [ctorRecordNames] at names
      obtain ⟨c,hc,eq⟩ := List.mem_map.mp names
      exact fun he => apart c hc (inj (eq.trans he))
    exact (List.find?_append ..).trans (by rw [List.find?_eq_none.mpr (fun x hx eq => ne x hx (beq_iff_eq.mp eq))]; rfl)
  refine ⟨(miss _ idx.apart).trans (ConLeche.Env.find?_cons_self ..),?_,
    (miss _ (fun c hc => (idx.recCtor c hc).symm)).trans (find?_consC_ne (fun eq => idx.recFormer (inj eq.symm)))⟩
  intro j
  have nd : ((ctorRecords o n).reverse.map (·.name)).Nodup := by
    rw [List.map_reverse,ctorRecordNames]
    apply (List.reverse_perm _).symm.nodup
    have nd : ((member.ctors.map (·.index)).map n.constant).Nodup :=
      List.Pairwise.map n.constant (fun _ _ ne eq => ne (inj eq)) idx.distinct
    rw [List.map_map] at nd; exact nd
  have mem : singleCtor (o.blockShape n) j ∈ (ctorRecords o n).reverse :=
    List.mem_reverse.mpr (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩)
  have hit := find?_append_nodup nd mem EF
  unfold singleCtor at hit
  rw [o.ctorAt n j j.isLt] at hit
  exact hit

end VLean.Core.Families
