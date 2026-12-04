import Spec.BatchBoundary.PointBatch
import Proof.AdmissionSoundness.Reads
import Proof.BatchBoundary.PointHistory

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.AdmissionRules VLean.AdmissionRules.Boundary VLean.Core VLean.CoreSoundness

theorem batchReadsAt {s : Store} {j : Inputs s} {b : StoreBuses} {reserved locals before i prior}
    (valid : s.Valid j reserved b) (points : PointBatchRows s j locals) (bridge : BatchCoreMessages s j locals)
    (part : locals = before ++ i :: prior) :
    PointReadsAt s j i (publishPoints (importSource s j) s prior) RecursorRows.emptyDeclarations := by
  intro q hq
  have sublist : prior.Sublist locals := part ▸
    (List.Sublist.cons _ (.refl prior)).trans (List.sublist_append_right ..)
  have covers (ranged : Ranged q) : ∀ k ∈ locals, (s.slot k).rank.val < q.val → k ∈ prior := by
    have mem : i ∈ locals := by simp [part]
    have lt := earlierRank ranged (valid.slots i ((points.exactSlots i).mp mem).1).2.2.2.1 hq
    have order := part ▸ points.ranked
    intro k hk hkq
    rw [part] at hk
    rcases List.mem_append.mp hk with hb | ht
    · have le := (List.pairwise_append.mp order).2.2 _ hb i List.mem_cons_self
      omega
    · rcases List.mem_cons.mp ht with rfl | h
      · omega
      · exact h
  have global := bridge locals q (.refl _) (fun _ h _ => h)
  constructor
  · intro e t h
    exact ((bridge prior q sublist (covers (global.1 _ _ h).1)).1 e t h).2
  constructor
  · intro e t h
    exact ((bridge prior q sublist (covers (global.2.2.1 _ _ h).1)).2.2.1 e t h).2
  · intro e t h
    exact ((bridge prior q sublist (covers (global.2.2.2 _ _ _ h).1)).2.2.2 e t 0 h).2

theorem batchCoordinate {s : Store} {j : Inputs s} {locals before i prior}
    (points : PointBatchRows s j locals) (part : locals = before ++ i :: prior) :
    OrdinaryCoordinate (publishPoints (importSource s j) s prior) s i := by
  have hi : i ∈ locals := by simp [part]
  have rank := ((points.exactSlots i).mp hi).2
  have nodup : (i :: prior).Nodup := (part ▸ points.distinct).sublist (List.sublist_append_right ..)
  have different {k : Cell} (mem : k ∈ prior) (eq : k.val = i.val) : False :=
    (List.nodup_cons.mp nodup).1 (Fin.ext eq ▸ mem)
  refine ⟨?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rintro _ _ _ (⟨k,eq,h,_⟩ | ⟨k,mem,eq,_⟩)
    · exact rank (Fin.ext eq ▸ h)
    · exact different mem eq
  · rintro _ _ (⟨k,eq,h,_⟩ | ⟨k,mem,eq,_⟩)
    · exact rank (Fin.ext eq ▸ h)
    · exact different mem eq

theorem publishCons (src : Environment) (s : Store) (i : Cell) (prior : List Cell) :
    publishPoints (publishPoints src s prior) s [i] = publishPoints src s (i :: prior) := by
  simp [publishPoints,source,or_and_right,exists_or,or_assoc,or_left_comm,or_comm]

theorem publishNil (src : Environment) (s : Store) : publishPoints src s [] = src := by
  simp [publishPoints,source]

end VLean.AdmissionSoundness
