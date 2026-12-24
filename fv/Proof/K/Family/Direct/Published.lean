import Proof.K.Family.Direct

/-! What the admitted block says about the records that the row provides.
The published context has the facts of buses 24, 84, 81 and 83, and each
entry has an address of its role, as the admission history asks. -/

set_option autoImplicit false
namespace VLean.K.Family.Direct
open Swirl J0 Core Core.Families
open Expressions hiding childDifference
open Judgment.Normal (Active)
open Judgment.Application (Store)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {t : Kind} {r : Frame} {d : Decoders} {name : Digest → ConLeche.Name} {log : Log}
  {annotations : Nat → Option Nat} {roles : Roles} {Γ Δ : Context} {slot : Digest → Nat}
  {cs : List Record} {minors : List VLean.Expr}

/-- The facts in the records that the row provides on buses 24, 84, 81 and
83. The last one is provided only at a nonzero multiplicity. -/
structure Publications (Δ : Context) (d : Decoders) (traces : List (Option Trace)) (t : Kind)
    (r : Frame) : Prop where
  formerType : Δ.1.constType (d.slot (cell r.cur 8)) (cell r.cur 10).val
    (readExpr d traces (cell r.cur 11)) (cell r.cur 97).val
  recursorType : Δ.1.constType (d.slot (cell r.cur 48)) (cell r.cur 50).val
    (readExpr d traces (cell r.cur 51)) (cell r.cur 97).val
  indData : Δ.2.indData (d.slot (cell r.cur 8)) 0 0 (cell r.cur 36).val
    (cell r.cur (204 + t.early)).val
  recData : Δ.1.recData (d.slot (cell r.cur 48)) (1 + cell r.cur 36).val 0 (cell r.cur 97).val
  recK : cell r.cur (t.firstMult + 4) ≠ 0 →
    Δ.2.recK (d.slot (cell r.cur 48)) 0 (cell r.cur 97).val

/-- The published context has all of them. -/
theorem published_records (store : Store key params pvs heights traces events d)
    (h : Active params events (rule t) r) (bound : (cell r.cur 10).val < 2 ^ 28)
    (loop : Loop annotations Δ d traces events log (site t r) cs minors) :
    Publications (published roles Γ (block d traces name t r cs)) d traces t r := by
  obtain ⟨count, small⟩ := count_eq store h loop
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact .inr ⟨_, by rw [entries_eq]; exact List.mem_cons_self .., rfl, rfl, rfl⟩
  · refine .inr ⟨⟨(member d traces name t r cs).recursor, .recursor 0,
      (cell r.cur 10).val + (isLarge t r).toNat⟩, by rw [entries_eq]; simp, rfl, ?_, rfl⟩
    exact (recursor_arity h bound).symm
  · refine .inr ⟨_, List.mem_cons_self .., rfl, rfl, rfl, ?_, ?_⟩
    · simp [member, count]
    · have flag := loop.recursive
      change cell r.cur (204 + t.early) = _ at flag
      rw [recursive_eq loop, flag]
      cases cs.any (·.form.isRecursive) <;> rfl
  · refine .inr ⟨_, List.mem_cons_self .., rfl, ?_, rfl⟩
    rw [valAddOne (count ▸ small), count]
    simp [Block.recPrefix, Block.constructors, block, member, Nat.add_comm]
  · intro live
    refine .inr ⟨_, List.mem_cons_self .., rfl, ?_, rfl⟩
    by_contra off
    refine live (kMult_zero h ?_)
    rw [hashK_eq (name := name) h loop, Bool.eq_false_iff.mpr off]
    rfl

/-- Each entry of the block has an address of its role. -/
theorem bound_family (batch : Batch key params pvs heights traces events)
    (h : Active params events (rule t) r) (hashes : Commitment log r)
    (loop : Loop annotations Δ (Judgment.decoder key params events slot traces) traces events log
      (site t r) cs minors) :
    Point.BoundFamily log (Judgment.references log slot)
      (block (Judgment.decoder key params events slot traces) traces name t r cs) := by
  have read := items_read h hashes loop
  have address {x : Item} (hx : x ∈ items r cs) :
      ∃ payload, Absorb log zero [x.header, payload] (Address.read traces x.id) := by
    obtain ⟨fields, sent, _, eq⟩ := (read x hx).slot
    rw [Address.read_slot batch sent, eq]
    exact (read x hx).address
  intro e mem
  rw [entries_eq] at mem
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
    List.mem_map] at mem
  rcases mem with rfl | ⟨⟨ctor, j⟩, found, rfl⟩ | rfl
  · obtain ⟨payload, opened⟩ := address (List.mem_cons_self ..)
    exact ⟨_, rfl, _, _, opened⟩
  · obtain ⟨x, atRecord, rfl⟩ := record_at (t := t) (r := r)
      (List.mem_zipIdx_iff_getElem?.mp found)
    have mem : (⟨x.id, x.name, x.address, [54, 1, 0, Fin.ofNat _ j, 0, 0, 0, 0]⟩ : Item) ∈
        items r cs :=
      List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.mpr ⟨(x, j), List.mem_zipIdx_iff_getElem?.mpr atRecord, rfl⟩))
    obtain ⟨payload, opened⟩ := address mem
    exact ⟨_, rfl, _, _, opened⟩
  · obtain ⟨payload, opened⟩ := address (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_singleton.mpr rfl)))
    exact ⟨_, rfl, _, _, opened⟩

end VLean.K.Family.Direct

#print axioms VLean.K.Family.Direct.published_records
#print axioms VLean.K.Family.Direct.bound_family
