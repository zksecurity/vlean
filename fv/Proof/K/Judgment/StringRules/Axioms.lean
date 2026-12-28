import Proof.K.Judgment.StringRules.List
import Proof.K.Judgment.Eligible
import Proof.K.Judgment.Projection.Stores
import Proof.K.Slot.Type

/-! The pins of AIR 233 in an environment that hides the address of a
constant until its axiom set is known to be empty.

`Constant.enabled` derives the availability of an implicit constant from the
AIR 233 row that introduces it. The row reads the slot record, the address,
the ConstType premise at a rank strictly below its own and the axiom set of
the slot, whose digest it compares with the empty set. The premise carries
the fixed arity of the constant and not the universe count of the slot
record. The ConstType provider reads the slot record at the arity of its
message, so the two are equal. -/

set_option autoImplicit false
namespace VLean.K.Judgment.StringRules
open Swirl Core Expressions JudgmentRouting
open Core.Families (Context)
open LevelNorm (Member Split on eq need natural)
open Normal (Active)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {m : Member} {r : Frame} {q : Constant} {parent limit : Nat}
  {allow : Nat → Bool}

/-- A row with the axiom set reads is a row of the member itself. -/
theorem active_of_axioms (h : Active params events (withAxioms m) r) : Active params events m r :=
  ⟨h.live, fun mem => h.zero (List.mem_append_left _ mem),
    fun mem => h.send (List.mem_append_left _ mem), fun mem => h.bound mem⟩

namespace Constant

/-- The block of an implicit constant reads the empty axiom set at the axiom
set identifier of its slot record. -/
theorem empty_axioms (h : Active params events (withAxioms m) r) {name : StringPin}
    (mem : (q, name) ∈ implicit m.selector) :
    AxiomSets.Reads events (cell r.cur (q.stored + 5)) (cell r.cur (q.stored + 23))
      (cell r.cur (q.stored + 24)) (ExportCore.paramDigest params 352) := by
  have digest : L.cols r.cur q.digest 8 = ExportCore.paramDigest params 352 := by
    apply List.ext_getElem (by simp [L.cols, ExportCore.paramDigest])
    intro i hi _
    have small : i < 8 := by simpa [L.cols] using hi
    have same : cell r.cur (q.digest + i) = total params r (.param (352 + 2 * i)) :=
      h.column (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨_, mem, List.mem_map.mpr ⟨i, List.mem_range.mpr small, rfl⟩⟩))
    simpa [L.cols, ExportCore.paramDigest, total] using same
  have sent := h.request (List.mem_append_right _ (List.mem_map.mpr ⟨_, mem, rfl⟩))
  rw [← digest]
  simpa only [AxiomSets.Reads, List.map_cons, L.cols, List.map_map, Function.comp_def, total,
    Constant.ax] using sent

/-- An implicit constant of a row within the limit enables its address. -/
theorem enabled (h : Active params events (withAxioms m) r) (listed : q.within m parent = true)
    {name : StringPin} (mem : (q, name) ∈ implicit m.selector)
    (batch : Batch key params pvs heights traces events)
    (ranks : Constants.checkDeclarationRanks key = true) (types : Slot.checkTypes key = true)
    (eligible : Eligible params events d allow limit) (le : (cell r.cur parent).val ≤ limit) :
    Enabled params events d allow q.pin := by
  have row := active_of_axioms h
  have sent : ((24, [cell r.cur q.slot, q.arity, cell r.cur q.ty, cell r.cur q.rank]),
      (1 : F)) ∈ events := by
    simpa only [List.map_cons, List.map_nil, total] using
      row.request (q.read_mem listed (it := q.premise m.selector) (by simp [reads]))
  have slot : ((7, cell r.cur q.slot :: cell r.cur q.stored :: cell r.cur (q.stored + 1) ::
      cell r.cur (q.stored + 2) :: cell r.cur (q.stored + 3) :: cell r.cur (q.stored + 4) ::
      cell r.cur (q.stored + 5) :: cell r.cur (q.stored + 6) :: L.cols r.cur (q.stored + 7) 16),
      (1 : F)) ∈ events :=
    fields row (q.read_mem listed (it := q.slotRecord m.selector) (by simp [reads]))
  have address : ((28, cell r.cur q.slot :: ExportCore.paramDigest params q.pin),
      (1 : F)) ∈ events := by
    simpa only [List.map_cons, LiteralTyping.pinned, List.map_map, Function.comp_def, total,
      ExportCore.paramDigest] using
      row.request (q.read_mem listed (it := q.address m.selector) (by simp [reads]))
  obtain ⟨bound, provider⟩ := Constants.declaration_rank batch ranks sent
  have lt : (cell r.cur q.rank).val < (cell r.cur parent).val :=
    Stuck.smaller row (q.own listed) (q.split_mem listed) row.live bound
  obtain ⟨_, _, _, _, _, _, supplied, _⟩ := Slot.type_of_provider batch types provider
  have record := Projection.slot_unique batch supplied slot
  simp only [List.cons.injEq] at record
  rw [record.2.1] at sent
  intro _
  exact eligible.paid slot address sent (lt.trans_le le) (empty_axioms h mem)

end Constant

/-- A pin of the whole environment holds in the masked one once its address
is enabled. -/
theorem masked_pin {start : Nat} {name : StringPin}
    (pin : LiteralTyping.ReadsPin params d events Γ.1 start fun slot =>
      Γ.1.stringAddress slot = some name)
    (enabled : Enabled params events d allow start) :
    LiteralTyping.ReadsPin params d events (masked Γ allow).1 start fun slot =>
      (masked Γ allow).1.stringAddress slot = some name :=
  pin.masked enabled fun _ on known => (ite_eq_left on).trans known

/-- A provider with the axiom set reads supplies the masked pins of its
member, when its rank is within the limit. -/
private theorem masked_provider {bus : Nat} {rules : List Member}
    (batch : Batch key params pvs heights traces events)
    (checked : Normal.checkBus key bus (rules.map withAxioms) = true) (internal : bus ≠ 2)
    (strings : ReadsStrings params d Γ.1 traces events)
    (enabled : ∀ m ∈ rules, ∀ {r : Frame} {prior : List F} {rank : F},
      Active params events (withAxioms m) r →
      m.message.map (total params r) = prior ++ [rank] → rank.val ≤ limit →
      ∀ p ∈ implicit m.selector, Enabled params events d allow p.1.pin) :
    ReadsProvider params d (masked Γ allow).1 events bus rules limit := by
  intro prior rank sent le
  obtain ⟨_, listed, r, h, payload⟩ := Normal.provider_of_request batch checked internal sent
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp listed
  exact ⟨m, hm, r, active_of_axioms h, payload, fun p mem =>
    masked_pin (strings.row m p mem) (enabled m hm h payload le p mem)⟩

private theorem last_eq {start prior : List F} {x rank : F}
    (same : start ++ [x] = prior ++ [rank]) : x = rank :=
  (List.cons.inj (List.append_inj' same rfl).2).1

/-- The reads of the group in the masked environment. The pins hold in the
whole environment, and each row pays for the implicit pins that it uses. -/
theorem Reads.masked (reads : Reads key params pvs heights traces events d Γ)
    (axioms : checkAxioms key = true) (types : Slot.checkTypes key = true)
    (eligible : Eligible params events d allow limit) :
    RankedReads key params pvs heights traces events d (masked Γ allow) limit := by
  obtain ⟨store, levels, reader, arrays, ranks, literals, strings⟩ := reads
  obtain ⟨lists, expansions⟩ := Bool.and_eq_true_iff.mp axioms
  refine ⟨store, levels, reader, arrays, ranks, literals, strings.types,
    masked_provider store.batch lists (by decide) strings ?_,
    masked_provider store.batch expansions (by decide) strings ?_⟩
  · intro m hm r prior rank h payload le p mem _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have same : cell r.cur 27 = rank :=
        last_eq (start := [cell r.cur 9, cell r.cur 6, cell r.cur 18]) payload
      exact Constant.enabled h (parent := 27) ((by decide : ∀ p ∈ implicit 0,
        p.1.within listNil 27 = true) p mem) mem store.batch ranks types eligible (same ▸ le)
    · have same : cell r.cur 39 = rank :=
        last_eq (start := [cell r.cur 9, cell r.cur 6, cell r.cur 30]) payload
      exact Constant.enabled h (parent := 39) ((by decide : ∀ p ∈ implicit 1,
        p.1.within listCons 39 = true) p mem) mem store.batch ranks types eligible (same ▸ le)
  · intro m hm r prior rank h payload le p mem _
    obtain rfl := List.mem_singleton.mp hm
    have same : cell r.cur 42 = rank :=
      last_eq (start := [cell r.cur 33, cell r.cur 15]) payload
    exact Constant.enabled h (parent := 42) ((by decide : ∀ p ∈ implicit 2,
      p.1.within expand 42 = true) p mem) mem store.batch ranks types eligible (same ▸ le)

end VLean.K.Judgment.StringRules
