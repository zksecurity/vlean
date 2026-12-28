import Proof.K.Family.MemberType.Inventory
import Proof.K.Slot.FamilyIds.Members

/-! The interface of a member opens to a digest of its type.

An interface row absorbs its header, the name of its slot and the digest that it
requests on bus 136 for the type in the record of the slot. The rules of a recursor
follow, and the chain that carries them has the rank and the slot in its key. So
every interface of a slot has a requested digest of its type in the third place. -/

set_option autoImplicit false
namespace VLean.K.Family.MemberType
open Swirl J0 Expressions ExportCore
open Judgment.Normal (Active)
open Nested.Header (RowAt)
open Nested.Publication (digest_total opened)
open Slot.FamilyIds (Kind kinds recursor rules folded once buses bus_checked provider_of_request
  absorbed row_of_contains rulesGive rulesTake ruleTake ruleGive)
open Family.Seal (Row)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {r : Frame} {j : Nat}

/-- The interface has a digest after its header and its name, and the batch requests
this digest for the term `ty` at the rank `q`. -/
def Typed (events : List Event) (log : Log) (q ty : F) (info : Digest) : Prop :=
  ∃ (header name d : Digest) (rest : List Digest),
    Absorb log zero (header :: name :: d :: rest) info ∧ ((136, q :: ty :: d), (1 : F)) ∈ events

theorem Typed.snoc {q ty : F} {info next rule : Digest} (h : Typed events log q ty info)
    (call : (⟨info, rule, next⟩ : Call) ∈ log) : Typed events log q ty next := by
  obtain ⟨header, name, d, rest, opens, asked⟩ := h
  exact ⟨header, name, d, rest ++ [rule], Literals.absorb_snoc opens call, asked⟩

/-- The type in the record of a slot. -/
def HasType (events : List Event) (id ty : F) : Prop :=
  ∃ kind universes fields, ((7, id :: kind :: universes :: ty :: fields), (1 : F)) ∈ events

theorem HasType.eq (batch : Batch key params pvs heights traces events) {id ty ty' : F}
    (h : HasType events id ty) (h' : HasType events id ty') : ty = ty' := by
  obtain ⟨_, _, _, sent⟩ := h
  obtain ⟨_, _, _, sent'⟩ := h'
  obtain ⟨_, balance, ext⟩ := batch.balance
  have same := Stores.lookup_agree batch.decoded batch.stores batch.evaluation balance ext
    (by decide) sent sent'
  exact (List.cons.inj (List.cons.inj (List.cons.inj same).2).2).1

theorem kind_type {x : Kind} (h : Active params events x.rule r) :
    HasType events (cell r.cur 2) (cell r.cur 5) := by
  refine ⟨cell r.cur 3, cell r.cur 4, L.cols r.cur 6 20, ?_⟩
  exact h.record (bus := 7) (start := 2) (width := 24) (by
    refine List.mem_append_left _ (List.mem_cons_of_mem _ ?_)
    simp [Kind.reads, Kind.rule, Slot.FamilyIds.rule])

/-- An interface row requests the digest of its type. -/
theorem kind_asks {x : Kind} (listed : x ∈ kinds) (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (h : Row key params pvs traces events x.rule j r) :
    ((136, cell r.cur 1 :: cell r.cur 5 :: rowDigest r x.type), (1 : F)) ∈ events := by
  obtain ⟨a, at_⟩ := h.place
  have at_ : RowAt key pvs traces (reader x).air j a r := at_
  have content := List.all_eq_true.mp checked x listed
  change (key.circuit.airs[(reader x).air]?).any _ = true at content
  rw [at_.1, Option.any_some] at content
  have live : cell r.cur 0 = 1 := h.active.live
  have asked := (row_of_contains batch at_ content live).active.request (bus := 136)
    (message := [c 1, c 5] ++ Nested.Publication.digest x.type) (List.mem_singleton.mpr rfl)
  simpa only [List.map_append, List.map_cons, List.map_nil, digest_total, total,
    List.cons_append, List.nil_append] using asked

/-- The state after the type has the requested digest in the third place. -/
theorem kind_typed {x : Kind} (listed : x ∈ kinds) (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (compress : UnitCompressLogged log events)
    (h : Row key params pvs traces events x.rule j r) :
    Typed events log (cell r.cur 1) (cell r.cur 5) (rowDigest r (x.state + 16)) := by
  have asked := kind_asks listed batch checked h
  have h := h.active
  simp only [kinds, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact ⟨_, _, _, [], .step (opened h (state := 40) compress
      (fields := [k 68, c 4, c 28, c 29, c 30, c 31, k 0, k 0]) rfl (by decide))
      (.step (absorbed h (left := 40) (right := 10) (next := 48) compress (by decide))
      (.step (absorbed h (left := 48) (right := 32) (next := 56) compress (by decide)) .done)), asked⟩
  · exact ⟨_, _, _, [], .step (opened h (state := 38) compress
      (fields := [k 69, c 4, c 28, c 29, k 0, k 0, k 0, k 0]) rfl (by decide))
      (.step (absorbed h (left := 38) (right := 10) (next := 46) compress (by decide))
      (.step (absorbed h (left := 46) (right := 30) (next := 54) compress (by decide)) .done)), asked⟩
  · exact ⟨_, _, _, [], .step (opened h (state := 42) compress
      (fields := [k 70, c 4, c 28, c 29, c 30, c 31, c 32, c 33]) rfl (by decide))
      (.step (absorbed h (left := 42) (right := 10) (next := 50) compress (by decide))
      (.step (absorbed h (left := 50) (right := 34) (next := 58) compress (by decide)) .done)), asked⟩

/-- Every state of a recursor's interface has a digest of the type of its slot,
requested at the rank in the key of the chain. -/
theorem rules_typed (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (members : Slot.FamilyIds.checkInventory key = true)
    (compress : UnitCompressLogged log events) {q id n ty : F} {state : Digest}
    (record : HasType events id ty) (sent : ((135, [q, id, n] ++ state), (1 : F)) ∈ events) :
    Typed events log q ty state := by
  generalize size : n.val = m
  induction m using Nat.strong_induction_on generalizing n state with
  | ind m ih =>
  obtain ⟨p, listed, flow, r, uses⟩ :=
    provider_of_request batch (bus_checked members (bus := 135) (ports := folded) (by simp [buses]))
      (by decide) sent
  obtain ⟨_, row⟩ := uses.row
  have text := uses.message
  simp only [folded, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl
  · have row : Row key params pvs traces events recursor.rule _ r := row
    simp only [once, rulesGive, List.map_cons, total, digest_total,
      List.cons_append, List.nil_append, List.cons.injEq] at text
    obtain ⟨rfl, rfl, rfl, rfl⟩ := text
    obtain rfl := record.eq batch (kind_type row.active)
    exact kind_typed (x := recursor) (by simp [kinds]) batch checked compress row
  · exact (flow rfl).elim
  · exact (flow rfl).elim
  · have h : Active params events rules r := row.active
    simp only [once, ruleGive, List.map_cons, total, digest_total,
      List.cons_append, List.nil_append, List.cons.injEq] at text
    obtain ⟨rfl, rfl, rfl, rfl⟩ := text
    have bound : (cell r.cur 3).val < 2 ^ 28 :=
      h.bound (s := Nested.Header.splitAt 0 (c 3) 7) (by decide) h.live
    have request := h.request (bus := 135) (message := ruleTake) (by decide)
    simp only [ruleTake, List.map_append, List.map_cons, List.map_nil, total, digest_total] at request
    exact (ih _ (by rw [← size, valAddOne bound]; omega) request rfl).snoc
      (absorbed h (left := 94) (right := 86) (next := 102) compress (by decide))

/-- The interface that a member row provides has a digest of the type of its slot. -/
theorem kind_output_typed {x : Kind} (listed : x ∈ kinds) (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (members : Slot.FamilyIds.checkInventory key = true)
    (compress : UnitCompressLogged log events) (h : Row key params pvs traces events x.rule j r) :
    Typed events log (cell r.cur 1) (cell r.cur 5) (rowDigest r x.output) := by
  by_cases role : x.role = 2
  · have eq : x = recursor := by
      simp only [kinds, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl <;> first | rfl | exact absurd role (by decide)
    subst eq
    have request := h.active.request (bus := 135) (message := rulesTake) (by decide)
    simp only [rulesTake, List.map_append, List.map_cons, List.map_nil, total, digest_total] at request
    exact rules_typed batch checked members compress (kind_type h.active) request
  · rw [Kind.output, ite_eq_right role]
    exact kind_typed listed batch checked compress h

end VLean.K.Family.MemberType
