import Proof.K.Nested.Publication.Complete
import Proof.K.Nested.Publication.Binding

/-! The publications of a nested block: the last ten rules of
`docs/nested-public/seal.md`.

An active declaration row of AIR 242 publishes the slot of one entry of the
header tables of an admitted block. The admission row of the block requests its
certificate on bus 408. The published rank is the rank of the header, and the
address commits to the entry's role and indices, to the block root and to the
interface root of this rank. The block root opens to the ordered names and
type digests of the tables. An active rule row on bus 82 publishes a rule of
the same tables. Conversely, each entry of the tables has its publication row.

The theorems use the selector of the row only, so they also hold for a row that
has no export. They do not interpret the certificate, the type digests of bus
55, the axiom sets of buses 38 and 78, or the interface root of bus 139. The
rows behind those requests are the subject of other modules. -/

set_option autoImplicit false
namespace VLean.K.Nested.Publication
open Swirl J0 Expressions ExportCore GroupedExport
open Judgment.Normal (Active)
open Header (Row hdr member scalars Recovers Tables tables_of_read)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {arena : Nat → Vector F 8} {a : Air} {row_ : Frame} {out : List Event} {route : Route}

/-- The role in the address: 0 for an inductive type, 1 for a constructor and
2 for a recursor. -/
def roleOf (route : Route) : F :=
  if route.occurrence = 74 then if route.gateCol = 54 then 1 else 0 else 2

private def addressStart (route : Route) : Nat :=
  match route.computation with
  | .chain _ (.row start) _ _ _ => start
  | _ => 0

/-- The declaration routes of AIR 242: gate, slot column and address column. -/
private theorem nested_routes (listed : route ∈ routes) (air : route.air = 242) :
    (route.gateCol, route.occurrence, addressStart route) ∈
      [(52, 184, 399), (52, 74, 516), (53, 176, 392), (54, 74, 431)] := by
  have all : (routes.all fun q => q.air != 242 || [(52, 184, 399), (52, 74, 516), (53, 176, 392),
      (54, 74, 431)].contains (q.gateCol, q.occurrence, addressStart q)) = true := by decide
  have at_ := List.all_eq_true.mp all route listed
  simpa only [air, bne_self_eq_false, Bool.false_or, List.contains_iff_mem] using at_

private theorem entry_address (start : addressStart route ≠ 0) :
    (route.entry params row_).address = rowDigest row_ (addressStart route) := by
  unfold addressStart at start ⊢
  unfold Route.entry
  split at start
  · next h => rw [h]; exact read_row _ _ _
  · contradiction

/-- The published entry of a declaration row, in the tables of a checked
header. The row of selector 52 publishes original members, and the row of
selector 53 auxiliary recursors. -/
def Declares (key : OracleCircuit) (params : Array F) (pvs : List (Array F)) (traces : List (Option Trace))
    (events : List Event) (log : Log) (route : Route) (slot rank : F) (address : Digest) : Prop :=
  ∃ j r T i n, Row key params pvs traces events hdr j r ∧ Recovers key params pvs traces events r T ∧
    rank = cell r.cur 167 ∧ Published log events r T (roleOf route) i n slot address ∧
    (route.gateCol = 52 → i.val < T.members.length) ∧ (route.gateCol = 53 → T.members.length ≤ i.val)

/-- Every selected declaration row of AIR 242 publishes an entry of the tables
of an admitted block. No multiplicity is needed. -/
theorem active_published (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (arrays : Arrays.checkInventory key = true)
    (get : Arrays.checkGet key = true) (compress : UnitCompressLogged log events)
    (replay : SetupReplay arena params log) (airMem : a ∈ key.circuit.airs)
    (active : ActiveRow route a params row_ out events) (air : route.air = 242) :
    Declares key params pvs traces events log route (cell row_.cur route.occurrence)
      (cell row_.cur (rankOf route)) (route.entry params row_).address := by
  have header := header_checked checked
  have known := nested_routes active.listed air
  have live {m : LevelNorm.Member} (listed : m ∈ publishers) (gate : route.gateCol = m.selector) :
      Active params events m row_ :=
    publisher_active batch checked listed airMem (active.airId.trans air) active.accepted active.included
      (gate ▸ active.live)
  have entry := entry_address (params := params) (row_ := row_) (route := route)
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at known
  rcases known with ⟨gate, slot, start⟩ | ⟨gate, slot, start⟩ | ⟨gate, slot, start⟩ | ⟨gate, slot, start⟩ <;>
    rw [start] at entry <;> rw [entry (by decide), slot]
  · have on := live (m := publishType) (by simp [publishers]) gate
    obtain ⟨j, r, T, row, block, first, tables, _⟩ := tables_of_read batch header (on.request (bus := 222)
      (message := [c 67, c 118, c 163, c 157, c 142, c 130, c 127, c 145, c 133, c 151, c 136, c 139, c 148, c 154,
        c 220, c 226, c 124, c 223]) (List.mem_append_left _ (by decide)))
    obtain ⟨own, rank, below⟩ :=
      original_recursor batch checked compress replay row tables on block.symm first.symm
    have same : rowDigest row_ 399 = rowDigest row_ 200 := copied (src := recAddress.address) on.live fun e he =>
      on.zero (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ he)))
    rw [same]
    refine ⟨j, r, T, _, 0, row, tables, ?_, ?_, fun _ => below, fun other => ?_⟩
    · simpa only [rankOf, gate, ite_true] using rank
    · simpa only [roleOf, slot, show ¬(184 : Nat) = 74 by decide, ite_false] using own
    · exact absurd (gate.symm.trans other) (by decide)
  · have on := live (m := publishType) (by simp [publishers]) gate
    obtain ⟨j, r, T, row, block, first, tables, _⟩ := tables_of_read batch header (on.request (bus := 222)
      (message := [c 67, c 118, c 163, c 157, c 142, c 130, c 127, c 145, c 133, c 151, c 136, c 139, c 148, c 154,
        c 220, c 226, c 124, c 223]) (List.mem_append_left _ (by decide)))
    obtain ⟨_, rank, below⟩ :=
      original_recursor batch checked compress replay row tables on block.symm first.symm
    have own := original_former batch checked compress replay row tables arrays get on block.symm first.symm
    have same : rowDigest row_ 516 = rowDigest row_ 90 := copied (src := indAddress.address) on.live fun e he =>
      on.zero (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ he)))
    rw [same]
    refine ⟨j, r, T, _, 0, row, tables, ?_, ?_, fun _ => below, fun other => ?_⟩
    · simpa only [rankOf, gate, ite_true] using rank
    · simpa only [roleOf, slot, gate, show ¬(52 : Nat) = 54 by decide, ite_true, ite_false] using own
    · exact absurd (gate.symm.trans other) (by decide)
  · have on := live (m := publishAux) (by simp [publishers]) gate
    obtain ⟨j, r, T, row, block, first, tables, _⟩ := tables_of_read batch header (on.request (bus := 222)
      (message := [c 67, c 107, c 152, c 146, c 131, c 119, c 116, c 134, c 122, c 140, c 125, c 128, c 137, c 143,
        c 218, c 224, c 113, c 221]) (List.mem_append_left _ (by decide)))
    obtain ⟨own, rank, above⟩ :=
      auxiliary_recursor batch checked compress replay row tables on block.symm first.symm
    have same : rowDigest row_ 392 = rowDigest row_ 192 := copied (src := auxAddress.address) on.live fun e he =>
      on.zero (List.mem_append_right _ (List.mem_append_right _ he))
    rw [same]
    refine ⟨j, r, T, _, 0, row, tables, ?_, ?_, fun other => ?_, fun _ => above⟩
    · simpa only [rankOf, gate, show ¬(53 : Nat) = 52 by decide, ite_true, ite_false] using rank
    · simpa only [roleOf, slot, show ¬(176 : Nat) = 74 by decide, ite_false] using own
    · exact absurd (gate.symm.trans other) (by decide)
  · have on := live (m := publishCtor) (by simp [publishers]) gate
    obtain ⟨j, r, T, row, block, first, tables, _⟩ := tables_of_read batch header (on.request (bus := 222)
      (message := [c 67, c 116, c 179, c 173, c 158, c 140, c 137, c 161, c 143, c 167, c 146, c 155, c 164, c 170,
        c 236, c 251, c 131, c 239]) (List.mem_append_left _ (by decide)))
    obtain ⟨own, rank⟩ := original_ctor batch checked compress replay row tables on block.symm first.symm
    have same : rowDigest row_ 431 = rowDigest row_ 90 := copied (src := ctorAddress.address) on.live fun e he =>
      on.zero (List.mem_append_right _ (List.mem_append_right _ he))
    rw [same]
    refine ⟨j, r, T, cell row_.cur 128, cell row_.cur 134, row, tables, ?_, ?_, fun other => ?_, fun other => ?_⟩
    · simpa only [rankOf, gate, show ¬(54 : Nat) = 52 by decide, show ¬(54 : Nat) = 53 by decide,
        ite_false] using rank
    · simpa only [roleOf, slot, gate, ite_true] using own
    · exact absurd (gate.symm.trans other) (by decide)
    · exact absurd (gate.symm.trans other) (by decide)

/-- The last rank sent on the source bus is the one in the publication. -/
theorem source_rank {slot : F} {rest : List F}
    (checked : checkInventory key = true)
    (source : Slot.SourceRow key params events 26 slot rest route a row_ out) (air : route.air = 242) :
    rest = [cell row_.cur (rankOf route)] := by
  obtain ⟨it, mem, fit, m, _, _, eq⟩ := source.register
  simp only [checkInventory, Bool.and_eq_true] at checked
  have content := List.all_eq_true.mp checked.1.1.2 a source.member
  simp only [source.airId.trans air, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at content
  have shape := List.all_eq_true.mp content.2 it mem
  have bus : it.bus = 26 := congrArg (fun e : Event => e.1.1) eq
  simp only [bus, bne_self_eq_false, Bool.false_or] at shape
  have shape := List.all_eq_true.mp shape route (List.mem_filter.mpr ⟨source.listed, beq_iff_eq.mpr air⟩)
  simp only [fit, Bool.not_true, Bool.false_or, beq_iff_eq] at shape
  have msg : it.message.map (total params row_) = slot :: rest := congrArg (fun e : Event => e.1.2) eq
  rw [shape] at msg
  exact (List.cons.inj msg).2.symm

/-- A local declaration source of AIR 242. The fields after the slot in its
bus 26 message are the rank of the header alone, and the address that the
batch reads at the slot is the published one. -/
theorem declaration_published {slot : F} {rest : List F}
    (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (arrays : Arrays.checkInventory key = true)
    (get : Arrays.checkGet key = true) (compress : UnitCompressLogged log events)
    (replay : SetupReplay arena params log)
    (source : Slot.SourceRow key params events 26 slot rest route a row_ out) (air : route.air = 242) :
    ∃ rank, rest = [rank] ∧
      Declares key params pvs traces events log route slot rank (Address.read traces slot) := by
  have listed : route ∈ routes := (List.mem_filter.mp source.listed).1
  refine ⟨cell row_.cur (rankOf route), source_rank checked source air, ?_⟩
  rw [source.address batch replay, ← source.slot]
  exact active_published batch checked arrays get compress replay source.member
      ⟨listed, source.airId, source.accepted, source.included, source.live⟩ air

/-- A local rule item of AIR 242 is a rule of the tables of an admitted block,
at the index of the item and under the slot of its recursor. The rules of
selector 54 belong to original members and agree with their constructors. The
rules of selector 55 belong to auxiliary recursors. -/
theorem rule_published {recursor index : F} {item : Digest} {p : RecItem.LocalPlan}
    (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (compress : UnitCompressLogged log events)
    (replay : SetupReplay arena params log)
    (source : RecItem.LocalRow key params traces events log recursor index item p a row_ out)
    (air : p.air = 242) :
    ∃ j r T i, Row key params pvs traces events hdr j r ∧ Recovers key params pvs traces events r T ∧
      RulePublished log events r T i index recursor item ∧
      (p.gate = 54 ∧ i.val < T.members.length ∧ FromConstructor T i index ∨
        p.gate = 55 ∧ T.members.length ≤ i.val) := by
  have header := header_checked checked
  have opens := p.opens replay compress source.checked source.accepted source.included source.live
  rw [source.digestEq] at opens
  have known := source.plan
  have slot := source.slot
  have position := source.position
  have live := source.live
  have airId := source.airId.trans air
  simp only [RecItem.localPlans, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl <;> try exact absurd air (by decide)
  · have on := publisher_active batch checked (m := publishCtor) (by simp [publishers]) source.air airId
      source.accepted source.included live
    obtain ⟨j, r, T, row, block, first, tables, _⟩ := tables_of_read batch header (on.request (bus := 222)
      (message := [c 67, c 116, c 179, c 173, c 158, c 140, c 137, c 161, c 143, c 167, c 146, c 155, c 164, c 170,
        c 236, c 251, c 131, c 239]) (List.mem_append_left _ (by decide)))
    obtain ⟨own, below⟩ :=
      original_rule batch checked row tables compress replay on block.symm first.symm opens
    subst slot position
    obtain ⟨x, y, at_, _, ruleAt, _⟩ := own.entry
    exact ⟨j, r, T, _, row, tables, own,
      .inl ⟨rfl, below, rule_constructor batch checked row tables at_ ruleAt below⟩⟩
  · have on := publisher_active batch checked (m := publishRule) (by simp [publishers]) source.air airId
      source.accepted source.included live
    obtain ⟨j, r, T, row, block, first, tables, _⟩ := tables_of_read batch header (on.request (bus := 222)
      (message := [c 67, c 98, c 158, c 152, c 137, c 122, c 119, c 140, c 125, c 146, c 128, c 134, c 143, c 149,
        c 215, c 230, c 113, c 218]) (by decide))
    obtain ⟨own, above⟩ :=
      auxiliary_rule batch checked row tables compress replay on block.symm first.symm opens
    subst slot position
    exact ⟨j, r, T, _, row, tables, own, .inr ⟨rfl, above⟩⟩

end VLean.K.Nested.Publication
