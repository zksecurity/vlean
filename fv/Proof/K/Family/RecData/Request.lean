import Proof.K.Family.RecData.Inventory
import Proof.K.Family.Direct.Rows
import Proof.K.Family.Empty.Rows
import Proof.K.Family.Location.Rows
import Proof.K.RecItem.Import

/-! A RecData or RecK request is answered by a selected row of one of the
seven sites. The row requests the slot record of the same identifier, which
has kind 6 and the rank of the message, so nothing is assumed about the
consumer. `DataRow` and `KRow` list the sites with their columns. RecK is
provided only by an imported row, an ordinary family and the direct
proposition rule, each with a K flag of 1. A local row is a live row of its
export route (`Source.active`), so the theorems about that route apply to it. -/

set_option autoImplicit false
namespace VLean.K.Family.RecData
open Swirl Expressions ExportCore
open Nested.Header (RowAt emits_of_mem)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event}
  {p : Provider} {a : Air} {r : Frame} {id pre np ni rank : F}

/-- A selected row of the site `p`, with its events. -/
structure Source (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (p : Provider) (a : Air) (r : Frame)
    (out : List Event) : Prop where
  place : ∃ j, RowAt key pvs traces p.air j a r
  airId : a.id = p.air
  accepted : row a params r = some out
  included : ∀ e ∈ out, e ∈ events
  requests : p.slotRequest ∈ a.interactions
  columns : p.Columns params r

theorem Source.member (h : Source key params pvs traces events p a r out) : a ∈ key.circuit.airs :=
  let ⟨_, placed⟩ := h.place
  List.mem_of_getElem? placed.1

/-- The row that computes the address of the recursor. An imported row has an
import route, and the others have an export route. -/
def Provider.route : Provider → Route
  | .imported => RecItem.importRoute
  | .ordinary => Location.recursorRoute
  | .empty => Empty.recursorRoute
  | .positive => Direct.recursorRoute .positive
  | .prop => Direct.recursorRoute .prop
  | .original => ⟨242, 1905, 45, 184, 604, 52, .chain 1902 (.row 399) (.row 321) (.row 349) 407⟩
  | .auxiliary => ⟨242, 2039, 45, 176, 616, 53, .chain 2036 (.row 392) (.row 303) (.row 342) 400⟩

/-- The site of a direct rule. -/
def Provider.direct : Direct.Kind → Provider
  | .positive => .positive
  | .prop => .prop

theorem Provider.direct_route (t : Direct.Kind) : (Provider.direct t).route = Direct.recursorRoute t := by
  cases t <;> rfl

theorem Provider.route_columns (p : Provider) :
    p.route.air = p.air ∧ p.route.gateCol = p.gate ∧ p.route.occurrence = p.slot := by
  cases p <;> exact ⟨rfl, rfl, rfl⟩

theorem Provider.route_listed (here : p ≠ .imported) : p.route ∈ ExportCore.routes := by
  cases p
  case imported => exact absurd rfl here
  all_goals simp [Provider.route, ExportCore.routes, Location.recursorRoute, Empty.recursorRoute,
    Direct.recursorRoute]

/-- A row of this batch is the row of an export route. -/
theorem Source.active (h : Source key params pvs traces events p a r out) (here : p ≠ .imported) :
    ActiveRow p.route a params r out events :=
  ⟨Provider.route_listed here, h.airId.trans p.route_columns.1.symm, h.accepted, h.included,
    p.route_columns.2.1 ▸ h.columns.live⟩

/-- The slot record of the row. -/
theorem Source.record (h : Source key params pvs traces events p a r out) :
    ((7, L.cols r.cur p.slot 24), (1 : F)) ∈ events := by
  have sent := h.included _ (L.row_emit h.accepted h.requests)
  simpa only [emit, Provider.slotRequest, List.map_map, Function.comp_def, total, h.columns.live,
    L.cols, List.range'_eq_map_range] using sent

/-- The slot request of the row has kind 6 and the rank of the site. -/
theorem Source.slot (h : Source key params pvs traces events p a r out) :
    ∃ u ty v hv ax tail, ((7, cell r.cur p.slot :: 6 :: u :: ty :: v :: hv :: ax ::
      total params r p.rank :: tail), (1 : F)) ∈ events := by
  refine ⟨cell r.cur (p.slot + 2), cell r.cur (p.slot + 3), cell r.cur (p.slot + 4),
    cell r.cur (p.slot + 5), cell r.cur (p.slot + 6), L.cols r.cur (p.slot + 8) 16, ?_⟩
  rw [← h.columns.kind, ← h.columns.rank]
  exact h.record

/-- The interaction that answers a request on either bus. -/
private theorem provider_of_request {bus : Nat} {message : List F}
    (batch : Batch key params pvs heights traces events) (internal : bus ≠ 2)
    (sent : ((bus, message), (1 : F)) ∈ events) :
    ∃ i j a r it m, RowAt key pvs traces i j a r ∧ a.id = i ∧ a ∈ key.circuit.airs ∧
      it ∈ a.interactions ∧ it.bus = bus ∧ it.message.map (total params r) = message ∧
      total params r it.count = m ∧ m ≠ 0 ∧ m ≠ 1 := by
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  obtain ⟨_, balance, ext⟩ := batch.balance
  obtain ⟨m, provider, nz, no⟩ :=
    Stores.match_local balance (Generated.event_bound layout batch.evaluation) ext internal sent
  obtain ⟨s, site⟩ := emits_of_mem batch.evaluation provider
  obtain ⟨a, r, it, place, airId, member, itAt, msg⟩ := site.origin batch
  exact ⟨s.air, s.row, a, r, it, m, place, airId, member, List.fst_mem_of_mem_zipIdx itAt,
    congrArg (fun e : Event => e.1.1) msg, congrArg (fun e : Event => e.1.2) msg,
    congrArg Prod.snd msg, nz, no⟩

private theorem source_of_site {i j : Nat} (batch : Batch key params pvs heights traces events)
    (place : RowAt key pvs traces i j a r) (airId : a.id = i) (site : siteMatches a p = true)
    (columns : p.Columns params r) : ∃ out, Source key params pvs traces events p a r out := by
  simp only [siteMatches, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at site
  obtain ⟨out, accepted, included⟩ := place.checked batch.evaluation
  exact ⟨out, ⟨j, site.1.1 ▸ airId.symm ▸ place⟩, site.1.1, accepted, included, site.1.2, columns⟩

/-- A RecData request is answered by a selected row of one of the sites. -/
theorem source_of_data_message {msg : List F} (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true)
    (sent : ((81, msg), (1 : F)) ∈ events) :
    ∃ p a r out, Source key params pvs traces events p a r out ∧
      p.dataMessage.map (total params r) = msg := by
  obtain ⟨i, j, a, r, it, m, place, airId, member, registered, bus, message, count, nz, no⟩ :=
    provider_of_request batch (by decide) sent
  obtain ⟨_, accepted, _⟩ := place.checked batch.evaluation
  have check := List.all_eq_true.mp (List.all_eq_true.mp checked a member) it registered
  simp only [interactionMatches, bus, bne_self_eq_false, Bool.false_or, Bool.and_eq_true,
    Bool.or_eq_true] at check
  rcases check.1 with bit | listed
  · have bit := Range.requestCountBit_sound bit (row_total accepted).1
    rw [count] at bit
    exact (bit.elim nz no).elim
  · obtain ⟨p, _, matched⟩ := List.any_eq_true.mp listed
    simp only [Bool.and_eq_true, beq_iff_eq] at matched
    obtain ⟨rfl, site⟩ := matched
    have live : cell r.cur p.dataMult ≠ 0 := by
      intro zero
      exact nz (by rw [← count]; simp only [Provider.dataProvides, total, zero]; rfl)
    obtain ⟨out, source⟩ := source_of_site batch place airId site
      (dataColumns site (row_total accepted).1 live)
    exact ⟨p, a, r, out, source, message⟩

theorem source_of_recData (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true)
    (sent : ((81, [id, pre, ni, rank]), (1 : F)) ∈ events) :
    ∃ p a r out, Source key params pvs traces events p a r out ∧
      p.dataMessage.map (total params r) = [id, pre, ni, rank] :=
  source_of_data_message batch checked sent

theorem slot_of_message {tail : List F} (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true)
    (sent : ((81, id :: tail), (1 : F)) ∈ events) :
    ∃ rest, ((7, id :: 6 :: rest), (1 : F)) ∈ events := by
  obtain ⟨p, _, r, _, source, msg⟩ := source_of_data_message batch checked sent
  have ident : cell r.cur p.slot = id := by
    simpa [Provider.dataMessage, total] using congrArg List.head? msg
  obtain ⟨_, _, _, _, _, _, slot⟩ := source.slot
  exact ⟨_, ident ▸ slot⟩

/-- A RecK request is answered by a selected row with a K flag of 1. -/
theorem source_of_recK (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (sent : ((83, [id, np, rank]), (1 : F)) ∈ events) :
    ∃ p a r out, Source key params pvs traces events p a r out ∧ p.KColumns r ∧
      p.kMessage.map (total params r) = [id, np, rank] := by
  obtain ⟨i, j, a, r, it, m, place, airId, member, registered, bus, message, count, nz, no⟩ :=
    provider_of_request batch (by decide) sent
  obtain ⟨_, accepted, _⟩ := place.checked batch.evaluation
  have check := List.all_eq_true.mp (List.all_eq_true.mp checked a member) it registered
  simp only [interactionMatches, bus, bne_self_eq_false, Bool.false_or, Bool.and_eq_true,
    Bool.or_eq_true] at check
  rcases check.2 with bit | listed
  · have bit := Range.requestCountBit_sound bit (row_total accepted).1
    rw [count] at bit
    exact (bit.elim nz no).elim
  · obtain ⟨p, _, matched⟩ := List.any_eq_true.mp listed
    simp only [Bool.and_eq_true, beq_iff_eq] at matched
    obtain ⟨⟨provides, site⟩, gated⟩ := matched
    cases column : p.kMult with
    | none => simp [Provider.kProvides, column] at provides
    | some pair =>
      obtain ⟨mult, flag⟩ := pair
      obtain rfl : it = ⟨83, p.kMessage, .neg (.cur mult), 0⟩ := by
        simpa [Provider.kProvides, column] using provides
      have live : cell r.cur mult ≠ 0 := by
        intro zero
        exact nz (by rw [← count]; simp only [total, zero]; rfl)
      obtain ⟨columns, isK⟩ := kColumns site gated column (row_total accepted).1 live
      obtain ⟨out, source⟩ := source_of_site batch place airId site columns
      exact ⟨p, a, r, out, source, isK, message⟩

theorem data_fields (message : p.dataMessage.map (total params r) = [id, pre, ni, rank]) :
    cell r.cur p.slot = id ∧ total params r p.recPrefix = pre ∧ total params r p.numIndices = ni ∧
      total params r p.rank = rank := by
  simpa only [Provider.dataMessage, List.map_cons, List.map_nil, total, List.cons.injEq,
    and_true] using message

theorem k_fields (message : p.kMessage.map (total params r) = [id, np, rank]) :
    cell r.cur p.slot = id ∧ total params r p.numParams = np ∧ total params r p.rank = rank := by
  simpa only [Provider.kMessage, List.map_cons, List.map_nil, total, List.cons.injEq,
    and_true] using message

/-- A RecData request comes with a slot request for the same identifier, of
kind 6 and at the same rank. -/
theorem slot_of_recData (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true)
    (sent : ((81, [id, pre, ni, rank]), (1 : F)) ∈ events) :
    ∃ u ty v hv ax tail,
      ((7, id :: 6 :: u :: ty :: v :: hv :: ax :: rank :: tail), (1 : F)) ∈ events := by
  obtain ⟨p, a, r, out, source, message⟩ := source_of_recData batch checked sent
  obtain ⟨rfl, _, _, rfl⟩ := data_fields message
  exact source.slot

/-- The same for a RecK request. -/
theorem slot_of_recK (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (sent : ((83, [id, np, rank]), (1 : F)) ∈ events) :
    ∃ u ty v hv ax tail,
      ((7, id :: 6 :: u :: ty :: v :: hv :: ax :: rank :: tail), (1 : F)) ∈ events := by
  obtain ⟨p, a, r, out, source, _, message⟩ := source_of_recK batch checked sent
  obtain ⟨rfl, _, rfl⟩ := k_fields message
  exact source.slot

private theorem slot_unique {kind u ty v hv ax last u' ty' v' hv' ax' : F} {tail tail' : List F}
    (batch : Batch key params pvs heights traces events)
    (slot : ((7, id :: kind :: u :: ty :: v :: hv :: ax :: last :: tail), (1 : F)) ∈ events)
    (found : ((7, id :: 6 :: u' :: ty' :: v' :: hv' :: ax' :: rank :: tail'), (1 : F)) ∈ events) :
    kind = 6 ∧ last = rank := by
  obtain ⟨_, balance, ext⟩ := batch.balance
  have same := Stores.lookup_agree batch.decoded batch.stores batch.evaluation balance ext
    (by decide) slot found
  simp only [List.cons.injEq] at same
  exact ⟨same.1, same.2.2.2.2.2.2.1⟩

/-- Slot records are unique, so any slot request for the identifier has kind 6
and the rank of the RecData message. -/
theorem recData_slot_agrees {kind u ty v hv ax last : F} {tail : List F}
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (sent : ((81, [id, pre, ni, rank]), (1 : F)) ∈ events)
    (slot : ((7, id :: kind :: u :: ty :: v :: hv :: ax :: last :: tail), (1 : F)) ∈ events) :
    kind = 6 ∧ last = rank := by
  obtain ⟨_, _, _, _, _, _, found⟩ := slot_of_recData batch checked sent
  exact slot_unique batch slot found

theorem recK_slot_agrees {kind u ty v hv ax last : F} {tail : List F}
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (sent : ((83, [id, np, rank]), (1 : F)) ∈ events)
    (slot : ((7, id :: kind :: u :: ty :: v :: hv :: ax :: last :: tail), (1 : F)) ∈ events) :
    kind = 6 ∧ last = rank := by
  obtain ⟨_, _, _, _, _, _, found⟩ := slot_of_recK batch checked sent
  exact slot_unique batch slot found

/-- Requests on the two buses for one identifier have one rank. -/
theorem recK_rank {last : F} (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (data : ((81, [id, pre, ni, rank]), (1 : F)) ∈ events)
    (sent : ((83, [id, np, last]), (1 : F)) ∈ events) : last = rank := by
  obtain ⟨_, _, _, _, _, _, slot⟩ := slot_of_recK batch checked sent
  exact (recData_slot_agrees batch checked data slot).2

/-- The row that answers a RecData request `[id, pre, ni, rank]`, with the
columns of its counts. -/
inductive DataRow (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (id pre ni rank : F) : Prop
  | imported {a : Air} {r : Frame} {out : List Event}
      (source : Source key params pvs traces events .imported a r out) (slot : cell r.cur 1 = id)
      (recPrefix : pre = cell r.cur 68 + cell r.cur 74 + cell r.cur 77)
      (numIndices : ni = cell r.cur 71) (zero : rank = 0)
  | ordinary {a : Air} {r : Frame} {out : List Event}
      (source : Source key params pvs traces events .ordinary a r out) (slot : cell r.cur 233 = id)
      (recPrefix : pre = cell r.cur 26 + cell r.cur 163 + cell r.cur 223)
      (numIndices : ni = cell r.cur 114) (own : rank = cell r.cur 372)
  | empty {a : Air} {r : Frame} {out : List Event}
      (source : Source key params pvs traces events .empty a r out) (slot : cell r.cur 35 = id)
      (recPrefix : pre = 1) (numIndices : ni = 0) (own : rank = cell r.cur 68)
  | direct (t : Direct.Kind) {a : Air} {r : Frame} {out : List Event}
      (source : Source key params pvs traces events (.direct t) a r out) (slot : cell r.cur 48 = id)
      (recPrefix : pre = 1 + cell r.cur 36) (numIndices : ni = 0) (own : rank = cell r.cur 97)
  | original {a : Air} {r : Frame} {out : List Event}
      (source : Source key params pvs traces events .original a r out) (slot : cell r.cur 184 = id)
      (column : pre = cell r.cur 220)
      (recPrefix : pre = cell r.cur 136 + cell r.cur 139 + cell r.cur 142)
      (numIndices : ni = cell r.cur 178) (own : rank = cell r.cur 236)
  | auxiliary {a : Air} {r : Frame} {out : List Event}
      (source : Source key params pvs traces events .auxiliary a r out) (slot : cell r.cur 176 = id)
      (column : pre = cell r.cur 218)
      (recPrefix : pre = cell r.cur 125 + cell r.cur 128 + cell r.cur 131)
      (numIndices : ni = cell r.cur 167) (own : rank = cell r.cur 234)

/-- The row that answers a RecK request `[id, np, rank]`. The flag is the
K field in the header of the exported interface (`header_of_source`). -/
inductive KRow (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (id np rank : F) : Prop
  | imported {a : Air} {r : Frame} {out : List Event}
      (source : Source key params pvs traces events .imported a r out) (slot : cell r.cur 1 = id)
      (numParams : np = cell r.cur 68) (isK : cell r.cur 80 = 1) (zero : rank = 0)
  | ordinary {a : Air} {r : Frame} {out : List Event}
      (source : Source key params pvs traces events .ordinary a r out) (slot : cell r.cur 233 = id)
      (numParams : np = cell r.cur 223) (isK : cell r.cur 86 = 1) (own : rank = cell r.cur 372)
  | prop {a : Air} {r : Frame} {out : List Event}
      (source : Source key params pvs traces events (.direct .prop) a r out)
      (slot : cell r.cur 48 = id) (numParams : np = 0) (isK : cell r.cur 207 = 1)
      (single : cell r.cur 36 = 1) (nullary : cell r.cur 206 = 0) (own : rank = cell r.cur 97)

theorem dataRow_of_recData (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true)
    (sent : ((81, [id, pre, ni, rank]), (1 : F)) ∈ events) :
    DataRow key params pvs traces events id pre ni rank := by
  obtain ⟨p, a, r, out, source, message⟩ := source_of_recData batch checked sent
  obtain ⟨slot, recPrefix, numIndices, own⟩ := data_fields message
  have sum := source.columns.recPrefix
  cases p
  case imported => exact .imported source slot recPrefix.symm numIndices.symm own.symm
  case ordinary => exact .ordinary source slot recPrefix.symm numIndices.symm own.symm
  case empty => exact .empty source slot recPrefix.symm numIndices.symm own.symm
  case positive => exact .direct .positive source slot recPrefix.symm numIndices.symm own.symm
  case prop => exact .direct .prop source slot recPrefix.symm numIndices.symm own.symm
  case original =>
    refine .original source slot recPrefix.symm ?_ numIndices.symm own.symm
    rw [← recPrefix, sum]
    simp only [Provider.numParams, Provider.numMotives, Provider.numMinors, total]
    grind
  case auxiliary =>
    refine .auxiliary source slot recPrefix.symm ?_ numIndices.symm own.symm
    rw [← recPrefix, sum]
    simp only [Provider.numParams, Provider.numMotives, Provider.numMinors, total]
    grind

theorem kRow_of_recK (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (sent : ((83, [id, np, rank]), (1 : F)) ∈ events) :
    KRow key params pvs traces events id np rank := by
  obtain ⟨p, a, r, out, source, isK, message⟩ := source_of_recK batch checked sent
  obtain ⟨slot, numParams, own⟩ := k_fields message
  cases isK with
  | imported flag => exact .imported source slot numParams.symm flag own.symm
  | ordinary flag => exact .ordinary source slot numParams.symm flag own.symm
  | prop flag single one nullary =>
    exact .prop source slot numParams.symm flag single nullary own.symm

end VLean.K.Family.RecData
