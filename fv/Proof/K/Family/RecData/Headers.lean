import Proof.K.Family.RecData.Imports
import Proof.K.Family.RecData.Published
import Proof.K.GroupedExport

/-! The interface that a local recursor exports has the counts of its RecData
and RecK messages. The provider row of the export requests the state after the
last rule, and the chain of states goes back to a row that hashes the header.

For an ordinary recursor the chain keeps the rank and the member index of the
block, and one row has both, so the header row is the provider row itself. The
interface of the empty rule has no rules. For a direct recursor the chain keeps
the K flag and the array of constructors. For a nested recursor the header row
has the block and the member index of the provider row, and both rows read the
same tables. So an earlier batch and this batch give one meaning to the values. -/

set_option autoImplicit false
namespace VLean.K.Family.RecData
open Swirl J0 Expressions ExportCore
open Judgment.Normal (Active)
open Nested.Header (RowAt)
open private provider_of_request from Proof.K.Family.RecData.Request

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- The interface digest of a recursor whose header has these fields. The
universe count, the number of rules and the blocks after the header are free. -/
def RecHeader (log : Log) (info : Digest) (np ni motives minors isK : F) : Prop :=
  ∃ (arity count : F) (name type : Digest) (rules : List Digest),
    Absorb log zero ([70, arity, np, ni, motives, minors, isK, count] :: name :: type :: rules) info

theorem RecInfo.header {log : Log} {info name type : Digest} {rules : List Digest}
    {arity np ni motives minors isK : F} (h : RecInfo log info arity np ni motives minors isK name type rules) :
    RecHeader log info np ni motives minors isK := ⟨_, _, _, _, _, h⟩

/-- An interface digest has one header. -/
theorem RecHeader.unique {log : Log} {info : Digest}
    {np ni motives minors isK np' ni' motives' minors' isK' : F}
    (good : ¬Bad log) (left : RecHeader log info np ni motives minors isK)
    (right : RecHeader log info np' ni' motives' minors' isK') :
    np = np' ∧ ni = ni' ∧ motives = motives' ∧ minors = minors' ∧ isK = isK' := by
  obtain ⟨_, _, _, _, _, left⟩ := left
  obtain ⟨_, _, _, _, _, right⟩ := right
  have eq := (blocks_of_absorb good left).symm.trans (blocks_of_absorb good right)
  simp only [List.cons.injEq, true_and, and_true] at eq
  obtain ⟨⟨_, h1, h2, h3, h4, h5, _⟩, _⟩ := eq
  exact ⟨h1, h2, h3, h4, h5⟩

/-- The row that hashes the header of a direct recursor and the two provider
rows look up the array of constructors. Its length is the number of minor
premises in the header and in the RecData message. -/
def checkHeaders (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a => a.id != 213 ||
    (a.interactions.contains (GroupedExport.snocRequest 5 10 98) &&
      a.interactions.contains (GroupedExport.snocRequest 1 32 33) &&
      a.interactions.contains (GroupedExport.snocRequest 2 32 33))

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event}
  {a : Air} {r : Frame} {log : Log}

/-- The header of the exported interface has the columns of the row. -/
def HeaderAt (log : Log) (params : Array F) (p : Provider) (r : Frame) : Prop :=
  RecHeader log (p.route.entry params r).info (total params r p.numParams) (total params r p.numIndices)
    (total params r p.numMotives) (total params r p.numMinors) (total params r p.isK)

private theorem header_of_head {p : GroupedExport.Plan} {r0 : Frame} {rules : List Digest} {info : Digest}
    {np ni motives minors isK count : F} (head : GroupedExport.Head log events params r0 p)
    (recursor : p.tag = 70) (fields : p.fields.map (total params r0) = [np, ni, motives, minors, isK, count])
    (chain : Absorb log (rowDigest r0 (p.state + 16)) rules info) :
    RecHeader log info np ni motives minors isK := by
  have blocks := head.blocks
  rw [recursor, fields] at blocks
  exact ⟨_, _, _, _, rules, GroupedExport.absorb_append blocks chain⟩

/-- The provider row requests the last state of its chain. -/
private theorem last_state {route : Route} {e : GroupedExport.Ending}
    {ending : Nat → Nat → Option GroupedExport.Ending} {keyed : GroupedExport.Ending → Route → Bool}
    (inv : GroupedExport.checkEndings ending keyed key = true) (member : a ∈ key.circuit.airs)
    (active : ActiveRow route a params r out events) (ended : ending route.air route.register = some e) :
    ((e.request.bus, e.request.message.map (total params r)), (1 : F)) ∈ events ∧
      (e.request.message.map (total params r)).drop e.stateAt = (route.entry params r).info := by
  have at_ := List.all_eq_true.mp (List.all_eq_true.mp inv a member) route
    (List.mem_filter.mpr ⟨active.listed, beq_iff_eq.mpr active.airId.symm⟩)
  simp only [ended, Bool.and_eq_true] at at_
  exact GroupedExport.closing_of_row (Bool.and_eq_true_iff.mp at_.1).1 active.accepted active.included active.live

section Rows
variable (batch : Batch key params pvs heights traces events)
  (compress : UnitCompressLogged log events)
include batch compress

/-! ### Ordinary recursors -/

omit compress in
/-- The first state of a chain is the message of a member row at a position of
the trace. -/
private theorem first_row (guard : GroupedExport.checkBus 71 GroupedExport.Family.sites key = true)
    {message : List F} (sent : ((71, message), (1 : F)) ∈ events) (first : message[31]? = some 0) :
    ∃ j a r out, RowAt key pvs traces 212 j a r ∧ row a params r = some out ∧ (∀ e ∈ out, e ∈ events) ∧
      cell r.cur 0 = 1 ∧ GroupedExport.Family.head.head a 0 = true ∧
      GroupedExport.Family.start.provider.message.map (total params r) = message := by
  obtain ⟨i, j, a, r, it, m, place, airId, member, registered, bus, msg, count, nz, no⟩ :=
    provider_of_request batch (by decide) sent
  obtain ⟨out, accepted, included⟩ := place.checked batch.evaluation
  have inv := List.all_eq_true.mp (List.all_eq_true.mp guard a member) it registered
  simp only [bus, bne_self_eq_false, Bool.false_or, Bool.or_eq_true] at inv
  rcases inv with bit | site
  · have bit := Range.requestCountBit_sound bit (row_total accepted).1
    rw [count] at bit
    exact (bit.elim nz no).elim
  obtain ⟨s, listed, fits⟩ := List.any_eq_true.mp site
  simp only [Bool.and_eq_true, beq_iff_eq] at fits
  obtain ⟨⟨⟨here, rfl⟩, live⟩, checked⟩ := fits
  have live := GroupedExport.liveWhen_sound live accepted (count ▸ nz)
  simp only [GroupedExport.Family.sites, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl
  · obtain rfl : i = 212 := airId.symm.trans here
    exact ⟨j, a, r, out, place, accepted, included, live,
      (Bool.and_eq_true_iff.mp checked).1, msg⟩
  · have split := (Bool.and_eq_true_iff.mp checked).2
    have bound : (cell r.cur 163).val < 2 ^ 28 :=
      (Range.split_of_row batch.bounds accepted included split live).2
    have field : some (1 + cell r.cur 163) = some 0 := by rw [← first, ← msg]; rfl
    have zero := congrArg Fin.val (Option.some.inj field)
    rw [valAddOne bound] at zero
    exact absurd zero (by simp)

private theorem ordinary_header (sealing : Seal.checkInventory key = true)
    (grouped : GroupedExport.Family.checkInventory key = true)
    (source : Source key params pvs traces events .ordinary a r out) : HeaderAt log params .ordinary r := by
  simp only [GroupedExport.Family.checkInventory, Bool.and_eq_true] at grouped
  obtain ⟨sent, info⟩ := last_state grouped.2 source.member (source.active (by decide))
    (e := ⟨⟨71, GroupedExport.Family.headKey ++ [c 66, c 435, c 406, c 407, c 408] ++
      (Limbs.row 409).exprs ++ (Limbs.row 417).exprs, c 0, 1⟩, 44, 235, 236⟩) rfl
  obtain ⟨origin, rules, ⟨start, given⟩, unchanged, chain⟩ :=
    GroupedExport.chain_of_local GroupedExport.Family.rank GroupedExport.Family.fixed
      GroupedExport.Family.state
      (fun m => GroupedExport.Origin key params events GroupedExport.Family.start m ∧
        ((71, m), (1 : F)) ∈ events)
      (fun m here => (GroupedExport.Family.step batch grouped.1 compress m here).imp (⟨·, here⟩) id) sent
  obtain ⟨_, r1, _, _, eq1⟩ := start
  obtain ⟨j0, a0, r0, out0, place0, accepted0, included0, live0, head0, eq0⟩ :=
    first_row batch grouped.1 given (by rw [← eq1]; rfl)
  obtain ⟨j, place⟩ := source.place
  have row0 : Seal.Row key params pvs traces events Seal.member j0 r0 :=
    Seal.row_of_selected batch sealing (by simp [Seal.rows]) place0 live0
  have own : Seal.Row key params pvs traces events Seal.member j r :=
    Seal.row_of_selected batch sealing (by simp [Seal.rows]) place source.columns.live
  have field (n : Nat) (x y : F) (left : (GroupedExport.Family.fixed origin)[n]? = some x)
      (right : (GroupedExport.Family.fixed ((GroupedExport.Family.headKey ++
        [c 66, c 435, c 406, c 407, c 408] ++ (Limbs.row 409).exprs ++
          (Limbs.row 417).exprs).map (total params r)))[n]? = some y) : x = y := by
    rw [unchanged, right] at left
    exact (Option.some.inj left).symm
  have rank : cell r0.cur 372 = cell r.cur 372 := field 21 _ _ (by rw [← eq0]; rfl) rfl
  have index : cell r0.cur 89 = cell r.cur 89 := field 8 _ _ (by rw [← eq0]; rfl) rfl
  obtain ⟨-, rfl⟩ := Seal.member_unique batch sealing row0 own rank index
  have opening := GroupedExport.head_of_row head0 accepted0 included0 live0 compress
  have first : GroupedExport.Family.state origin = rowDigest r0 544 := by rw [← eq0]; rfl
  have last : GroupedExport.Family.state ((GroupedExport.Family.headKey ++
      [c 66, c 435, c 406, c 407, c 408] ++ (Limbs.row 409).exprs ++
        (Limbs.row 417).exprs).map (total params r0)) = (Provider.ordinary.route.entry params r0).info := info
  rw [first, last] at chain
  exact header_of_head opening rfl rfl chain

/-! ### The empty and the direct rules -/

omit batch in
private theorem empty_header (interfaces : GroupedExport.checkInterfaces key = true)
    (source : Source key params pvs traces events .empty a r out) : HeaderAt log params .empty r := by
  have active := source.active (by decide)
  have at_ := List.all_eq_true.mp (List.all_eq_true.mp interfaces a source.member) Empty.recursorRoute
    (List.mem_filter.mpr ⟨active.listed, beq_iff_eq.mpr active.airId.symm⟩)
  have planned : GroupedExport.Plan.check ⟨70, 34, 37, [k 0, k 0, k 1, k 0, k 0, k 0], 199, 43, 38, 191, 33⟩
      a Empty.recursorRoute = true := at_
  have opening := GroupedExport.head_of_row (Bool.and_eq_true_iff.mp planned).1 active.accepted
    active.included active.live compress
  refine header_of_head opening rfl rfl (rules := []) ?_
  have same : (Provider.empty.route.entry params r).info = rowDigest r (199 + 16) := read_row params r 215
  rw [same]
  exact .done

private theorem direct_header (arrays : Arrays.checkInventory key = true)
    (grouped : GroupedExport.Direct.checkInventory key = true) (headers : checkHeaders key = true)
    (t : Direct.Kind) (source : Source key params pvs traces events (.direct t) a r out) :
    HeaderAt log params (.direct t) r := by
  simp only [GroupedExport.Direct.checkInventory, Bool.and_eq_true] at grouped
  have lookups {a : Air} (member : a ∈ key.circuit.airs) (airId : a.id = 213) := by
    have at_ := List.all_eq_true.mp headers a member
    simpa only [airId, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, List.contains_iff_mem] using at_
  have go (e : GroupedExport.Ending) (ended : GroupedExport.Direct.ending (Provider.direct t).route.air
      (Provider.direct t).route.register = some e) (bus : e.request.bus = 51) (at_ : e.stateAt = 20)
      (flag : F)
      (fields : GroupedExport.Direct.fixed (e.request.message.map (total params r)) =
        [cell r.cur 8, cell r.cur 48, cell r.cur 32, cell r.cur 42, cell r.cur 72,
          total params r (e.request.message.getD 5 (k 0)), total params r (e.request.message.getD 6 (k 0)), flag])
      (own : ((5, [cell r.cur 32, cell r.cur 33, cell r.cur 34, cell r.cur 35, cell r.cur 36, cell r.cur 37,
        cell r.cur 38]), (1 : F)) ∈ events) :
      RecHeader log ((Provider.direct t).route.entry params r).info 0 0 1 (cell r.cur 36) flag := by
    obtain ⟨sent, info⟩ := last_state grouped.2 source.member (source.active (by cases t <;> decide)) ended
    rw [bus] at sent
    obtain ⟨origin, rules, ⟨a0, r0, out0, answer, eq0⟩, unchanged, chain⟩ :=
      GroupedExport.chain_of_local GroupedExport.Direct.rank GroupedExport.Direct.fixed
        GroupedExport.Direct.state (GroupedExport.Origin key params events GroupedExport.Direct.start)
        (GroupedExport.Direct.step batch grouped.1 arrays compress) sent
    have headed := (Bool.and_eq_true_iff.mp answer.checked).1
    have opening := GroupedExport.head_of_row headed answer.accepted answer.included answer.live compress
    rw [fields, ← eq0] at unchanged
    have kept : [cell r0.cur 8, cell r0.cur 9, cell r0.cur 10, cell r0.cur 11, cell r0.cur 12, cell r0.cur 83,
        cell r0.cur 15, cell r0.cur 104] = _ := unchanged
    simp only [List.cons.injEq, and_true] at kept
    obtain ⟨-, -, array, -, -, -, -, isK⟩ := kept
    have live0 : cell r0.cur 5 = 1 := answer.live
    have read := answer.included _ (L.row_emit answer.accepted (lookups answer.member answer.airId).1.1)
    have read : ((5, [cell r0.cur 10, cell r0.cur 98, cell r0.cur 99, cell r0.cur 100, cell r0.cur 101,
        cell r0.cur 102, cell r0.cur 103]), (1 : F)) ∈ events := by
      simpa only [emit, GroupedExport.snocRequest, List.map_cons, List.map_nil, total, live0] using read
    rw [array] at read
    obtain ⟨_, balance, onlyBus⟩ := batch.balance
    have same := Stores.lookup_agree batch.decoded batch.stores batch.evaluation balance onlyBus
      (by decide) read own
    simp only [List.cons.injEq] at same
    have first : GroupedExport.Direct.state origin = rowDigest r0 153 := by rw [← eq0]; rfl
    have last : GroupedExport.Direct.state (e.request.message.map (total params r)) =
        ((Provider.direct t).route.entry params r).info := by rw [← info, at_]; rfl
    rw [first, last] at chain
    have header := header_of_head opening rfl (np := 0) (ni := 0) (motives := 1) (minors := cell r0.cur 101)
      (isK := cell r0.cur 104) (count := cell r0.cur 101) rfl chain
    rw [same.2.2.2.1, isK] at header
    exact header
  have live := source.columns.live
  cases t
  · have own := source.included _ (L.row_emit source.accepted (lookups source.member source.airId).1.2)
    simp only [emit, GroupedExport.snocRequest, List.map_cons, List.map_nil, total,
      show cell r.cur 1 = 1 from live] at own
    exact go _ rfl rfl rfl 0 rfl own
  · have own := source.included _ (L.row_emit source.accepted (lookups source.member source.airId).2)
    simp only [emit, GroupedExport.snocRequest, List.map_cons, List.map_nil, total,
      show cell r.cur 2 = 1 from live] at own
    exact go _ rfl rfl rfl (cell r.cur 207) rfl own

/-! ### Nested recursors -/

omit compress in
/-- The scalars of the block and the table entry of a recursor, as a row that
publishes a nested recursor reads them. -/
private structure Reads (events : List Event) (block family member slot np ni motives minors : F) : Prop where
  scalar : ∃ x2 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 : F, ((222, [block, family, x2, x3, np, x5, x6, x7,
    x8, x9, motives, minors, x12, x13, x14, x15, x16, x17]), (1 : F)) ∈ events
  entry : ∃ x5 x6 x7 x8 x9 : F, ((228, [block, family, member, slot, ni, x5, x6, x7, x8, x9]), (1 : F)) ∈ events

omit compress in
/-- Two rows with the same block and member read the same values. -/
private theorem Reads.agree {block family member slot np ni motives minors slot' np' ni' motives' minors' : F}
    (header : Nested.Header.checkInventory key = true)
    (left : Reads events block family member slot np ni motives minors)
    (right : Reads events block family member slot' np' ni' motives' minors') :
    slot = slot' ∧ np = np' ∧ ni = ni' ∧ motives = motives' ∧ minors = minors' := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, scalar⟩, ⟨_, _, _, _, _, entry⟩⟩ := left
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, scalar'⟩, ⟨_, _, _, _, _, entry'⟩⟩ := right
  obtain ⟨j, g, T, row, rfl, rfl, tables, _⟩ := Nested.Header.tables_of_read batch header scalar
  have same := (Nested.Header.header_read batch header row scalar rfl).trans
    (Nested.Header.header_read batch header row scalar' rfl).symm
  simp only [List.cons.injEq] at same
  obtain ⟨x, at_, rfl, rfl, _⟩ := tables.rec_read batch header row entry
  obtain ⟨y, at', rfl, rfl, _⟩ := tables.rec_read batch header row entry'
  cases Option.some.inj (at_.symm.trans at')
  exact ⟨rfl, same.2.2.2.2.1, rfl, same.2.2.2.2.2.2.2.2.2.2.1, same.2.2.2.2.2.2.2.2.2.2.2.1⟩

omit compress in
private theorem original_reads (nested : Nested.Publication.checkInventory key = true)
    (member : a ∈ key.circuit.airs) (airId : a.id = 242) (accepted : row a params r = some out)
    (included : ∀ e ∈ out, e ∈ events) (on : cell r.cur 52 = 1) :
    Reads events (cell r.cur 67) (cell r.cur 118) (cell r.cur 121) (cell r.cur 184) (cell r.cur 142)
      (cell r.cur 178) (cell r.cur 136) (cell r.cur 139) := by
  have live : Active params events Nested.Publication.publishType r :=
    Nested.Publication.publisher_active batch nested (by simp [Nested.Publication.publishers]) member airId
      accepted included on
  exact ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, live.request (bus := 222)
      (message := [c 67, c 118, c 163, c 157, c 142, c 130, c 127, c 145, c 133, c 151, c 136, c 139, c 148,
        c 154, c 220, c 226, c 124, c 223]) (List.mem_append_left _ (by decide))⟩,
    ⟨_, _, _, _, _, live.request (bus := 228)
      (message := [c 67, c 118, c 121, c 184, c 178, c 208, c 181, c 211, c 166, c 169])
      (List.mem_append_left _ (by decide))⟩⟩

omit compress in
private theorem auxiliary_reads (nested : Nested.Publication.checkInventory key = true)
    (member : a ∈ key.circuit.airs) (airId : a.id = 242) (accepted : row a params r = some out)
    (included : ∀ e ∈ out, e ∈ events) (on : cell r.cur 53 = 1) :
    Reads events (cell r.cur 67) (cell r.cur 107) (cell r.cur 110) (cell r.cur 176) (cell r.cur 131)
      (cell r.cur 167) (cell r.cur 125) (cell r.cur 128) := by
  have live : Active params events Nested.Publication.publishAux r :=
    Nested.Publication.publisher_active batch nested (by simp [Nested.Publication.publishers]) member airId
      accepted included on
  exact ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, live.request (bus := 222)
      (message := [c 67, c 107, c 152, c 146, c 131, c 119, c 116, c 134, c 122, c 140, c 125, c 128, c 137,
        c 143, c 218, c 224, c 113, c 221]) (List.mem_append_left _ (by decide))⟩,
    ⟨_, _, _, _, _, live.request (bus := 228)
      (message := [c 67, c 107, c 110, c 176, c 167, c 203, c 170, c 209, c 155, c 158])
      (List.mem_append_left _ (by decide))⟩⟩

/-- The header of the exported interface has the values that any row with the
coordinates of the provider row reads. -/
private theorem nested_header (nested : Nested.Publication.checkInventory key = true)
    (grouped : GroupedExport.Nested.checkInventory key = true) {route : Route} {e : GroupedExport.Ending}
    (member : a ∈ key.circuit.airs) (active : ActiveRow route a params r out events)
    (ended : GroupedExport.Nested.ending route.air route.register = some e) (bus : e.request.bus = 413)
    (at_ : e.stateAt = 5) {block family index offset slot np ni motives minors : F}
    (fields : GroupedExport.Nested.fixed (e.request.message.map (total params r)) = [block, family, index, offset])
    (reads : Reads events block family index slot np ni motives minors) :
    RecHeader log (route.entry params r).info np ni motives minors 0 := by
  simp only [GroupedExport.Nested.checkInventory, Bool.and_eq_true] at grouped
  obtain ⟨sent, info⟩ := last_state grouped.2 member active ended
  rw [bus] at sent
  obtain ⟨origin, rules, ⟨s, known, a0, r0, out0, answer, eq0⟩, unchanged, chain⟩ :=
    GroupedExport.chain_of_local GroupedExport.Nested.rank GroupedExport.Nested.fixed
      GroupedExport.Nested.state
      (fun m => ∃ s ∈ GroupedExport.Nested.starts, GroupedExport.Origin key params events s.site m)
      (GroupedExport.Nested.step batch grouped.1 compress) sent
  have checked : s.check a0 = true := answer.checked
  simp only [GroupedExport.Nested.Start.check, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨_, headed⟩, tied⟩, _⟩ := checked
  have live : cell r0.cur s.gate = 1 := answer.live
  have opening := GroupedExport.head_of_row headed answer.accepted answer.included live compress
  have first : GroupedExport.Nested.state origin = rowDigest r0 (s.head.state + 16) := by
    rw [← eq0, ← GroupedExport.Nested.tied_digest tied answer.accepted live]
    simp only [GroupedExport.Nested.Start.site, GroupedExport.Nested.Start.provider, List.map_append,
      List.map_cons, List.map_nil, total, rowDigest, Limbs.exprs, List.map_map, Function.comp_def]
    rfl
  have last : GroupedExport.Nested.state (e.request.message.map (total params r)) =
      (route.entry params r).info := by rw [← info, at_]; rfl
  rw [first, last] at chain
  have key0 : s.key r0 = [block, family, index, offset] := by rw [← fields, ← unchanged, ← eq0]; rfl
  simp only [GroupedExport.Nested.Start.key, List.cons.injEq, and_true] at key0
  obtain ⟨h1, h2, h3, -⟩ := key0
  simp only [GroupedExport.Nested.starts, List.mem_cons, List.not_mem_nil, or_false] at known
  have header := Nested.Publication.header_checked nested
  rcases known with rfl | rfl
  · have mine := original_reads batch nested answer.member answer.airId answer.accepted answer.included live
    simp only at h2 h3
    rw [h1, h2, h3] at mine
    obtain ⟨-, rfl, rfl, rfl, rfl⟩ := mine.agree batch header reads
    exact header_of_head opening rfl rfl chain
  · have mine := auxiliary_reads batch nested answer.member answer.airId answer.accepted answer.included live
    simp only at h2 h3
    rw [h1, h2, h3] at mine
    obtain ⟨-, rfl, rfl, rfl, rfl⟩ := mine.agree batch header reads
    exact header_of_head opening rfl rfl chain

/-! ### Every local recursor -/

/-- **Exported headers.** The interface that a local provider row computes has
the parameter, index, motive and minor counts of the row, and its K flag. The
prefix of a RecData message is the sum of the first, third and fourth. -/
theorem header_of_source (checks : Checks key) (headers : checkHeaders key = true)
    (arrays : Arrays.checkInventory key = true) (grouped : GroupedExport.checkInventory key = true)
    {p : Provider} (here : p ≠ .imported) (source : Source key params pvs traces events p a r out) :
    HeaderAt log params p r := by
  simp only [GroupedExport.checkInventory, Bool.and_eq_true] at grouped
  obtain ⟨⟨⟨⟨⟨interfaces, h1⟩, h2⟩, h3⟩, _⟩, _⟩ := grouped
  cases p
  case imported => exact absurd rfl here
  case ordinary => exact ordinary_header batch compress checks.sealing (by assumption) source
  case empty => exact empty_header compress interfaces source
  case positive => exact direct_header batch compress arrays (by assumption) headers .positive source
  case prop => exact direct_header batch compress arrays (by assumption) headers .prop source
  case original =>
    exact nested_header batch compress checks.nested (by assumption) source.member (source.active here)
      (e := ⟨⟨413, [c 67, c 118, c 121, c 181, c 160] ++ (Limbs.row 321).exprs, c 52, 1⟩, 5, 186, 187⟩)
      rfl rfl rfl rfl (original_reads batch checks.nested source.member source.airId source.accepted
        source.included source.columns.live)
  case auxiliary =>
    exact nested_header batch compress checks.nested (by assumption) source.member (source.active here)
      (e := ⟨⟨413, [c 67, c 107, c 110, c 170, c 149] ++ (Limbs.row 303).exprs, c 53, 1⟩, 5, 178, 179⟩)
      rfl rfl rfl rfl (auxiliary_reads batch checks.nested source.member source.airId source.accepted
        source.included source.columns.live)

end Rows

end VLean.K.Family.RecData
