import Proof.K.History.Evidence.RuleImport.Rows
import Proof.K.Nested.Publication.Rows
import Proof.K.Nested.Header

/-! The rules of the interface that a local recursor exports.

The provider row requests the last state of its chain. Each earlier state is
provided by the head of the interface or by a row that absorbs one rule. An
ordinary chain and a nested chain carry the rule count, so the count is the
position. A direct chain carries the array of the constructors seen so far, and
the length of this array is the position. The ordinary and direct messages have
the slot of the recursor. A nested message has the coordinates of the recursor,
and the table of recursors has one slot at these coordinates. -/

set_option autoImplicit false
namespace VLean.K.History.RuleImport
open Swirl J0 Expressions ExportCore GroupedExport
open RecItem (LocalPlan localPlans)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {a : Air} {r : Frame} {out : List Event} {route : Route} {bus : Nat} {occurrence : F}
  {core : Digest} {e : Ending}

/-! ### Ordinary recursors -/

private def familyRow (key : OracleCircuit) (params : Array F) (events : List Event) (m : List F) :
    Nat → Digest → Prop := RuleRow key params events (m.getD 7 0)

private theorem family_step (batch : Batch key params pvs heights traces events)
    (rows : checkInventory key = true) (guard : checkBus 71 Family.sites key = true)
    (compress : UnitCompressLogged log events) (message : List F)
    (sent : ((71, message), (1 : F)) ∈ events) :
    (Origin key params events Family.start message ∧ Family.rank message = 0) ∨
      ∃ prior rule, ((71, prior), (1 : F)) ∈ events ∧ Family.rank prior < Family.rank message ∧
        Family.fixed prior = Family.fixed message ∧ Family.rank message = Family.rank prior + 1 ∧
        (⟨Family.state prior, rule, Family.state message⟩ : Call) ∈ log ∧
        familyRow key params events (Family.fixed message) (Family.rank prior) rule := by
  obtain ⟨s, listed, a, r, out, answer, rfl⟩ := site_of_request batch guard (by decide) sent
  simp only [Family.sites, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl
  · exact .inl ⟨⟨a, r, out, answer, rfl⟩, rfl⟩
  right
  have inv : (stepRegisters a Family.request 1 489 548 556 &&
      Range.splitMatches a (c 1) (c 163) (c 164) (c 165)) = true := answer.checked
  obtain ⟨registers, split⟩ := Bool.and_eq_true_iff.mp inv
  have live : cell r.cur 1 = 1 := answer.live
  obtain ⟨earlier, call⟩ := step_of_row registers answer.accepted answer.included live compress
  have bound : (cell r.cur 163).val < 2 ^ 28 :=
    (Range.split_of_row batch.bounds answer.accepted answer.included split live).2
  have next : Family.rank (Family.next.provider.message.map (total params r)) =
      Family.rank (Family.request.message.map (total params r)) + 1 := by
    change (1 + cell r.cur 163).val = (cell r.cur 163).val + 1
    exact valAddOne bound
  have listed : localPlans[0]'(by decide) ∈ localPlans := List.getElem_mem _
  exact ⟨_, rowDigest r 548, earlier, by omega, rfl, next, call,
    _, a, r, out, listed, answer.member, answer.airId, answer.accepted, answer.included, live,
    plan_checked rows listed answer.member answer.airId, rfl, rfl, rfl⟩

/-- Every rule of an exported ordinary recursor has its row in the batch. -/
theorem family_ruled (batch : Batch key params pvs heights traces events)
    (rows : checkInventory key = true) (inv : Family.checkInventory key = true)
    (compress : UnitCompressLogged log events) (member : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (ended : Family.ending route.air route.register = some e) :
    Ruled log (route.entry params r).info (RuleRow key params events (cell r.cur route.occurrence)) := by
  simp only [Family.checkInventory, Bool.and_eq_true] at inv
  obtain ⟨checked, field⟩ := ending_of_provider inv.2 member provider ended
  simp only [Family.keyed, Bool.and_eq_true, beq_iff_eq] at field
  obtain ⟨sent, info⟩ := Ending.sent checked provider
  rw [field.1] at sent
  obtain ⟨origin, rules, ⟨a0, r0, out0, answer, eq0⟩, -, chain, -, own⟩ :=
    walk Family.rank Family.rank Family.fixed Family.state (Origin key params events Family.start)
      (familyRow key params events) (family_step batch rows inv.1 compress) sent
  have headed := (Bool.and_eq_true_iff.mp
    (show (Family.head.head a0 0 && _) = true from answer.checked)).1
  have right : (Family.fixed (e.request.message.map (total params r))).getD 7 0 =
      cell r.cur route.occurrence := by
    simp only [Family.fixed, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_map, field.2]
    rfl
  have first : Family.state origin = rowDigest r0 544 := by rw [← eq0]; rfl
  have last : Family.state (e.request.message.map (total params r)) = (route.entry params r).info := by
    rw [← info]
    have at44 : e.stateAt = 44 := by
      unfold Family.ending at ended
      split at ended <;> first | contradiction | (cases ended; rfl)
    rw [at44]
    rfl
  rw [first, last] at chain
  simp only [familyRow, right] at own
  exact ruled_of_head (head_of_row headed answer.accepted answer.included answer.live compress) chain own

/-! ### Direct recursors -/

private def directRow (key : OracleCircuit) (params : Array F) (events : List Event) (m : List F) :
    Nat → Digest → Prop := RuleRow key params events (m.getD 1 0)

private noncomputable def directPos (traces : List (Option Trace)) (m : List F) : Nat :=
  (Arrays.Kind.expr.read traces (m.getD 8 0)).length

private theorem snoc_length {gate id first prior : Nat} (batch : Batch key params pvs heights traces events)
    (arrays : Arrays.checkInventory key = true) (checked : checkSnoc a gate id first prior = true)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur gate = 1) :
    (Arrays.Kind.expr.read traces (cell r.cur id)).length =
      (Arrays.Kind.expr.read traces (cell r.cur prior)).length + 1 := by
  simp only [checkSnoc, Bool.and_eq_true, List.contains_iff_mem] at checked
  obtain ⟨⟨asked, tag⟩, link⟩ := checked
  have one := L.row_zero accepted tag
  have same := L.row_zero accepted link
  simp only [total, live, Fin.one_mul] at one same
  have sent := included _ (L.row_emit accepted asked)
  simp only [emit, snocRequest, List.map_cons, List.map_nil, total, live] at sent
  have view := Arrays.view (b := .expr) batch arrays sent
  rcases view.cases with ⟨off, _⟩ | ⟨_, _, entries⟩
  · have : cell r.cur first = 1 := by grind
    rw [this] at off
    exact absurd off (by decide)
  · have : cell r.cur (first + 1) = cell r.cur prior := by grind
    rw [entries, this]
    simp

private theorem direct_step (batch : Batch key params pvs heights traces events)
    (rows : checkInventory key = true) (guard : checkBus 51 Direct.sites key = true)
    (arrays : Arrays.checkInventory key = true)
    (compress : UnitCompressLogged log events) (message : List F)
    (sent : ((51, message), (1 : F)) ∈ events) :
    (Origin key params events Direct.start message ∧ directPos traces message = 0) ∨
      ∃ prior rule, ((51, prior), (1 : F)) ∈ events ∧ Direct.rank prior < Direct.rank message ∧
        Direct.fixed prior = Direct.fixed message ∧ directPos traces message = directPos traces prior + 1 ∧
        (⟨Direct.state prior, rule, Direct.state message⟩ : Call) ∈ log ∧
        directRow key params events (Direct.fixed message) (directPos traces prior) rule := by
  obtain ⟨s, listed, a, r, out, answer, rfl⟩ := site_of_request batch guard (by decide) sent
  rcases List.mem_cons.mp listed with rfl | later
  · refine .inl ⟨⟨a, r, out, answer, rfl⟩, ?_⟩
    have live : cell r.cur 5 = 1 := answer.live
    obtain ⟨asked, zero⟩ := empty_checked rows answer.member answer.airId
    have off := L.row_zero answer.accepted zero
    simp only [total, live, Fin.one_mul] at off
    have request := answer.included _ (L.row_emit answer.accepted asked)
    simp only [emit, snocRequest, List.map_cons, List.map_nil, total, live] at request
    have view := Arrays.view (b := .expr) batch arrays request
    change (Arrays.Kind.expr.read traces (cell r.cur 13)).length = 0
    rcases view.cases with ⟨_, empty⟩ | ⟨on, _⟩
    · rw [empty]
      rfl
    · rw [off] at on
      exact absurd on (by decide)
  obtain ⟨shape, known, rfl⟩ := List.mem_map.mp later
  right
  have inv : shape.check a = true := answer.checked
  simp only [Direct.Shape.check, Bool.and_eq_true] at inv
  obtain ⟨⟨_, registers⟩, snoc⟩ := inv
  have live : cell r.cur shape.gate = 1 := answer.live
  obtain ⟨earlier, call⟩ := step_of_row registers answer.accepted answer.included live compress
  have lt := snoc_lt batch arrays snoc answer.accepted answer.included live
  have next := snoc_length batch arrays snoc answer.accepted answer.included live
  have done (i : Nat) (inside : i < localPlans.length) (air : localPlans[i].air = 214)
      (gate : localPlans[i].gate = shape.gate) (recursor : localPlans[i].recursor = 5)
      (digest : localPlans[i].digest = shape.rule) (request : localPlans[i].request = shape.request)
      (prior : shape.request.message[8]? = some (c 9)) :
      RuleRow key params events (cell r.cur 5)
        (Arrays.Kind.expr.read traces (cell r.cur 9)).length (rowDigest r shape.rule) := by
    have among := List.getElem_mem inside
    have airId : a.id = localPlans[i].air := answer.airId.trans air.symm
    have checked := plan_checked rows among answer.member airId
    have on : cell r.cur localPlans[i].gate = 1 := gate ▸ live
    have position := localPlans[i].chain_position batch arrays checked answer.accepted answer.included on
    rw [RecItem.ChainPosition, ite_eq_left air, request, List.getElem?_map, prior] at position
    obtain ⟨_, same, length⟩ := position
    cases same
    exact ⟨_, a, r, out, among, answer.member, airId, answer.accepted, answer.included, on, checked,
      by rw [recursor], length, by rw [digest]⟩
  simp only [Direct.shapes, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl
  · exact ⟨_, _, earlier, lt, rfl, next, call, done 1 (by decide) rfl rfl rfl rfl rfl rfl⟩
  · exact ⟨_, _, earlier, lt, rfl, next, call, done 2 (by decide) rfl rfl rfl rfl rfl rfl⟩
  · exact ⟨_, _, earlier, lt, rfl, next, call, done 3 (by decide) rfl rfl rfl rfl rfl rfl⟩

/-- Every rule of an exported direct recursor has its row in the batch. -/
theorem direct_ruled (batch : Batch key params pvs heights traces events)
    (rows : checkInventory key = true) (inv : Direct.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true)
    (compress : UnitCompressLogged log events) (member : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (ended : Direct.ending route.air route.register = some e) :
    Ruled log (route.entry params r).info (RuleRow key params events (cell r.cur route.occurrence)) := by
  simp only [Direct.checkInventory, Bool.and_eq_true] at inv
  obtain ⟨checked, field⟩ := ending_of_provider inv.2 member provider ended
  simp only [Direct.keyed, Bool.and_eq_true, beq_iff_eq] at field
  obtain ⟨sent, info⟩ := Ending.sent checked provider
  rw [field.1] at sent
  obtain ⟨origin, rules, ⟨a0, r0, out0, answer, eq0⟩, -, chain, -, own⟩ :=
    walk Direct.rank (directPos traces) Direct.fixed Direct.state (Origin key params events Direct.start)
      (directRow key params events) (direct_step batch rows inv.1 arrays compress) sent
  have headed := (Bool.and_eq_true_iff.mp
    (show (Direct.head.head a0 5 && _) = true from answer.checked)).1
  have right : (Direct.fixed (e.request.message.map (total params r))).getD 1 0 =
      cell r.cur route.occurrence := by
    simp only [Direct.fixed, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_map, field.2]
    rfl
  have first : Direct.state origin = rowDigest r0 153 := by rw [← eq0]; rfl
  have last : Direct.state (e.request.message.map (total params r)) = (route.entry params r).info := by
    rw [← info]
    have at20 : e.stateAt = 20 := by
      unfold Direct.ending at ended
      split at ended <;> first | contradiction | (cases ended; rfl)
    rw [at20]
    rfl
  rw [first, last] at chain
  simp only [directRow, right] at own
  exact ruled_of_head (head_of_row headed answer.accepted answer.included answer.live compress) chain own

/-! ### Nested recursors -/

/-- The recursor table has the slot at the block, first member and member index. -/
private def SlotAt (events : List Event) (block family member slot : F) : Prop :=
  ∃ x4 x5 x6 x7 x8 x9 : F, ((228, [block, family, member, slot, x4, x5, x6, x7, x8, x9]), (1 : F)) ∈ events

/-- The recursor table has one slot at these coordinates. -/
private theorem SlotAt.unique (batch : Batch key params pvs heights traces events)
    (header : Nested.Header.checkInventory key = true) {block family member slot slot' : F} {rest : List F}
    (scalar : ((222, block :: family :: rest), (1 : F)) ∈ events)
    (left : SlotAt events block family member slot) (right : SlotAt events block family member slot') :
    slot = slot' := by
  obtain ⟨_, _, _, _, _, _, left⟩ := left
  obtain ⟨_, _, _, _, _, _, right⟩ := right
  obtain ⟨j, g, T, row, rfl, rfl, tables, _⟩ := Nested.Header.tables_of_read batch header scalar
  obtain ⟨x, at_, rfl, _⟩ := tables.rec_read batch header row left
  obtain ⟨y, at', rfl, _⟩ := tables.rec_read batch header row right
  cases Option.some.inj (at_.symm.trans at')
  rfl

private def nestedRow (key : OracleCircuit) (params : Array F) (events : List Event) (m : List F)
    (i : Nat) (rule : Digest) : Prop :=
  ∃ slot, SlotAt events (m.getD 0 0) (m.getD 1 0) (m.getD 2 0) slot ∧ RuleRow key params events slot i rule

private theorem nested_step (batch : Batch key params pvs heights traces events)
    (rows : checkInventory key = true) (guard : checkBus 413 GroupedExport.Nested.sites key = true)
    (nested : Nested.Publication.checkInventory key = true)
    (compress : UnitCompressLogged log events) (message : List F)
    (sent : ((413, message), (1 : F)) ∈ events) :
    ((∃ s ∈ GroupedExport.Nested.starts, Origin key params events s.site message) ∧
        GroupedExport.Nested.rank message = 0) ∨
      ∃ prior rule, ((413, prior), (1 : F)) ∈ events ∧
        GroupedExport.Nested.rank prior < GroupedExport.Nested.rank message ∧
        GroupedExport.Nested.fixed prior = GroupedExport.Nested.fixed message ∧
        GroupedExport.Nested.rank message = GroupedExport.Nested.rank prior + 1 ∧
        (⟨GroupedExport.Nested.state prior, rule, GroupedExport.Nested.state message⟩ : Call) ∈ log ∧
        nestedRow key params events (GroupedExport.Nested.fixed message)
          (GroupedExport.Nested.rank prior) rule := by
  obtain ⟨s, listed, a, r, out, answer, rfl⟩ := site_of_request batch guard (by decide) sent
  rcases List.mem_append.mp listed with first | later
  · obtain ⟨st, known, rfl⟩ := List.mem_map.mp first
    exact .inl ⟨⟨st, known, a, r, out, answer, rfl⟩, rfl⟩
  obtain ⟨shape, known, rfl⟩ := List.mem_map.mp later
  right
  have inv : shape.check a = true := answer.checked
  simp only [GroupedExport.Nested.Shape.check, Bool.and_eq_true] at inv
  obtain ⟨⟨registers, tied⟩, split⟩ := inv
  have live : cell r.cur shape.gate = 1 := answer.live
  obtain ⟨earlier, call⟩ := step_of_row registers answer.accepted answer.included live compress
  have bound : (cell r.cur shape.index).val < 2 ^ 28 :=
    (Range.split_of_row batch.bounds answer.accepted answer.included split live).2
  have next : (1 + cell r.cur shape.index).val = (cell r.cur shape.index).val + 1 := valAddOne bound
  rw [← GroupedExport.Nested.tied_digest tied answer.accepted live] at call
  have less : (cell r.cur shape.index).val < (1 + cell r.cur shape.index).val := by omega
  have own (i : Nat) (inside : i < localPlans.length) (air : localPlans[i].air = 242)
      (gate : localPlans[i].gate = shape.gate) (index : localPlans[i].index = c shape.index)
      (digest : localPlans[i].digest = shape.rule) :
      RuleRow key params events (cell r.cur localPlans[i].recursor) (cell r.cur shape.index).val
        (rowDigest r shape.rule) := by
    have among := List.getElem_mem inside
    have airId : a.id = localPlans[i].air := answer.airId.trans air.symm
    exact ⟨_, a, r, out, among, answer.member, airId, answer.accepted, answer.included, gate ▸ live,
      plan_checked rows among answer.member airId, rfl, by rw [index]; rfl, by rw [digest]⟩
  simp only [GroupedExport.Nested.shapes, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl
  · have active := Nested.Publication.publisher_active (m := Nested.Publication.publishCtor) batch nested
      (by simp [Nested.Publication.publishers]) answer.member answer.airId answer.accepted answer.included live
    have entry := active.request (bus := 228)
      (message := [c 67, c 116, c 128, c 200, c 194, c 224, c 197, c 227, c 182, c 185])
      (List.mem_append_left _ (by decide))
    exact ⟨_, _, earlier, less, rfl, next, call, _, ⟨_, _, _, _, _, _, entry⟩,
      own 4 (by decide) rfl rfl rfl rfl⟩
  · have active := Nested.Publication.publisher_active (m := Nested.Publication.publishRule) batch nested
      (by simp [Nested.Publication.publishers]) answer.member answer.airId answer.accepted answer.included live
    have entry := active.request (bus := 228)
      (message := [c 67, c 98, c 110, c 179, c 173, c 203, c 176, c 206, c 161, c 164]) (by decide)
    exact ⟨_, _, earlier, less, rfl, next, call, _, ⟨_, _, _, _, _, _, entry⟩,
      own 5 (by decide) rfl rfl rfl rfl⟩

/-- The provider row of a nested recursor reads its own slot at the coordinates
of its chain, and the scalars of its block. -/
private theorem provider_slot (batch : Batch key params pvs heights traces events)
    (nested : Nested.Publication.checkInventory key = true) (member : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (ended : GroupedExport.Nested.ending route.air route.register = some e) :
    let m := GroupedExport.Nested.fixed (e.request.message.map (total params r))
    SlotAt events (m.getD 0 0) (m.getD 1 0) (m.getD 2 0) (cell r.cur route.occurrence) ∧
      ∃ rest, ((222, m.getD 0 0 :: m.getD 1 0 :: rest), (1 : F)) ∈ events := by
  have cases_ : (route.air = 242 ∧ route.gateCol = 52 ∧ route.occurrence = 184 ∧
      e.request.message = [c 67, c 118, c 121, c 181, c 160] ++ (Limbs.row 321).exprs) ∨
      (route.air = 242 ∧ route.gateCol = 53 ∧ route.occurrence = 176 ∧
        e.request.message = [c 67, c 107, c 110, c 170, c 149] ++ (Limbs.row 303).exprs) := by
    have all : routes.all (fun route => match GroupedExport.Nested.ending route.air route.register with
        | none => true
        | some e => decide ((route.air = 242 ∧ route.gateCol = 52 ∧ route.occurrence = 184 ∧
            e.request.message = [c 67, c 118, c 121, c 181, c 160] ++ (Limbs.row 321).exprs) ∨
          (route.air = 242 ∧ route.gateCol = 53 ∧ route.occurrence = 176 ∧
            e.request.message = [c 67, c 107, c 110, c 170, c 149] ++ (Limbs.row 303).exprs))) = true := by
      decide
    have own := List.all_eq_true.mp all route provider.listed
    simpa only [ended, decide_eq_true_eq] using own
  have live := provider.live
  rcases cases_ with ⟨air, gate, slot, message⟩ | ⟨air, gate, slot, message⟩ <;>
    rw [gate] at live <;> rw [slot, message]
  · have active := Nested.Publication.publisher_active (m := Nested.Publication.publishType) batch nested
      (by simp [Nested.Publication.publishers]) member (provider.airId.trans air) provider.accepted
      provider.included live
    exact ⟨⟨_, _, _, _, _, _, active.request (bus := 228)
        (message := [c 67, c 118, c 121, c 184, c 178, c 208, c 181, c 211, c 166, c 169])
        (List.mem_append_left _ (by decide))⟩,
      _, active.request (bus := 222)
        (message := [c 67, c 118, c 163, c 157, c 142, c 130, c 127, c 145, c 133, c 151, c 136, c 139, c 148,
          c 154, c 220, c 226, c 124, c 223]) (List.mem_append_left _ (by decide))⟩
  · have active := Nested.Publication.publisher_active (m := Nested.Publication.publishAux) batch nested
      (by simp [Nested.Publication.publishers]) member (provider.airId.trans air) provider.accepted
      provider.included live
    exact ⟨⟨_, _, _, _, _, _, active.request (bus := 228)
        (message := [c 67, c 107, c 110, c 176, c 167, c 203, c 170, c 209, c 155, c 158])
        (List.mem_append_left _ (by decide))⟩,
      _, active.request (bus := 222)
        (message := [c 67, c 107, c 152, c 146, c 131, c 119, c 116, c 134, c 122, c 140, c 125, c 128, c 137,
          c 143, c 218, c 224, c 113, c 221]) (List.mem_append_left _ (by decide))⟩

/-- Every rule of an exported nested recursor has its row in the batch. -/
theorem nested_ruled (batch : Batch key params pvs heights traces events)
    (rows : checkInventory key = true) (inv : GroupedExport.Nested.checkInventory key = true)
    (nested : Nested.Publication.checkInventory key = true)
    (compress : UnitCompressLogged log events) (member : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (ended : GroupedExport.Nested.ending route.air route.register = some e) :
    Ruled log (route.entry params r).info (RuleRow key params events (cell r.cur route.occurrence)) := by
  simp only [GroupedExport.Nested.checkInventory, Bool.and_eq_true] at inv
  obtain ⟨checked, onBus⟩ := ending_of_provider inv.2 member provider ended
  obtain ⟨sent, info⟩ := Ending.sent checked provider
  rw [beq_iff_eq.mp onBus] at sent
  obtain ⟨origin, rules, ⟨s, _, a0, r0, out0, answer, eq0⟩, -, chain, -, own⟩ :=
    walk GroupedExport.Nested.rank GroupedExport.Nested.rank GroupedExport.Nested.fixed
      GroupedExport.Nested.state
      (fun m => ∃ s ∈ GroupedExport.Nested.starts, Origin key params events s.site m)
      (nestedRow key params events) (nested_step batch rows inv.1 nested compress) sent
  have checked0 : s.check a0 = true := answer.checked
  simp only [GroupedExport.Nested.Start.check, Bool.and_eq_true] at checked0
  obtain ⟨⟨⟨_, headed⟩, tied⟩, _⟩ := checked0
  have live : cell r0.cur s.gate = 1 := answer.live
  have first : GroupedExport.Nested.state origin = rowDigest r0 (s.head.state + 16) := by
    rw [← eq0, ← GroupedExport.Nested.tied_digest tied answer.accepted live]
    simp only [GroupedExport.Nested.Start.site, GroupedExport.Nested.Start.provider, List.map_append,
      List.map_cons, List.map_nil, total, rowDigest, Limbs.exprs, List.map_map, Function.comp_def]
    rfl
  have last : GroupedExport.Nested.state (e.request.message.map (total params r)) =
      (route.entry params r).info := by
    rw [← info]
    have at5 : e.stateAt = 5 := by
      unfold GroupedExport.Nested.ending at ended
      split at ended <;> first | contradiction | (cases ended; rfl)
    rw [at5]
    rfl
  rw [first, last] at chain
  obtain ⟨mine, _, scalar⟩ := provider_slot batch nested member provider ended
  refine ruled_of_head (head_of_row headed answer.accepted answer.included live compress) chain ?_
  intro i rule at_
  obtain ⟨slot, entry, row⟩ := own i rule at_
  rwa [SlotAt.unique batch (Nested.Publication.header_checked nested) scalar entry mine] at row

end VLean.K.History.RuleImport
