import Proof.K.Slot.FamilyIds.Fold

/-! The member that a row publishes is in the interface root of its rank,
under its own coordinates, with an interface that has the universe count and
the name of the slot.

The row provides the fields of the member once, so an interface row reads
them. That row reads the slot and provides the interface once, so the fold
absorbs it. The rules of a recursor follow its name and type. -/

set_option autoImplicit false
namespace VLean.K.Slot.FamilyIds
open Swirl J0 Expressions ExportCore
open LevelNorm (Member need)
open Judgment.Normal (Active)
open Nested.Publication (digest_total opened)
open Family.Seal (Row)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {r : Frame}

/-- The interface has this name after its header. -/
def Named (log : Log) (info name : Digest) : Prop :=
  ∃ header rest, Absorb log zero (header :: name :: rest) info

theorem Named.eq (good : ¬Bad log) {info name name' : Digest} (h : Named log info name)
    (h' : Named log info name') : name = name' := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨_, _, h'⟩ := h'
  have eq := (blocks_of_absorb good h).symm.trans (blocks_of_absorb good h')
  exact (List.cons.inj (List.cons.inj eq).2).1

theorem Named.snoc {info next rule name : Digest} (h : Named log info name)
    (call : (⟨info, rule, next⟩ : Call) ∈ log) : Named log next name := by
  obtain ⟨header, rest, h⟩ := h
  exact ⟨header, rest ++ [rule], Literals.absorb_snoc h call⟩

/-- The interface has this universe count in its header, and this name after
the header. -/
def Signed (log : Log) (info : Digest) (universes : F) (name : Digest) : Prop :=
  ∃ (tag : F) (fields : List F) (rest : List Digest),
    Absorb log zero ((tag :: universes :: fields) :: name :: rest) info

theorem Signed.named {info name : Digest} {u : F} (h : Signed log info u name) : Named log info name := by
  obtain ⟨_, _, _, h⟩ := h
  exact ⟨_, _, h⟩

theorem Signed.eq (good : ¬Bad log) {info name name' : Digest} {u u' : F} (h : Signed log info u name)
    (h' : Signed log info u' name') : u = u' ∧ name = name' := by
  refine ⟨?_, h.named.eq good h'.named⟩
  obtain ⟨_, _, _, h⟩ := h
  obtain ⟨_, _, _, h'⟩ := h'
  have eq := (blocks_of_absorb good h).symm.trans (blocks_of_absorb good h')
  exact (List.cons.inj (List.cons.inj (List.cons.inj eq).1).2).1

theorem Signed.snoc {info next rule name : Digest} {u : F} (h : Signed log info u name)
    (call : (⟨info, rule, next⟩ : Call) ∈ log) : Signed log next u name := by
  obtain ⟨tag, fields, rest, h⟩ := h
  exact ⟨tag, fields, rest ++ [rule], Literals.absorb_snoc h call⟩

/-- The name in the record of a slot. -/
def HasName (events : List Event) (id : F) (name : Digest) : Prop :=
  ∃ fields, ((7, id :: fields), (1 : F)) ∈ events ∧ (fields.drop 7).take 8 = name

theorem HasName.eq (batch : Batch key params pvs heights traces events) {id : F}
    {name name' : Digest} (h : HasName events id name) (h' : HasName events id name') :
    name = name' := by
  obtain ⟨_, sent, rfl⟩ := h
  obtain ⟨_, sent', rfl⟩ := h'
  obtain ⟨_, balance, ext⟩ := batch.balance
  rw [Stores.lookup_agree batch.decoded batch.stores batch.evaluation balance ext
    (by decide) sent sent']

/-- The universe count and the name in the record of a slot. -/
def HasRecord (events : List Event) (id universes : F) (name : Digest) : Prop :=
  ∃ kind fields, ((7, id :: kind :: universes :: fields), (1 : F)) ∈ events ∧ (fields.drop 5).take 8 = name

theorem HasRecord.hasName {id u : F} {name : Digest} (h : HasRecord events id u name) :
    HasName events id name := by
  obtain ⟨_, _, sent, eq⟩ := h
  exact ⟨_, sent, eq⟩

theorem HasRecord.eq (batch : Batch key params pvs heights traces events) {id u u' : F}
    {name name' : Digest} (h : HasRecord events id u name) (h' : HasRecord events id u' name') :
    u = u' ∧ name = name' := by
  refine ⟨?_, h.hasName.eq batch h'.hasName⟩
  obtain ⟨_, _, sent, _⟩ := h
  obtain ⟨_, _, sent', _⟩ := h'
  obtain ⟨_, balance, ext⟩ := batch.balance
  have same := Stores.lookup_agree batch.decoded batch.stores batch.evaluation balance ext
    (by decide) sent sent'
  exact (List.cons.inj (List.cons.inj same).2).1

/-- Every record of a slot has a universe count. -/
theorem HasName.record (batch : Batch key params pvs heights traces events) {id : F} {name : Digest}
    (h : HasName events id name) : ∃ u, HasRecord events id u name := by
  obtain ⟨fields, sent, eq⟩ := h
  obtain ⟨_, balance, ext⟩ := batch.balance
  obtain ⟨s, t, j, bus, found⟩ := Stores.lookup_of_evaluate batch.decoded batch.stores
    batch.evaluation balance ext (by decide : 7 ∈ Stores.storeBuses) sent
  have slot : s = .slot := by cases s <;> simp [Stores.Store.bus] at bus ⊢
  subst s
  have shape : ∃ kind u rest, fields = kind :: u :: rest :=
    ⟨_, _, _, found.fieldsEq⟩
  obtain ⟨kind, u, rest, rfl⟩ := shape
  exact ⟨u, kind, rest, sent, eq⟩

theorem kind_record {x : Kind} (h : Active params events x.rule r) :
    HasRecord events (cell r.cur 2) (cell r.cur 4) (rowDigest r 10) := by
  refine ⟨cell r.cur 3, L.cols r.cur 5 21, ?_, ?_⟩
  · exact h.record (bus := 7) (start := 2) (width := 24) (by
      refine List.mem_append_left _ (List.mem_cons_of_mem _ ?_)
      simp [Kind.reads, Kind.rule, FamilyIds.rule])
  · rfl

theorem kind_name {x : Kind} (h : Active params events x.rule r) :
    HasName events (cell r.cur 2) (rowDigest r 10) := (kind_record h).hasName

/-- The interface row absorbs the universe count and the name of its slot. -/
theorem kind_signed {x : Kind} (listed : x ∈ kinds) (compress : UnitCompressLogged log events)
    (h : Active params events x.rule r) :
    Signed log (rowDigest r (x.state + 16)) (cell r.cur 4) (rowDigest r 10) := by
  simp only [kinds, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact ⟨_, _, [_], .step (opened h (state := 40) compress
      (fields := [k 68, c 4, c 28, c 29, c 30, c 31, k 0, k 0]) rfl (by decide))
      (.step (absorbed h (left := 40) (right := 10) (next := 48) compress (by decide))
      (.step (absorbed h (left := 48) (right := 32) (next := 56) compress (by decide)) .done))⟩
  · exact ⟨_, _, [_], .step (opened h (state := 38) compress
      (fields := [k 69, c 4, c 28, c 29, k 0, k 0, k 0, k 0]) rfl (by decide))
      (.step (absorbed h (left := 38) (right := 10) (next := 46) compress (by decide))
      (.step (absorbed h (left := 46) (right := 30) (next := 54) compress (by decide)) .done))⟩
  · exact ⟨_, _, [_], .step (opened h (state := 42) compress
      (fields := [k 70, c 4, c 28, c 29, c 30, c 31, c 32, c 33]) rfl (by decide))
      (.step (absorbed h (left := 42) (right := 10) (next := 50) compress (by decide))
      (.step (absorbed h (left := 50) (right := 34) (next := 58) compress (by decide)) .done))⟩

/-- The interface row absorbs the name of its slot. -/
theorem kind_head {x : Kind} (listed : x ∈ kinds) (compress : UnitCompressLogged log events)
    (h : Active params events x.rule r) :
    Named log (rowDigest r (x.state + 16)) (rowDigest r 10) := (kind_signed listed compress h).named

/-- Every state of a recursor's interface has the universe count and the name
of its slot. The key of the chain has the identifier of the slot, so all its
states belong to one record. -/
theorem rules_signed (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (compress : UnitCompressLogged log events)
    {q id n u : F} {state name : Digest} (record : HasRecord events id u name)
    (sent : ((135, [q, id, n] ++ state), (1 : F)) ∈ events) : Signed log state u name := by
  generalize size : n.val = m
  induction m using Nat.strong_induction_on generalizing n state with
  | ind m ih =>
  obtain ⟨p, listed, flow, r, uses⟩ :=
    provider_of_request batch (bus_checked checked (bus := 135) (ports := folded) (by simp [buses]))
      (by decide) sent
  obtain ⟨_, row⟩ := uses.row
  have text := uses.message
  simp only [folded, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl
  · have h : Active params events recursor.rule r := row.active
    simp only [once, rulesGive, List.map_cons, total, digest_total,
      List.cons_append, List.nil_append, List.cons.injEq] at text
    obtain ⟨rfl, rfl, rfl, rfl⟩ := text
    obtain ⟨rfl, rfl⟩ := record.eq batch (kind_record h)
    exact kind_signed (x := recursor) (by simp [kinds]) compress h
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

/-- Every state of a recursor's interface has the name of its slot. -/
theorem rules_named (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (compress : UnitCompressLogged log events)
    {q id n : F} {state name : Digest} (named : HasName events id name)
    (sent : ((135, [q, id, n] ++ state), (1 : F)) ∈ events) : Named log state name := by
  obtain ⟨_, record⟩ := named.record batch
  exact (rules_signed batch checked compress record sent).named

/-- The interface that a member row provides has the universe count and the
name of its slot. -/
theorem kind_output_signed {x : Kind} (listed : x ∈ kinds)
    (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (compress : UnitCompressLogged log events)
    (h : Active params events x.rule r) :
    Signed log (rowDigest r x.output) (cell r.cur 4) (rowDigest r 10) := by
  by_cases role : x.role = 2
  · have eq : x = recursor := by
      simp only [kinds, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl <;> first | rfl | exact absurd role (by decide)
    subst eq
    have request := h.request (bus := 135) (message := rulesTake) (by decide)
    simp only [rulesTake, List.map_append, List.map_cons, List.map_nil, total, digest_total] at request
    exact rules_signed batch checked compress (kind_record h) request
  · rw [Kind.output, ite_eq_right role]
    exact kind_signed listed compress h

/-- The interface that a member row provides names its slot. -/
theorem kind_output {x : Kind} (listed : x ∈ kinds)
    (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (compress : UnitCompressLogged log events)
    (h : Active params events x.rule r) : Named log (rowDigest r x.output) (rowDigest r 10) :=
  (kind_output_signed listed batch checked compress h).named

/-- A member that is provided at a rank is in the root of this rank, with the
universe count and the name of its slot. -/
theorem member_signed (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (get : Arrays.checkGet key = true)
    (compress : UnitCompressLogged log events) {q id u : F} {at_ : Coords} {fields : List F}
    {name : Digest} (record : HasRecord events id u name)
    (sent : ((133, [q, id, at_.1, at_.2.1, at_.2.2] ++ fields), (-1 : F)) ∈ events) :
    ∃ j r, Row key params pvs traces events root j r ∧ cell r.cur 1 = q ∧
      ∃ last items, Fold log (cell r.cur 2) (cell r.cur 2) last (rowDigest r 18) items ∧
        ∃ x ∈ items, x.coords = at_ ∧ Signed log x.info u name := by
  obtain ⟨p, listed, flow, r, uses⟩ :=
    consumer_of_provided batch (bus_checked checked (bus := 133) (ports := FamilyIds.fields)
      (by simp [buses])) (by decide) (by decide) sent
  rcases List.mem_append.mp listed with listed | listed
  swap
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp listed
    exact nomatch flow
  obtain ⟨x, among, rfl⟩ := List.mem_map.mp listed
  obtain ⟨_, row⟩ := uses.row
  have h : Active params events x.rule r := row.active
  have text := uses.message
  simp only [take, Kind.coordinates, List.map_cons, total,
    List.cons_append, List.nil_append, List.cons.injEq] at text
  obtain ⟨rfl, rfl, role, index, ordinal, _⟩ := text
  obtain ⟨rfl, rfl⟩ := record.eq batch (kind_record h)
  have info := kind_output_signed among batch checked compress h
  have give := given h rfl (bus := 137) (message := x.give) (by
    exact List.mem_append_left _ List.mem_cons_self)
  obtain ⟨p, listed, flow, s, uses⟩ :=
    consumer_of_provided batch (bus_checked checked (bus := 137) (ports := items) (by simp [buses]))
      (by decide) (by decide) give
  rw [items, List.mem_cons] at listed
  rcases listed with rfl | listed
  swap
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp listed
    exact nomatch flow
  obtain ⟨_, row⟩ := uses.row
  have g : Active params events step s := row.active
  have text := uses.message
  simp only [take, Kind.give, List.map_cons, total, digest_total,
    List.cons_append, List.nil_append, List.cons.injEq] at text
  obtain ⟨rank, role', index', ordinal', digest⟩ := text
  have request := g.request (bus := 138) (message := stepTake) (by decide)
  rw [(step_message s params).1] at request
  obtain ⟨prior, fold⟩ := fold_of_request batch checked get compress request
  have next := given g rfl (bus := 138) (message := stepGive) (by decide)
  rw [(step_message s params).2] at next
  obtain ⟨j, t, root, eq, last, more, whole⟩ :=
    reach batch checked get compress next (fold.step batch checked get compress g)
  refine ⟨j, t, root, eq.trans rank, last, _, whole, stepItem s, by simp, ?_, ?_⟩
  · exact Prod.ext (role'.trans role) (Prod.ext (index'.trans index) (ordinal'.trans ordinal))
  · show Signed log (rowDigest s 45) _ _
    rw [digest]
    exact info

/-- A member that is provided at a rank is in the root of this rank. -/
theorem member_in_root (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (get : Arrays.checkGet key = true)
    (compress : UnitCompressLogged log events) {q id : F} {at_ : Coords} {fields : List F}
    {name : Digest} (named : HasName events id name)
    (sent : ((133, [q, id, at_.1, at_.2.1, at_.2.2] ++ fields), (-1 : F)) ∈ events) :
    ∃ j r, Row key params pvs traces events root j r ∧ cell r.cur 1 = q ∧
      ∃ last items, Fold log (cell r.cur 2) (cell r.cur 2) last (rowDigest r 18) items ∧
        ∃ x ∈ items, x.coords = at_ ∧ Named log x.info name := by
  obtain ⟨_, record⟩ := named.record batch
  obtain ⟨j, r, row, rank, last, items, fold, x, mem, at_, info⟩ :=
    member_signed batch checked get compress record sent
  exact ⟨j, r, row, rank, last, items, fold, x, mem, at_, info.named⟩

end VLean.K.Slot.FamilyIds
