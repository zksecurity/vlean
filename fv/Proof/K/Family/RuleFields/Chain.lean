import Proof.K.Family.RuleFields.Inventory

/-! A rule that a row gives is a rule of the interface of its recursor.

The row gives the fields of the rule once, so a row of AIR 72 reads them. That
row absorbs the rule at the position in the fields, and it gives the next state
once. Every state is read by the row of the next rule or by the interface row of
the recursor, so the interface contains the rule at this position. -/

set_option autoImplicit false
namespace VLean.K.Family.RuleFields
open Swirl J0 Expressions ExportCore
open LevelNorm (Member need)
open Judgment.Normal (Active)
open Nested.Publication (digest digest_total opened logged_header active_of_row flag_unique)
open Slot.FamilyIds
open RecItem (header Opens)
open Family.Seal (Row)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event} {log : Log}
  {a : Air} {r : Frame}

theorem ports_checked (checked : checkInventory key = true) : checkPorts key 134 ports = true :=
  (Bool.and_eq_true_iff.mp checked).1

/-- AIR 72 has the contents that the inventory of the member interfaces lists. -/
theorem reader_rules (h : Active params events reader r) : Active params events rules r := by
  have reads : ∀ it ∈ rules.reads, it ∈ reader.reads := by decide
  have splits : ∀ s ∈ rules.splits, s ∈ reader.splits := by decide
  exact ⟨h.live, fun mem => absurd mem List.not_mem_nil, fun mem => h.send (reads _ mem),
    fun mem => h.bound (splits _ mem)⟩

/-- A row that absorbs a rule has the contents of the reader. -/
theorem rules_reader (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {j : Nat} (h : Row key params pvs traces events rules j r) :
    Active params events reader r := by
  obtain ⟨a, at_⟩ := h.place
  have at_ : Nested.Header.RowAt key pvs traces reader.air j a r := at_
  have list := ports_checked checked
  simp only [checkPorts, Bool.and_eq_true] at list
  have content := List.all_eq_true.mp list.2 (take reader fieldsTake) List.mem_cons_self
  change (key.circuit.airs[reader.air]?).any _ = true at content
  rw [at_.1, Option.any_some, Port.check, Bool.and_eq_true] at content
  exact (row_of_contains batch at_ content.2 h.active.live).active

/-! ## The digest of a rule in the interface -/

/-- The digest that an interface has for a constructor. A constructor whose
record has the rank of the block enters by its coordinates under tag 60. Any other
constructor enters by its address. -/
def Reference (traces : List (Option Trace)) (events : List Event) (log : Log) (q ctor : F)
    (d : Digest) : Prop :=
  ∃ kind universes ty value hasValue ax rank rest,
    ((7, ctor :: kind :: universes :: ty :: value :: hasValue :: ax :: rank :: rest), (1 : F)) ∈ events ∧
    ((rank = q ∧ ∃ role i j, ((132, [q, ctor, role, i, j]), (1 : F)) ∈ events ∧
        Absorb log zero [[60, role, i, j, 0, 0, 0, 0]] d) ∨
      (rank ≠ q ∧ d = Address.read traces ctor))

/-- The rule of an interface at the rank `q`. It has the field count, the
reference to the constructor, and the relative digest of the right side. -/
def Relative (traces : List (Option Trace)) (events : List Event) (log : Log) (q ctor count rhs : F)
    (rule : Digest) : Prop :=
  ∃ ref body, Reference traces events log q ctor ref ∧
    ((136, q :: rhs :: body), (1 : F)) ∈ events ∧ Opens log count ref body rule

/-- The reader refers to the constructor by its coordinates or by its address. -/
theorem reader_reference (batch : Batch key params pvs heights traces events)
    (addresses : Address.checkInventory key = true) (compress : UnitCompressLogged log events)
    (h : Active params events reader r) :
    Reference traces events log (cell r.cur 1) (cell r.cur 4) (reference.map (total params r)) := by
  have record := h.request (bus := 7) (message := c 4 :: (List.range' 9 23).map c) (by decide)
  have shape : (c 4 :: (List.range' 9 23).map c).map (total params r) =
      cell r.cur 4 :: cell r.cur 9 :: cell r.cur 10 :: cell r.cur 11 :: cell r.cur 12 :: cell r.cur 13 ::
        cell r.cur 14 :: cell r.cur 15 :: L.cols r.cur 16 16 := rfl
  rw [shape] at record
  have product := h.poly (e := .mul (.add (c 1) (.mul (c 15) (k (-1)))) (c 32)) (by decide)
  have inverse := h.poly (e := .sub (.mul (.add (c 1) (.mul (c 15) (k (-1)))) (c 33))
    (.add (k 1) (.mul (c 32) (k (-1))))) (by decide)
  have copy := h.zero (e := .sub (.mul (c 0) (c 32)) (c 34)) (by decide)
  have live : cell r.cur 0 = 1 := h.live
  have feed : ∀ n < 8, cell r.cur 34 * (cell r.cur (38 + n) + cell r.cur (46 + n) * (-1)) -
      cell r.cur (54 + n) = 0 := fun n hn =>
    h.zero (e := .sub (.mul (c 34) (.add (c (38 + n)) (.mul (c (46 + n)) (k (-1))))) (c (54 + n)))
      (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr hn)))
  have words : reference.map (total params r) =
      (List.range 8).map fun n => cell r.cur (46 + n) + cell r.cur (54 + n) := by
    simp only [reference, List.map_map, Function.comp_def, total]
  simp only [total, live, Fin.one_mul] at product inverse copy
  refine ⟨_, _, _, _, _, _, _, _, record, ?_⟩
  by_cases same : cell r.cur 1 = cell r.cur 15
  · have on : cell r.cur 34 = 1 := by
      rw [same] at inverse
      grind
    refine .inl ⟨same.symm, cell r.cur 35, cell r.cur 36, cell r.cur 37, ?_, ?_⟩
    · have asked := h.send (it := ⟨132, coordinatesTake, c 34, 1⟩) (by decide)
      simpa only [emit, coordinatesTake, List.map_cons, List.map_nil, total, on] using asked
    · have sent := h.send (it := ⟨2, List.replicate 8 (k 0) ++
        [k 60, c 35, c 36, c 37, k 0, k 0, k 0, k 0] ++ digest 38, c 34, 1⟩) (by decide)
      have call := logged_header (sel := 34) (state := 38)
        (fields := [k 60, c 35, c 36, c 37, k 0, k 0, k 0, k 0]) rfl compress on sent
      have eq : reference.map (total params r) = rowDigest r 38 := by
        rw [words]
        refine List.map_congr_left fun n hn => ?_
        have z := feed n (List.mem_range.mp hn)
        rw [on] at z
        grind
      rw [eq]
      exact .step call .done
  · have off : cell r.cur 34 = 0 := by
      have z := ((babyBear_mul_eq_zero _ _).mp product).resolve_left (fun z => same (by grind))
      rw [z] at copy
      grind
    refine .inr ⟨fun eq => same eq.symm, ?_⟩
    have sent := h.send (it := ⟨28, c 4 :: digest 46, .add (c 0) (.mul (c 34) (k (-1))), 1⟩) (by decide)
    have one : (1 : F) + 0 * (-1) = 1 := by decide
    simp only [emit, List.map_cons, digest_total, total, live, off, one] at sent
    rw [Address.read_address batch addresses sent, words]
    refine List.map_congr_left fun n hn => ?_
    have z := feed n (List.mem_range.mp hn)
    rw [off] at z
    grind

/-- The reader computes the digest of the rule relative to the block. -/
theorem reader_relative (batch : Batch key params pvs heights traces events)
    (addresses : Address.checkInventory key = true) (compress : UnitCompressLogged log events)
    (h : Active params events reader r) :
    Relative traces events log (cell r.cur 1) (cell r.cur 4) (cell r.cur 5) (cell r.cur 6) (rowDigest r 86) := by
  refine ⟨_, rowDigest r 62, reader_reference batch addresses compress h, ?_, ?_⟩
  · simpa only [List.map_append, List.map_cons, List.map_nil, total, digest_total, List.cons_append,
      List.nil_append] using h.request (bus := 136) (message := [c 1, c 6] ++ digest 62) (by decide)
  have first := opened h (state := 70) compress
    (fields := [k 71, c 5, k 0, k 0, k 0, k 0, k 0, k 0]) rfl (by decide)
  have sent := h.request (bus := 2) (message := digest 70 ++ reference ++
    (List.range 8).map fun i => .add (c (78 + i)) (.mul (c (70 + i)) (k (-1)))) (by decide)
  let raw := (List.range 8).map fun i => cell r.cur (78 + i) + cell r.cur (70 + i) * (-1)
  have event : ((2, rowDigest r 70 ++ reference.map (total params r) ++ raw), (1 : F)) ∈ events := by
    simpa only [List.map_append, digest_total, List.map_map, Function.comp_def, total, raw] using sent
  have call := compress _ _ _ (by simp [rowDigest]) (by simp [reference]) (by simp [raw]) event
  have restored : List.zipWith (· + ·) raw (rowDigest r 70) = rowDigest r 78 := by
    apply List.ext_getElem (by simp [raw, rowDigest])
    intro i _ _
    simp only [List.getElem_zipWith, raw, rowDigest, List.getElem_map, List.getElem_range]
    grind
  rw [restored] at call
  exact .step first (.step call (.step
    (absorbed h (left := 78) (right := 62) (next := 86) compress (by decide)) .done))

/-! ## The states of the interface -/

/-- Every state of a recursor's interface has a header, a name and a type, and
one digest for each earlier rule. -/
theorem state_opens (batch : Batch key params pvs heights traces events)
    (checked : Slot.FamilyIds.checkInventory key = true) (compress : UnitCompressLogged log events)
    {q id n : F} {state : Digest} (sent : ((135, [q, id, n] ++ state), (1 : F)) ∈ events) :
    ∃ header name type rules, rules.length = n.val ∧
      Absorb log zero (header :: name :: type :: rules) state := by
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
    subst size
    exact ⟨_, _, _, [], rfl, .step (opened h (state := 42) compress
      (fields := [k 70, c 4, c 28, c 29, c 30, c 31, c 32, c 33]) rfl (by decide))
      (.step (absorbed h (left := 42) (right := 10) (next := 50) compress (by decide))
      (.step (absorbed h (left := 50) (right := 34) (next := 58) compress (by decide)) .done))⟩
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
    obtain ⟨header, name, type, before, length, opens⟩ :=
      ih _ (by rw [← size, valAddOne bound]; omega) request rfl
    refine ⟨header, name, type, before ++ [rowDigest r 86], ?_, ?_⟩
    · rw [List.length_append, length, ← size, valAddOne bound]
      rfl
    · exact Literals.absorb_snoc opens
        (absorbed h (left := 94) (right := 86) (next := 102) compress (by decide))

/-- Every state that is given leads to the interface row of the same recursor. -/
theorem state_reaches (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (interfaces : Slot.FamilyIds.checkInventory key = true)
    (compress : UnitCompressLogged log events)
    {q id n : F} {state : Digest} (sent : ((135, [q, id, n] ++ state), (-1 : F)) ∈ events) :
    ∃ r, Active params events recursor.rule r ∧ cell r.cur 1 = q ∧ cell r.cur 2 = id ∧
      ∃ later, Absorb log state later (rowDigest r recursor.output) := by
  generalize size : 2 ^ 28 - n.val = m
  induction m using Nat.strong_induction_on generalizing n state with
  | ind m ih =>
  obtain ⟨p, listed, flow, r, uses⟩ :=
    consumer_of_provided batch (bus_checked interfaces (bus := 135) (ports := folded) (by simp [buses]))
      (by decide) (by decide) sent
  obtain ⟨_, row⟩ := uses.row
  have text := uses.message
  simp only [folded, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl
  · exact absurd flow (by decide)
  · simp only [take, rulesTake, List.map_cons, total, digest_total,
      List.cons_append, List.nil_append, List.cons.injEq] at text
    obtain ⟨rfl, rfl, rfl, rfl⟩ := text
    exact ⟨r, row.active, rfl, rfl, [], .done⟩
  · have h : Active params events rules r := row.active
    simp only [take, ruleTake, List.map_cons, total, digest_total,
      List.cons_append, List.nil_append, List.cons.injEq] at text
    obtain ⟨rfl, rfl, rfl, rfl⟩ := text
    have bound : (cell r.cur 3).val < 2 ^ 28 :=
      h.bound (s := Nested.Header.splitAt 0 (c 3) 7) (by decide) h.live
    have next := given (rules_reader batch checked row) rfl (bus := 135) (message := ruleGive) (by decide)
    simp only [ruleGive, List.map_append, List.map_cons, List.map_nil, total, digest_total] at next
    obtain ⟨t, active, rank, slot, later, chain⟩ :=
      ih _ (by rw [← size, valAddOne bound]; omega) next rfl
    exact ⟨t, active, rank, slot, _, .step
      (absorbed h (left := 94) (right := 86) (next := 102) compress (by decide)) chain⟩
  · exact absurd flow (by decide)

/-- The fields of a rule that are given once put the rule into the interface of
the recursor, at the position in the fields. -/
theorem rule_in_interface (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (interfaces : Slot.FamilyIds.checkInventory key = true)
    (addresses : Address.checkInventory key = true) (compress : UnitCompressLogged log events)
    {q id j ctor count rhs : F} (sent : ((134, [q, id, j, ctor, count, rhs]), (-1 : F)) ∈ events) :
    ∃ r, Active params events recursor.rule r ∧ cell r.cur 1 = q ∧ cell r.cur 2 = id ∧
      ∃ header name type rules, Absorb log zero (header :: name :: type :: rules) (rowDigest r recursor.output) ∧
        ∃ rule, rules[j.val]? = some rule ∧ Relative traces events log q ctor count rhs rule := by
  obtain ⟨p, listed, flow, s, uses⟩ :=
    consumer_of_provided batch (ports_checked checked) (by decide) (by decide) sent
  rw [ports, List.mem_cons] at listed
  rcases listed with rfl | listed
  swap
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp listed
    exact nomatch flow
  obtain ⟨_, row⟩ := uses.row
  have h : Active params events reader s := row.active
  have text := uses.message
  simp only [take, fieldsTake, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at text
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := text
  have g := reader_rules h
  have request := g.request (bus := 135) (message := ruleTake) (by decide)
  have next := given h rfl (bus := 135) (message := ruleGive) (by decide)
  simp only [ruleTake, ruleGive, List.map_append, List.map_cons, List.map_nil, total, digest_total] at request next
  obtain ⟨header, name, type, before, length, opens⟩ := state_opens batch interfaces compress request
  obtain ⟨t, active, rank, slot, later, chain⟩ := state_reaches batch checked interfaces compress next
  have call := absorbed g (left := 94) (right := 86) (next := 102) compress (by decide)
  refine ⟨t, active, rank, slot, header, name, type, before ++ rowDigest s 86 :: later, ?_, rowDigest s 86, ?_,
    reader_relative batch addresses compress h⟩
  · exact GroupedExport.absorb_append opens (.step call chain)
  · rw [← length, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl

end VLean.K.Family.RuleFields
