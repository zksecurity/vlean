import Proof.K.Nested.Publication.Published

/-! The rule items on bus 82. A rule row of AIR 242 publishes the digest of the
rule at its position in the header tables, under the slot of the recursor that
owns the rule. The rule's chain leads to the row that publishes this recursor. -/

set_option autoImplicit false
namespace VLean.K.Nested.Publication
open Swirl J0 Expressions ExportCore GroupedExport
open LevelNorm (on eq need natural)
open Judgment.Normal (Active)
open Header (Row hdr member splitAt Recovers Tables MemData CtorData RecData RuleData header_read ofNat_val
  val_ofNat bus229 ruleOrig ruleAux)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The item of rule `n` of recursor `i` in the tables of the header row `r`.
The digest hashes the field count, the address of the constructor's slot and
the closed digest of the right-hand side, which is public. The recursor has
its own publication row in the same admitted block. -/
structure RulePublished (log : Log) (events : List Event) (r : Frame) (T : Tables) (i n recursor : F)
    (item : Digest) : Prop where
  entry : ∃ x y, T.recs[i.val]? = some x ∧ x.slot = recursor ∧ x.rules[n.val]? = some y ∧
    ((128, [y.rhs, 0]), (1 : F)) ∈ events ∧
    ∃ address rhs, ((28, y.ctor :: address), (1 : F)) ∈ events ∧ ((29, y.rhs :: rhs), (1 : F)) ∈ events ∧
      RecItem.Opens log y.numFields address rhs item
  recursor : ∃ address, Published log events r T 2 i 0 recursor address

/-- A rule of an original member belongs to the constructor at its index and
has the constructor's slot and field count. -/
def FromConstructor (T : Tables) (i n : F) : Prop :=
  ∃ m z x y, T.members[i.val]? = some m ∧ m.ctors[n.val]? = some z ∧ T.recs[i.val]? = some x ∧
    x.rules[n.val]? = some y ∧ y.ctor = z.slot ∧ y.numFields = z.numFields

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {r ra : Frame} {j : Nat} {T : Tables} {arena : Nat → Vector F 8}

/-- A position of the tables has one slot. -/
theorem Entry.slot_unique {role i n kind slot arity type kind' slot' arity' type' : F}
    (left : Entry r T role i n kind slot arity type) (right : Entry r T role i n kind' slot' arity' type') :
    slot = slot' := by
  generalize same : role = role' at right
  cases left <;> cases right <;> try exact absurd same (by decide)
  · next at_ _ at' => rw [Option.some.inj (at_.symm.trans at')]
  · next at_ ctorAt _ _ at' ctorAt' =>
    cases Option.some.inj (at_.symm.trans at')
    rw [Option.some.inj (ctorAt.symm.trans ctorAt')]
  · next at_ _ at' => rw [Option.some.inj (at_.symm.trans at')]

theorem Published.slot_eq {role i n kind slot slot' arity type : F} {address : Digest}
    (h : Published log events r T role i n slot address) (entry : Entry r T role i n kind slot' arity type) :
    slot = slot' := by
  obtain ⟨_, _, _, _, own, _⟩ := h.entry
  exact own.slot_unique entry

section
variable (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
  (h : Row key params pvs traces events hdr j r) (tables : Recovers key params pvs traces events r T)
include batch checked h tables

theorem rule_constructor {i n : F} {x : RecData} {y : RuleData} (at_ : T.recs[i.val]? = some x)
    (ruleAt : x.rules[n.val]? = some y) (below : i.val < T.members.length) : FromConstructor T i n := by
  have header := header_checked checked
  obtain ⟨m, among, j', r', row, msg⟩ := (tables.recs at_).rules ruleAt
  rw [ofNat_val, ofNat_val] at msg
  have live := row.active
  simp only [bus229, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  · simp only [ruleOrig, member, RuleData.message, List.map_cons, List.map_nil, total, List.cons.injEq,
      and_true] at msg
    obtain ⟨block, first, index, ordinal, ctorEq, nf, _⟩ := msg
    have parent := live.request (bus := 227)
      (message := [c 56, c 105, c 162, c 120, c 63, c 135, c 87, c 96]) (by decide)
    simp only [List.map_cons, List.map_nil, total, block, first, index, ordinal] at parent
    obtain ⟨m, z, memAt, ctorAt, slot, fields, _⟩ := tables.ctor_read batch header h parent
    exact ⟨m, z, x, y, memAt, ctorAt, at_, ruleAt, ctorEq.symm.trans slot.symm, nf.symm.trans fields.symm⟩
  · simp only [ruleAux, member, RuleData.message, List.map_cons, List.map_nil, total, List.cons.injEq,
      and_true] at msg
    obtain ⟨_, first, index, _⟩ := msg
    have scalar := header_read batch header h (live.request (bus := 222)
      (message := [c 56, c 87, c 141, c 138, c 123, c 108, c 105, c 126, c 111, c 132, c 114, c 120, c 129,
        c 135, c 147, c 162, c 99, c 150]) (by decide)) first
    simp only [hdr, member, List.map_cons, List.map_nil, total, List.cons.injEq] at scalar
    have size := scalar.2.2.2.2.2.2.1
    have le := le_of_diff (b := cell r'.cur 105) (a := cell r'.cur 144) (live.natBound (col := 105) (by decide))
      (live.bound (s := splitAt 7 ((c 105 *ₑ k (-1)) +ₑ c 144) 171) (by decide) live.live)
      (by simp only [splitAt, total]; grind)
    rw [size, index, ← tables.members_length] at le
    omega

variable (compress : UnitCompressLogged log events) (replay : SetupReplay arena params log)
include compress replay

theorem RecursorRow.published {i : F} (start : RecursorRow params events (cell r.cur 56) (cell r.cur 80) i ra) :
    ∃ slot address, Published log events r T 2 i 0 slot address := by
  rcases start with ⟨live, block, first, rfl⟩ | ⟨live, block, first, rfl⟩
  · exact ⟨_, _, (original_recursor batch checked compress replay h tables live block first).1⟩
  · exact ⟨_, _, (auxiliary_recursor batch checked compress replay h tables live block first).1⟩

/-- Selector 54 publishes a rule of an original recursor with its constructor. -/
theorem original_rule (live : Active params events publishCtor ra) (block : cell ra.cur 67 = cell r.cur 56)
    (first : cell ra.cur 116 = cell r.cur 80) {item : Digest}
    (opens : RecItem.Opens log (cell ra.cur 152) (rowDigest ra 273) (rowDigest ra 282) item) :
    RulePublished log events r T (cell ra.cur 128) (cell ra.cur 134) (cell ra.cur 200) item ∧
      (cell ra.cur 128).val < T.members.length := by
  have header := header_checked checked
  have recs := live.request (bus := 228)
    (message := [c 67, c 116, c 128, c 200, c 194, c 224, c 197, c 227, c 182, c 185])
    (List.mem_append_left _ (by decide))
  have rules := live.request (bus := 229) (message := [c 67, c 116, c 128, c 134, c 74, c 152, c 242, c 119])
    (List.mem_append_left _ (by decide))
  have state := live.request (bus := 413) (message := [c 67, c 116, c 128, c 134, c 176] ++ digest 314)
    (List.mem_append_left _ (by decide))
  have visible := live.request (bus := 128) (message := [c 242, k 0]) (List.mem_append_left _ (by decide))
  have address := live.request (bus := 28) (message := c 74 :: digest 273) (List.mem_append_left _ (by decide))
  have hash := live.request (bus := 29) (message := c 242 :: digest 282) (List.mem_append_left _ (by decide))
  simp only [List.map_append, List.map_cons, List.map_nil, digest_total, total, block, first] at recs rules state
  simp only [List.map_cons, List.map_nil, digest_total, total] at visible address hash
  obtain ⟨x, at_, slot, _⟩ := tables.rec_read batch header h recs
  obtain ⟨x', y, at', ruleAt, ctorEq, nf, rhs, _⟩ := tables.rule_read batch header h rules
  cases Option.some.inj (at'.symm.trans at_)
  obtain ⟨rs, start⟩ := recursor_of_inner batch checked state
  obtain ⟨slot', where_, own⟩ := RecursorRow.published batch checked h tables compress replay start
  rw [own.slot_eq (.recursor at_), slot] at own
  rw [← ctorEq] at address
  rw [← rhs] at visible hash
  rw [← nf] at opens
  exact ⟨⟨⟨x, y, at_, slot, ruleAt, visible, _, _, address, hash, opens⟩, where_, own⟩,
    index_lt batch h tables live block (List.mem_append_left _ (by decide)) (by decide) (lo := 271) (by decide)⟩

/-- Selector 55 publishes a rule of an auxiliary recursor. -/
theorem auxiliary_rule (live : Active params events publishRule ra) (block : cell ra.cur 67 = cell r.cur 56)
    (first : cell ra.cur 98 = cell r.cur 80) {item : Digest}
    (opens : RecItem.Opens log (cell ra.cur 131) (rowDigest ra 252) (rowDigest ra 261) item) :
    RulePublished log events r T (cell ra.cur 110) (cell ra.cur 116) (cell ra.cur 179) item ∧
      T.members.length ≤ (cell ra.cur 110).val := by
  have header := header_checked checked
  have recs := live.request (bus := 228)
    (message := [c 67, c 98, c 110, c 179, c 173, c 203, c 176, c 206, c 161, c 164]) (by decide)
  have rules := live.request (bus := 229) (message := [c 67, c 98, c 110, c 116, c 74, c 131, c 221, c 101])
    (by decide)
  have state := live.request (bus := 413) (message := [c 67, c 98, c 110, c 116, c 155] ++ digest 293) (by decide)
  have visible := live.request (bus := 128) (message := [c 221, k 0]) (by decide)
  have address := live.request (bus := 28) (message := c 74 :: digest 252) (by decide)
  have hash := live.request (bus := 29) (message := c 221 :: digest 261) (by decide)
  simp only [List.map_append, List.map_cons, List.map_nil, digest_total, total, block, first] at recs rules state
  simp only [List.map_cons, List.map_nil, digest_total, total] at visible address hash
  obtain ⟨x, at_, slot, _⟩ := tables.rec_read batch header h recs
  obtain ⟨x', y, at', ruleAt, ctorEq, nf, rhs, _⟩ := tables.rule_read batch header h rules
  cases Option.some.inj (at'.symm.trans at_)
  obtain ⟨rs, start⟩ := recursor_of_inner batch checked state
  obtain ⟨slot', where_, own⟩ := RecursorRow.published batch checked h tables compress replay start
  rw [own.slot_eq (.recursor at_), slot] at own
  rw [← ctorEq] at address
  rw [← rhs] at visible hash
  rw [← nf] at opens
  exact ⟨⟨⟨x, y, at_, slot, ruleAt, visible, _, _, address, hash, opens⟩, where_, own⟩,
    index_ge batch h tables live block (by decide) (lo := 250) (by decide)⟩

end

end VLean.K.Nested.Publication
