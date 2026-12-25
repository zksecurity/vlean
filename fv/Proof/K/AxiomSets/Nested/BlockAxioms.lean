import Proof.K.AxiomSets.Support
import Proof.K.Family.Parent.BlockDigest

/-! The axiom set of a type relative to a block.

Bus 78 gives the axiom set of an expression inside a block of slots. The
members of the block contribute nothing, and `block_expression` in
`crates/vlean-circuit/src/hash_air.rs` joins the sets of the children. AIR 231
is the only provider. Several rows can answer for one expression, with several
set identifiers, but a bound on the opening of one answer is a bound on the
opening of every other (`block_below`). This does not say which addresses the
set has. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets.NestedSupport
open Swirl Expressions
open LevelNorm (Member on eq need)
open Judgment.Normal (Active checkBus provider_of_request)

open Nested.Publication (record_agree)
open AxiomSets.Union (AxiomUnion OpensBelow)
open private source_of_block block_read from Proof.K.AxiomSets.Union

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-! ## Unions, from the inputs to the output -/

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {log : J0.Log} {bound : List J0.Digest}

/-- Everything that the lemmas on set identifiers read from one batch. -/
structure Sets (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (heights : List (Option Nat)) (traces : List (Option Trace)) (events : List Event) (log : J0.Log) : Prop where
  batch : Batch key params pvs heights traces events
  checks : Checks key
  setup : SetupLogged params log
  signed : Union.EmptySigned params
  compress : UnitCompressLogged log events
  good : ¬J0.Bad log

theorem Sets.down (s : Sets key params pvs heights traces events log) {out a b d : F}
    (sent : AxiomUnion events out a b d) (below : OpensBelow events log out bound) :
    OpensBelow events log a bound ∧ OpensBelow events log b bound ∧ OpensBelow events log d bound :=
  Expression.below_of_union s.batch s.checks.inventory s.checks.order s.checks.prefixes s.checks.unions
    s.setup s.signed s.compress s.good sent below

/-- The fourth comparison of the union row bounds the output by the inputs. -/
theorem Sets.up (s : Sets key params pvs heights traces events log) {out a b d : F}
    (sent : AxiomUnion events out a b d) (ha : OpensBelow events log a bound)
    (hb : OpensBelow events log b bound) (hd : OpensBelow events log d bound) :
    OpensBelow events log out bound := by
  obtain ⟨r, row, eq⟩ := receive_single s.batch (by decide : 38 ≠ 2)
    (Bool.and_eq_true_iff.mp s.checks.unions).2 sent
  simp only [Union.unionRow, List.map_cons, List.map_nil, total, List.cons.injEq] at eq
  obtain ⟨rfl, rfl, rfl, rfl, _⟩ := eq
  exact source_of_block s.batch s.checks.inventory s.checks.order s.checks.prefixes s.checks.unions
    s.setup s.signed s.compress s.good row
    (by decide : (413, c 1, c 2, c 3, c 4) ∈ Union.unionBlocks) ha hb hd

/-- A union row also reads the reserved empty set. -/
theorem Sets.zero (s : Sets key params pvs heights traces events log) {out a b d : F}
    (sent : AxiomUnion events out a b d) : OpensBelow events log 0 bound := by
  obtain ⟨r, row, _⟩ := receive_single s.batch (by decide : 38 ≠ 2)
    (Bool.and_eq_true_iff.mp s.checks.unions).2 sent
  have read := block_read row (by decide : Union.recordRead (.lit 0) 73 ∈ Union.unionRow.requests)
  exact ⟨_, _, _, [], read, (empty_of_read s.batch s.checks.inventory s.setup read).2, .nil, by simp⟩

/-! ## The rows of bus 78 -/

/-- A rule of AIR 231: expression 14 in block 15 has the set `ax`. -/
private def rule (sel mult : Nat) (tag : F) (ax : Swirl.Expr) (reads : List Interaction) : Member :=
  ⟨sel, 78, [c 15, c 14, ax], [if tag = 0 then on sel (c 16) else eq sel 16 (k tag)],
    need sel 3 (c 14 :: (List.range' 16 8).map c) :: reads, [], 231, mult, true⟩

private def child (sel id ax : Nat) : Interaction := need sel 78 [c 15, c id, c ax]

def leaf (sel mult : Nat) (tag : F) : Member := rule sel mult tag (k 0) []

/-- A constant outside the block has the set of its own record. -/
def outside : Member := rule 3 86 3 (c 23) [need 3 56 [c 15, c 17, k 0, k 0]]

/-- A constant of the block has the empty set. -/
def inside : Member := rule 11 102 3 (k 0) [need 11 56 [c 15, c 17, k 1, c 24]]

def binary (sel mult : Nat) (tag : F) : Member :=
  rule sel mult tag (c 42) [child sel 17 32, child sel 18 41, need sel 38 [c 42, c 32, c 41, k 0]]

def letE : Member :=
  rule 7 94 7 (c 51) [child 7 17 32, child 7 18 41, child 7 19 50, need 7 38 [c 51, c 32, c 41, c 50]]

def proj : Member := rule 8 96 8 (c 40) [child 8 19 40]

def blockRows : List Member :=
  [leaf 1 82 0, leaf 2 84 2, leaf 9 98 9, leaf 10 100 10, outside, inside,
    binary 4 88 4, binary 5 90 5, binary 6 92 6, letE, proj]

/-- AIR 231 is the only provider of bus 78, with these eleven rules. -/
def checkBlockAxioms (key : OracleCircuit) : Bool := checkBus key 78 blockRows

/-- What a row of bus 78 requests for the set `ax` of an expression with this
record, whose own set is `set`. -/
inductive Form (events : List Event) (b : F) : (tag x y z set ax : F) → Prop
  | leaf {tag x y z set : F} : tag ∈ ([0, 2, 9, 10] : List F) → Form events b tag x y z set 0
  | outside {x y z set : F} : ((56, [b, x, 0, 0]), (1 : F)) ∈ events → Form events b 3 x y z set set
  | inside {x y z set index : F} : ((56, [b, x, 1, index]), (1 : F)) ∈ events → Form events b 3 x y z set 0
  | binary {tag x y z set left right ax : F} : tag ∈ ([4, 5, 6] : List F) →
      ((78, [b, x, left]), (1 : F)) ∈ events → ((78, [b, y, right]), (1 : F)) ∈ events →
      AxiomUnion events ax left right 0 → Form events b tag x y z set ax
  | letE {x y z set type value body ax : F} : ((78, [b, x, type]), (1 : F)) ∈ events →
      ((78, [b, y, value]), (1 : F)) ∈ events → ((78, [b, z, body]), (1 : F)) ∈ events →
      AxiomUnion events ax type value body → Form events b 7 x y z set ax
  | proj {x y z set ax : F} : ((78, [b, z, ax]), (1 : F)) ∈ events → Form events b 8 x y z set ax

variable {r : Frame}

private theorem rule_row {sel mult : Nat} {tag b id ax : F} {set : Swirl.Expr} {reads : List Interaction}
    (live : Active params events (rule sel mult tag set reads) r)
    (msg : (rule sel mult tag set reads).message.map (total params r) = [b, id, ax]) :
    cell r.cur 15 = b ∧ total params r set = ax ∧
      ((3, [id, tag, cell r.cur 17, cell r.cur 18, cell r.cur 19, cell r.cur 20, cell r.cur 21, cell r.cur 22,
        cell r.cur 23]), (1 : F)) ∈ events := by
  simp only [rule, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
  obtain ⟨rfl, rfl, rfl⟩ := msg
  have own := live.request (bus := 3) (message := c 14 :: (List.range' 16 8).map c) List.mem_cons_self
  have kind : cell r.cur 16 = tag := by
    by_cases zero : tag = 0
    · subst zero
      exact live.poly (e := c 16) (by simp [rule])
    · exact live.column (col := 16) (rhs := k tag) (by simp [rule, zero])
  simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, total, kind, Nat.reduceAdd] at own
  exact ⟨rfl, rfl, own⟩

private theorem child_row {m : Member} (live : Active params events m r) {id ax : Nat} {b : F}
    (mem : child m.selector id ax ∈ m.reads) (block : cell r.cur 15 = b) :
    ((78, [b, cell r.cur id, cell r.cur ax]), (1 : F)) ∈ events := by
  have sent := live.request (bus := 78) (message := [c 15, c id, c ax]) mem
  simpa only [List.map_cons, List.map_nil, total, block] using sent

/-- A request on bus 78 has the form of the requested expression. -/
theorem form_of_request (batch : Batch key params pvs heights traces events)
    (checked : checkBlockAxioms key = true) {b id ax : F}
    (sent : ((78, [b, id, ax]), (1 : F)) ∈ events) :
    ∃ tag x y z lbr fvb lpb set, ((3, [id, tag, x, y, z, lbr, fvb, lpb, set]), (1 : F)) ∈ events ∧
      Form events b tag x y z set ax := by
  obtain ⟨m, among, r, live, msg⟩ := provider_of_request batch checked (by decide) sent
  simp only [blockRows, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  iterate 4
    · obtain ⟨_, rfl, record⟩ := rule_row live msg
      exact ⟨_, _, _, _, _, _, _, _, record, .leaf (by decide)⟩
  · obtain ⟨block, rfl, record⟩ := rule_row live msg
    have index := live.request (bus := 56) (message := [c 15, c 17, k 0, k 0]) (by simp [outside, rule])
    simp only [List.map_cons, List.map_nil, total, block] at index
    exact ⟨_, _, _, _, _, _, _, _, record, .outside index⟩
  · obtain ⟨block, rfl, record⟩ := rule_row live msg
    have index := live.request (bus := 56) (message := [c 15, c 17, k 1, c 24]) (by simp [inside, rule])
    simp only [List.map_cons, List.map_nil, total, block] at index
    exact ⟨_, _, _, _, _, _, _, _, record, .inside index⟩
  iterate 3
    · obtain ⟨block, rfl, record⟩ := rule_row live msg
      have left := child_row live (id := 17) (ax := 32) (by simp [binary, rule]) block
      have right := child_row live (id := 18) (ax := 41) (by simp [binary, rule]) block
      have joined := live.request (bus := 38) (message := [c 42, c 32, c 41, k 0]) (by simp [binary, rule])
      exact ⟨_, _, _, _, _, _, _, _, record, .binary (by decide) left right joined⟩
  · obtain ⟨block, rfl, record⟩ := rule_row live msg
    have type := child_row live (id := 17) (ax := 32) (by simp [letE, rule]) block
    have value := child_row live (id := 18) (ax := 41) (by simp [letE, rule]) block
    have body := child_row live (id := 19) (ax := 50) (by simp [letE, rule]) block
    have joined := live.request (bus := 38) (message := [c 51, c 32, c 41, c 50]) (by simp [letE, rule])
    exact ⟨_, _, _, _, _, _, _, _, record, .letE type value body joined⟩
  · obtain ⟨block, rfl, record⟩ := rule_row live msg
    exact ⟨_, _, _, _, _, _, _, _, record,
      .proj (child_row live (id := 19) (ax := 40) (by simp [proj, rule]) block)⟩

/-- Two answers for one expression in one block have the same bounds. -/
theorem block_below (s : Sets key params pvs heights traces events log)
    (checked : checkBlockAxioms key = true)
    (relative : Family.Parent.BlockDigest.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (exprs : Expressions.checkInventory key = true)
    {b id ax ax' : F} (left : ((78, [b, id, ax]), (1 : F)) ∈ events)
    (right : ((78, [b, id, ax']), (1 : F)) ∈ events) (below : OpensBelow events log ax bound) :
    OpensBelow events log ax' bound := by
  have flags {x hit index hit' index' : F} (l : ((56, [b, x, hit, index]), (1 : F)) ∈ events)
      (r : ((56, [b, x, hit', index']), (1 : F)) ∈ events) : hit = hit' :=
    (Family.Parent.BlockDigest.index_unique s.batch relative arrays l r).1
  induction rank : id.val using Nat.strong_induction_on generalizing id ax ax' with
  | ind n ih =>
  obtain ⟨tag, x, y, z, _, _, _, set, record, form⟩ := form_of_request s.batch checked left
  obtain ⟨tag', x', y', z', _, _, _, set', record', form'⟩ := form_of_request s.batch checked right
  have same := record_agree s.batch (by decide) record record'
  simp only [List.cons.injEq, and_true] at same
  obtain ⟨rfl, rfl, rfl, rfl, _, _, _, rfl⟩ := same
  have descent {t : Nat} := Instantiation.record_descent s.batch exprs record (t := t)
  cases form with
  | leaf low =>
    cases form' with
    | leaf _ => exact below
    | binary high => simp only [List.mem_cons, List.not_mem_nil, or_false] at low high; grind
    | outside | inside | letE | proj => exact absurd low (by decide)
  | outside index =>
    cases form' with
    | outside _ => exact below
    | inside index' => exact absurd (flags index index') (by decide)
    | leaf low | binary low => exact absurd low (by decide)
  | inside index =>
    cases form' with
    | outside index' => exact absurd (flags index index') (by decide)
    | inside _ => exact below
    | leaf low | binary low => exact absurd low (by decide)
  | binary high one two joined =>
    cases form' with
    | leaf low => simp only [List.mem_cons, List.not_mem_nil, or_false] at low high; grind
    | binary _ one' two' joined' =>
      have less : x.val < id.val ∧ y.val < id.val := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at high
        rcases high with rfl | rfl | rfl
        · exact (descent (t := 4) (by decide)).1 (by decide)
        · exact (descent (t := 5) (by decide)).1 (by decide)
        · exact (descent (t := 6) (by decide)).1 (by decide)
      obtain ⟨a, b, zero⟩ := s.down joined below
      exact s.up joined' (ih _ (rank ▸ less.1) one one' a rfl) (ih _ (rank ▸ less.2) two two' b rfl) zero
    | outside | inside | letE | proj => exact absurd high (by decide)
  | letE one two three joined =>
    cases form' with
    | leaf low | binary low => exact absurd low (by decide)
    | letE one' two' three' joined' =>
      have less := (descent (t := 7) (by decide)).1 (by decide)
      have last := (descent (t := 7) (by decide)).2 (by decide)
      obtain ⟨a, b, d⟩ := s.down joined below
      exact s.up joined' (ih _ (rank ▸ less.1) one one' a rfl) (ih _ (rank ▸ less.2) two two' b rfl)
        (ih _ (rank ▸ last) three three' d rfl)
  | proj one =>
    cases form' with
    | leaf low | binary low => exact absurd low (by decide)
    | proj one' => exact ih _ (rank ▸ (descent (t := 8) (by decide)).2 (by decide)) one one' below rfl

end VLean.K.AxiomSets.NestedSupport
