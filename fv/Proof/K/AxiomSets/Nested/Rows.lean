import Proof.K.AxiomSets.Nested.BlockAxioms
import Proof.K.Nested.Publication.Determinism
import Proof.K.History.Evidence.NestedRules.Rows

/-! The axiom sets in the publication rows of a nested block.

`publish_family_member` and `family_expression_axioms` in
`crates/vlean-circuit/src/rule/family.rs` give each row of selectors 52 to 55
of AIR 242 these parts. Column 56 is the set of the block, as bus 411 gives it
with the block root. The set of each published slot has the same digest. The
union of the block set with the set of a published type or of a rule's right
side is the block set.

Bus 411 does not fix the identifier of the set for a block, so two rows can
have two sets. Both are unions over the types of the same header tables, in
the same order, and `root_below` moves a bound from one to the other. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets.NestedSupport
open Swirl J0 Expressions ExportCore
open LevelNorm (Member on eq need)
open Judgment.Normal (Active)
open AxiomSets.Union (AxiomUnion OpensBelow)
open Nested.Publication
open Nested.Header (Row hdr Recovers Tables MemData CtorData RecData RuleData ofNat_val val_ofNat)
open History.NestedFields (member_placed ctor_placed recursor_placed rule_placed)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {log : Log} {bound : List Digest} {r : Frame} {j : Nat} {T : Tables}

/-! ## The set of a block root -/

/-- A bound on the opening of the first set is a bound on that of the second. -/
def Transfers (events : List Event) (log : Log) (a a' : F) : Prop :=
  ∀ {bound : List Digest}, OpensBelow events log a bound → OpensBelow events log a' bound

theorem Sets.joins_down (s : Sets key params pvs heights traces events log) {a out : F} {xs : List F}
    (joins : Joins events a xs out) (below : OpensBelow events log out bound) :
    OpensBelow events log a bound ∧ ∀ x ∈ xs, OpensBelow events log x bound := by
  induction joins with
  | nil => exact ⟨below, by simp⟩
  | snoc _ joined ih =>
    obtain ⟨prior, last, _⟩ := s.down joined below
    obtain ⟨first, rest⟩ := ih prior
    refine ⟨first, fun x mem => ?_⟩
    rcases List.mem_append.mp mem with mem | mem
    · exact rest x mem
    · exact List.mem_singleton.mp mem ▸ last

theorem Sets.joins_up (s : Sets key params pvs heights traces events log) {a out : F} {xs : List F}
    (joins : Joins events a xs out) (first : OpensBelow events log a bound)
    (rest : ∀ x ∈ xs, OpensBelow events log x bound) : OpensBelow events log out bound := by
  induction joins with
  | nil => exact first
  | snoc _ joined ih =>
    exact s.up joined (ih fun x mem => rest x (List.mem_append_left _ mem))
      (rest _ (List.mem_append_right _ (List.mem_singleton_self _))) (s.zero joined)

theorem Sets.joins (s : Sets key params pvs heights traces events log) {a a' out out' : F} {xs ys : List F}
    (left : Joins events a xs out) (right : Joins events a' ys out') (first : Transfers events log a a')
    (rest : List.Forall₂ (Transfers events log) xs ys) : Transfers events log out out' := by
  intro bound below
  obtain ⟨head, all⟩ := s.joins_down left below
  refine s.joins_up right (first head) ?_
  clear left right below head
  induction rest with
  | nil => simp
  | cons move _ ih =>
    intro x mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact move (all _ List.mem_cons_self)
    · exact ih (fun x mem => all x (List.mem_cons_of_mem _ mem)) x mem

/-- Two lists of answers for one list of questions agree pointwise. -/
private theorem zip_answers {α β : Type} {R : α → β → Prop} {S : F → F → Prop} {f : β → F} {xs : List α}
    {ys zs : List β} (one : ∀ x y z, R x y → R x z → S (f y) (f z)) (left : List.Forall₂ R xs ys)
    (right : List.Forall₂ R xs zs) : List.Forall₂ S (ys.map f) (zs.map f) := by
  induction left generalizing zs with
  | nil => cases right; exact .nil
  | cons h _ ih =>
    cases right with
    | cons h' rest => exact .cons (one _ _ _ h h') (ih rest)

/-- The static checks behind the relative sets. -/
structure RelativeChecks (key : OracleCircuit) : Prop where
  axioms : checkBlockAxioms key = true
  digests : Family.Parent.BlockDigest.checkInventory key = true
  arrays : Arrays.checkInventory key = true
  exprs : Expressions.checkInventory key = true

theorem commits_below (s : Sets key params pvs heights traces events log) (checks : RelativeChecks key)
    {b kind slot type : F} {e e' : Commit} (left : Commits events b kind slot type e)
    (right : Commits events b kind slot type e') : Transfers events log e.axioms e'.axioms :=
  block_below s checks.axioms checks.digests checks.arrays checks.exprs left.axiomSet right.axiomSet

/-- Two sets given with a root of one block have the same bounds. -/
theorem root_below (s : Sets key params pvs heights traces events log) (checks : RelativeChecks key)
    {x y : Digest} {a a' : F} (left : RootOpens log events r T x a) (right : RootOpens log events r T y a') :
    Transfers events log a a' := by
  obtain ⟨_, members, _, joins⟩ := left
  obtain ⟨_, members', _, joins'⟩ := right
  refine s.joins joins joins' (fun h => h) (zip_answers ?_ members members')
  rintro x y z ⟨_, _, own, ctors, _, sets⟩ ⟨_, _, own', ctors', _, sets'⟩
  exact s.joins sets sets' (commits_below s checks own own')
    (zip_answers
    (R := fun (y : CtorData) => Commits events (cell r.cur 56) 5 y.slot y.type)
    (fun _ _ _ h h' => commits_below s checks h h') ctors ctors')

/-! ## The inventory of the rows -/

/-- The record of the set of the block. -/
def blockSet (sel : Nat) : Interaction := need sel 34 (c 56 :: c 57 :: c 58 :: digest 59)

/-- The record of the set in column `set`, from column `start`. -/
def slotSet (sel set start : Nat) : Interaction :=
  need sel 34 (c set :: c start :: c (start + 1) :: digest (start + 2))

/-- The record of the expression in column `id`, from column `start`. -/
def exprRead (sel id start : Nat) : Interaction := need sel 3 (c id :: (List.range' start 8).map c)

/-- The union of the block set with the set in column `set` is the block set. -/
def absorbs (sel set : Nat) : Interaction := need sel 38 [c 56, c 56, c set, k 0]

/-- A published slot: its record at `slot`, the record of its type at `type`
and the record of its set at `set`. -/
structure Published where
  slot : Nat
  type : Nat
  set : Nat

def Published.zeros (sel : Nat) (p : Published) : List Swirl.Expr := copies sel (p.set + 2) 59

def Published.reads (sel : Nat) (p : Published) : List Interaction :=
  [exprRead sel (p.slot + 3) p.type, absorbs sel (p.type + 7), slotSet sel (p.slot + 6) p.set]

def recursorPart : Published := ⟨184, 339, 347⟩
def formerPart : Published := ⟨74, 464, 472⟩
def auxiliaryPart : Published := ⟨176, 332, 340⟩
def ctorPart : Published := ⟨74, 371, 379⟩

/-- The axiom parts of one selector. A rule gives the columns of its right
side and of the record of it. -/
structure Part where
  sel : Nat
  slots : List Published
  rule : Option (Nat × Nat)

def Part.zeros (p : Part) : List Swirl.Expr := p.slots.flatMap (·.zeros p.sel)

def Part.reads (p : Part) : List Interaction :=
  blockSet p.sel :: p.slots.flatMap (·.reads p.sel) ++
    (p.rule.map fun x => [exprRead p.sel x.1 x.2, absorbs p.sel (x.2 + 7)]).getD []

def typePart : Part := ⟨52, [recursorPart, formerPart], none⟩
def auxPart : Part := ⟨53, [auxiliaryPart], none⟩
def ctorRowPart : Part := ⟨54, [ctorPart], some (242, 243)⟩
def rulePart : Part := ⟨55, [], some (221, 222)⟩

def parts : List Part := [typePart, auxPart, ctorRowPart, rulePart]

def Part.matches (p : Part) (a : Air) : Bool :=
  p.zeros.all a.zeros.contains && p.reads.all a.interactions.contains

/-- AIR 242 is present and has these parts. -/
def checkPublicationSets (key : OracleCircuit) : Bool :=
  (key.circuit.airs[242]?).any fun a => parts.all (·.matches a)

/-- The parts on one selected row. -/
structure Carries (params : Array F) (events : List Event) (p : Part) (r : Frame) : Prop where
  live : cell r.cur p.sel = 1
  zero : ∀ {e}, e ∈ p.zeros → total params r e = 0
  send : ∀ {it}, it ∈ p.reads → emit params r it ∈ events

theorem carries_of_row (batch : Batch key params pvs heights traces events)
    (checked : checkPublicationSets key = true) {p : Part} (listed : p ∈ parts) {m : Member}
    (same : m.selector = p.sel) {i : Nat} {ra : Frame} (own : Row key params pvs traces events m i ra) :
    Carries params events p ra := by
  obtain ⟨a, place⟩ := own.place
  obtain ⟨out, accepted, included⟩ := place.checked batch.evaluation
  rw [checkPublicationSets, place.1, Option.any_some] at checked
  have inv := List.all_eq_true.mp checked p listed
  simp only [Part.matches, Bool.and_eq_true] at inv
  exact ⟨same ▸ own.active.live,
    fun mem => (row_total accepted).1 _ (List.contains_iff_mem.mp (List.all_eq_true.mp inv.1 _ mem)),
    fun mem => included _ (L.row_emit accepted (List.contains_iff_mem.mp (List.all_eq_true.mp inv.2 _ mem)))⟩

namespace Carries
variable {p : Part} {ra : Frame} (h : Carries params events p ra)
include h

theorem request {bus : Nat} {message : List Swirl.Expr} (mem : need p.sel bus message ∈ p.reads) :
    ((bus, message.map (total params ra)), (1 : F)) ∈ events := by
  simpa only [need, emit, total, h.live] using h.send mem

theorem set {id start : Nat} (mem : slotSet p.sel id start ∈ p.reads) :
    Reads events (cell ra.cur id) (cell ra.cur start) (cell ra.cur (start + 1)) (rowDigest ra (start + 2)) := by
  simpa only [Reads, List.map_cons, digest_total, total] using h.request mem

theorem expr {id start : Nat} (mem : exprRead p.sel id start ∈ p.reads) :
    ExprSet events (cell ra.cur id) (cell ra.cur (start + 7)) := by
  have sent := h.request mem
  simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, total, Nat.add_assoc,
    Nat.reduceAdd] at sent
  exact ⟨_, _, _, _, _, _, _, sent⟩

theorem union {set : Nat} (mem : absorbs p.sel set ∈ p.reads) :
    AxiomUnion events (cell ra.cur 56) (cell ra.cur 56) (cell ra.cur set) 0 := by
  simpa only [AxiomUnion, List.map_cons, List.map_nil, total] using h.request mem

/-- The set of a published slot and the set of the block have one digest. -/
theorem same (s : Sets key params pvs heights traces events log) {q : Published} (listed : q ∈ p.slots) :
    Transfers events log (cell ra.cur (q.slot + 6)) (cell ra.cur 56) ∧
      Transfers events log (cell ra.cur 56) (cell ra.cur (q.slot + 6)) := by
  have reads {it : Interaction} (mem : it ∈ q.reads p.sel) : it ∈ p.reads :=
    List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨q, listed, mem⟩))
  have own := h.set (id := q.slot + 6) (start := q.set) (reads (by simp [Published.reads]))
  have block := h.set (id := 56) (start := 57) (List.mem_append_left _ List.mem_cons_self)
  have digests : rowDigest ra (q.set + 2) = rowDigest ra 59 :=
    copied h.live fun e mem => h.zero (List.mem_flatMap.mpr ⟨q, listed, mem⟩)
  have move {a a' l l' f f' : F} {d : Digest} (left : Reads events a l f d) (right : Reads events a' l' f' d) :
      Transfers events log a a' := by
    rintro bound ⟨_, _, _, addresses, read, opening, sorted, inside⟩
    have eq := (reads_agree s.batch s.checks.inventory s.checks.order read left).2.2
    exact ⟨_, _, _, addresses, right, eq ▸ opening, sorted, inside⟩
  rw [digests] at own
  exact ⟨move own block, move block own⟩

end Carries

/-! ## The entries of the tables -/

/-- An expression whose set is inside a set of the block. -/
def Inside (log : Log) (events : List Event) (r : Frame) (T : Tables) (id : F) (set : F) : Prop :=
  ∃ own, ExprSet events id own ∧ AxiomUnion events set set own 0 ∧ ∃ root, RootOpens log events r T root set

/-- The slot of an entry with its type. Its set has the bounds of a set of the
block, which absorbs the set of the type. -/
def SlotInside (log : Log) (events : List Event) (r : Frame) (T : Tables) (slot type : F) : Prop :=
  ∃ kind arity value flag ax rank tail set,
    ((7, slot :: kind :: arity :: type :: value :: flag :: ax :: rank :: tail), (1 : F)) ∈ events ∧
    Inside log events r T type set ∧ Transfers events log ax set ∧ Transfers events log set ax

section
variable (s : Sets key params pvs heights traces events log)
  (checked : Nested.Publication.checkInventory key = true) (rows : checkPublicationSets key = true)
  (h : Row key params pvs traces events hdr j r) (tables : Recovers key params pvs traces events r T)
include s checked rows h tables

omit checked rows h tables in
/-- The parts of one published slot, once its row and its slot are known. -/
private theorem slot_inside {p : Part} {ra : Frame} (carries : Carries params events p ra) {q : Published}
    (listed : q ∈ p.slots) {root : Digest} (opens : RootOpens log events r T root (cell ra.cur 56))
    (record : ((7, L.cols ra.cur q.slot 24), (1 : F)) ∈ events) {slot type : F} {kind rank : Option F}
    {arity : F} (same : cell ra.cur q.slot = slot)
    (read : Nested.Header.SlotRead events slot kind arity type rank) : SlotInside log events r T slot type := by
  subst same
  have reads {it : Interaction} (mem : it ∈ q.reads p.sel) : it ∈ p.reads :=
    List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨q, listed, mem⟩))
  rw [slot_cols] at record
  obtain ⟨_, _, _, _, _, _, other, _⟩ := read
  have eq := record_agree s.batch (by decide) record other
  simp only [List.cons.injEq] at eq
  obtain ⟨_, _, type, _⟩ := eq
  have expr := carries.expr (id := q.slot + 3) (start := q.type) (reads (by simp [Published.reads]))
  have union := carries.union (set := q.type + 7) (reads (by simp [Published.reads]))
  rw [type] at record expr
  obtain ⟨there, back⟩ := carries.same s listed
  exact ⟨_, _, _, _, _, _, _, _, record, ⟨_, expr, union, _, opens⟩, there, back⟩

theorem former_inside {n : Nat} {x : MemData} (at_ : T.members[n]? = some x)
    (arrays : Arrays.checkInventory key = true) (get : Arrays.checkGet key = true)
    {arena : Nat → Vector F 8} (replay : SetupReplay arena params log) :
    SlotInside log events r T x.slot x.type := by
  have header := header_checked checked
  obtain ⟨i, ra, own, block, first, position⟩ :=
    member_placed s.batch checked h tables (List.getElem?_eq_some_iff.mp at_).1
  have live := own.active
  have slot := (original_former s.batch checked s.compress replay h tables arrays get live block first).slot_eq
    (.former (x := x) (by rw [position]; exact at_))
  have root := live.request (bus := 411) (message := [c 67, c 118] ++ digest 241 ++ [c 56])
    (List.mem_append_left _ (by decide))
  simp only [List.map_append, List.map_cons, List.map_nil, digest_total, total, block, first] at root
  exact slot_inside s (carries_of_row s.batch rows (p := typePart) (by simp [parts]) rfl own)
    (q := formerPart) (by simp [typePart])
    (root_opens s.batch checked s.compress h tables (rowDigest_length _ _) root)
    (live.record (bus := 7) (start := 74) (width := 24) (List.mem_append_left _ (by decide))) slot
    (member_slot s.batch header h tables at_).2

theorem ctor_inside {t n : Nat} {x : MemData} {y : CtorData} (at_ : T.members[t]? = some x)
    (ctorAt : x.ctors[n]? = some y) : SlotInside log events r T y.slot y.type := by
  have header := header_checked checked
  obtain ⟨i, ra, own, block, first, position, ordinal⟩ :=
    ctor_placed s.batch checked h tables at_ (List.getElem?_eq_some_iff.mp ctorAt).1
  have live := own.active
  have read := live.request (bus := 227) (message := [c 67, c 116, c 128, c 134, c 74, c 149, c 98, c 107])
    (List.mem_append_left _ (by decide))
  have root := live.request (bus := 411) (message := [c 67, c 116] ++ digest 263 ++ [c 56])
    (List.mem_append_left _ (by decide))
  simp only [List.map_append, List.map_cons, List.map_nil, digest_total, total, block, first] at read root
  obtain ⟨x', y', at', ctorAt', slot, _⟩ := tables.ctor_read s.batch header h read
  rw [position, at_] at at'
  cases at'
  rw [ordinal, ctorAt] at ctorAt'
  cases ctorAt'
  exact slot_inside s (carries_of_row s.batch rows (p := ctorRowPart) (by simp [parts]) rfl own)
    (q := ctorPart) (by simp [ctorRowPart])
    (root_opens s.batch checked s.compress h tables (rowDigest_length _ _) root)
    (live.record (bus := 7) (start := 74) (width := 24) (List.mem_append_left _ (by decide))) slot.symm
    (Nested.Header.ctor_facts s.batch header h tables at_ ctorAt).slot

theorem recursor_inside {n : Nat} {x : RecData} (at_ : T.recs[n]? = some x) :
    SlotInside log events r T x.slot x.type := by
  have header := header_checked checked
  obtain ⟨i, ra, ⟨own, block, first, position⟩ | ⟨own, block, first, position⟩⟩ :=
    recursor_placed s.batch checked h tables (List.getElem?_eq_some_iff.mp at_).1
  · have live := own.active
    have read := live.request (bus := 228)
      (message := [c 67, c 118, c 121, c 184, c 178, c 208, c 181, c 211, c 166, c 169])
      (List.mem_append_left _ (by decide))
    have root := live.request (bus := 411) (message := [c 67, c 118] ++ digest 241 ++ [c 56])
      (List.mem_append_left _ (by decide))
    simp only [List.map_append, List.map_cons, List.map_nil, digest_total, total, block, first] at read root
    obtain ⟨x', at', slot, _⟩ := tables.rec_read s.batch header h read
    rw [position, at_] at at'
    cases at'
    exact slot_inside s (carries_of_row s.batch rows (p := typePart) (by simp [parts]) rfl own)
      (q := recursorPart) (by simp [typePart])
      (root_opens s.batch checked s.compress h tables (rowDigest_length _ _) root)
      (live.record (bus := 7) (start := 184) (width := 24) (List.mem_append_left _ (by decide))) slot.symm
      (recursor_slot s.batch header h tables at_)
  · have live := own.active
    have read := live.request (bus := 228)
      (message := [c 67, c 107, c 110, c 176, c 167, c 203, c 170, c 209, c 155, c 158])
      (List.mem_append_left _ (by decide))
    have root := live.request (bus := 411) (message := [c 67, c 107] ++ digest 239 ++ [c 56])
      (List.mem_append_left _ (by decide))
    simp only [List.map_append, List.map_cons, List.map_nil, digest_total, total, block, first] at read root
    obtain ⟨x', at', slot, _⟩ := tables.rec_read s.batch header h read
    rw [position, at_] at at'
    cases at'
    exact slot_inside s (carries_of_row s.batch rows (p := auxPart) (by simp [parts]) rfl own)
      (q := auxiliaryPart) (by simp [auxPart])
      (root_opens s.batch checked s.compress h tables (rowDigest_length _ _) root)
      (live.record (bus := 7) (start := 176) (width := 24) (List.mem_append_left _ (by decide))) slot.symm
      (recursor_slot s.batch header h tables at_)

/-- The right side of every rule, original or auxiliary. -/
theorem rule_inside {i n : Nat} {x : RecData} {y : RuleData} (at_ : T.recs[i]? = some x)
    (ruleAt : x.rules[n]? = some y) : ∃ set, Inside log events r T y.rhs set := by
  have header := header_checked checked
  obtain ⟨p, ra, ⟨own, block, first, position, ordinal⟩ | ⟨own, block, first, position, ordinal⟩⟩ :=
    rule_placed s.batch checked h tables at_ (List.getElem?_eq_some_iff.mp ruleAt).1
  · have live := own.active
    have read := live.request (bus := 229) (message := [c 67, c 116, c 128, c 134, c 74, c 152, c 242, c 119])
      (List.mem_append_left _ (by decide))
    have root := live.request (bus := 411) (message := [c 67, c 116] ++ digest 263 ++ [c 56])
      (List.mem_append_left _ (by decide))
    simp only [List.map_append, List.map_cons, List.map_nil, digest_total, total, block, first] at read root
    obtain ⟨x', y', at', ruleAt', _, _, rhs, _⟩ := tables.rule_read s.batch header h read
    rw [position, at_] at at'
    cases at'
    rw [ordinal, ruleAt] at ruleAt'
    cases ruleAt'
    have carries := carries_of_row s.batch rows (p := ctorRowPart) (by simp [parts]) rfl own
    rw [rhs]
    exact ⟨_, _, carries.expr (id := 242) (start := 243) (by simp [ctorRowPart, Part.reads]),
      carries.union (set := 250) (by simp [ctorRowPart, Part.reads]), _,
      root_opens s.batch checked s.compress h tables (rowDigest_length _ _) root⟩
  · have live := own.active
    have read := live.request (bus := 229) (message := [c 67, c 98, c 110, c 116, c 74, c 131, c 221, c 101])
      (by decide)
    have root := live.request (bus := 411) (message := [c 67, c 98] ++ digest 242 ++ [c 56]) (by decide)
    simp only [List.map_append, List.map_cons, List.map_nil, digest_total, total, block, first] at read root
    obtain ⟨x', y', at', ruleAt', _, _, rhs, _⟩ := tables.rule_read s.batch header h read
    rw [position, at_] at at'
    cases at'
    rw [ordinal, ruleAt] at ruleAt'
    cases ruleAt'
    have carries := carries_of_row s.batch rows (p := rulePart) (by simp [parts]) rfl own
    rw [rhs]
    exact ⟨_, _, carries.expr (id := 221) (start := 222) (by simp [rulePart, Part.reads]),
      carries.union (set := 229) (by simp [rulePart, Part.reads]), _,
      root_opens s.batch checked s.compress h tables (rowDigest_length _ _) root⟩

end

end VLean.K.AxiomSets.NestedSupport
