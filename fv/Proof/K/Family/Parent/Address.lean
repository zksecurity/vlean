import Proof.K.Family.Parent.Interface
import Proof.K.Family.Direct.Commitment
import Proof.K.Slot.CtorPositions

/-! The address block of a member of an admitted family.

A row that admits an inductive type or a constructor computes the address of
its slot from the role, the two indices and the root of the block. The address
commits to these with the tag 54. The committed payload is the root itself for
a private member. For a public member it binds the root to the interface root of
the admission rank, with the tag 58. Two members with the same rank, root and
privacy flag therefore have the same payload. -/

set_option autoImplicit false
namespace VLean.K.Family.Parent
open Swirl J0 Expressions ExportCore GroupedExport
open LevelNorm (Member on eq need)
open Judgment.Normal (Active)
open Nested.Header (contains)
open Nested.Publication (digest digest_total headerCall logged_header copies copied setup_bound flag_unique)
open Direct (setupStep shifted Header headers_of_replay open_setup)

open private setup_negative from Proof.K.Nested.Publication.Address

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {r : Frame} {arena : Nat → Vector F 8}

/-! ## The columns of a block -/

/-- The registers of an address block in the rows selected by `gate`. The slot
record has its identifier in column `slot` and its other fields from `record`.
The privacy flag is at `flag` and its complement after it. The state after the
header of the bound root is at `state`. The bound root, the mask, and the state
after the address header follow in steps of eight. -/
structure Block where
  air : Nat
  gate : Nat
  slot : Nat
  record : Nat
  rank : Nat
  role : F
  member : Swirl.Expr
  ordinal : Swirl.Expr
  flag : Nat
  root : Nat
  interfaces : Nat
  state : Nat
  /-- The row starts from the setup state of the header of member zero. -/
  direct : Bool := false

def Block.opened (b : Block) : Swirl.Expr := .mul (c b.gate) (c (b.flag + 1))

def Block.address (b : Block) : Nat := if b.direct then b.state + 24 else b.state + 32

def Block.zeros (b : Block) : List Swirl.Expr :=
  [eq b.gate b.record (k (4 + b.role)), eq b.gate (b.record + 6) (c b.rank),
    on b.gate (.sub (.add (k 1) (.mul (c b.flag) (k (-1)))) (c (b.flag + 1))),
    on b.gate (.mul (c (b.flag + 1)) (.add (k (-1)) (c (b.flag + 1))))] ++
    ((List.range 8).map fun n => on b.gate (.sub (.mul (c b.flag)
      (.add (c (b.root + n)) (.mul (c (b.state + 8 + n)) (k (-1))))) (c (b.state + 16 + n)))) ++
    copies b.gate b.address (b.record + 15)

/-- The compressions of the address after the payload. -/
def Block.closing (b : Block) : List Interaction :=
  if b.direct then [setupStep (c b.gate) 14 (shifted (b.state + 8) (b.state + 16)) (b.state + 24)]
  else [headerCall b.gate [k 54, k b.role, b.member, b.ordinal, k 0, k 0, k 0, k 0] (b.state + 24),
    need b.gate 2 (digest (b.state + 24) ++ shifted (b.state + 8) (b.state + 16) ++
      (List.range 8).map fun n => .add (.mul (c (b.state + 24 + n)) (k (-1))) (c (b.state + 32 + n)))]

def Block.reads (b : Block) : List Interaction :=
  [need b.gate 7 (c b.slot :: (List.range' b.record 23).map c), need b.gate 127 [c b.slot, c b.flag],
    ⟨139, c b.rank :: digest b.interfaces, b.opened, 1⟩,
    setupStep b.opened 17 (digest b.root) b.state,
    { compressStep b.gate b.state b.interfaces (b.state + 8) with count := b.opened }] ++ b.closing

def Block.rule (b : Block) : Member where
  selector := b.gate
  bus := 0
  message := []
  zeros := b.zeros
  reads := b.reads
  splits := []
  air := b.air

/-- A direct block is the type of the only member. -/
def Block.shaped (b : Block) : Prop := b.direct = true → b.role = 0 ∧ b.member = k 0 ∧ b.ordinal = k 0

/-! ## The payload -/

/-- The payload of the address of a member of the block with this root at the
admission rank `q`. -/
def Payload (log : Log) (events : List Event) (q : F) (root : Digest) (flag : F) (payload : Digest) : Prop :=
  (flag = 1 ∧ payload = root) ∨ (flag = 0 ∧ ∃ interfaces : Digest, ((139, q :: interfaces), (1 : F)) ∈ events ∧
    Absorb log zero [[58, 0, 0, 0, 0, 0, 0, 0], root, interfaces] payload)

/-- The rank, the root and the flag determine the payload. -/
theorem Payload.unique (batch : Batch key params pvs heights traces events)
    (checked : checkInterface key = true) (header : Nested.Header.checkInventory key = true)
    (functional : Functional log) {q flag : F} {root x y : Digest}
    (left : Payload log events q root flag x) (right : Payload log events q root flag y) : x = y := by
  rcases left with ⟨rfl, rfl⟩ | ⟨rfl, d, sent, opened⟩
  · rcases right with ⟨_, rfl⟩ | ⟨zero, _⟩
    · rfl
    · exact absurd zero (by decide)
  · rcases right with ⟨one, _⟩ | ⟨_, d', sent', opened'⟩
    · exact absurd one (by decide)
    · obtain rfl := interface_unique batch checked header sent sent'
      exact Slot.CtorPositions.absorb_functional functional opened opened'

/-- The slot `id` is a member of kind `4 + role` with the last rank `q`, at
these indices of the block with this root. Its address opens to the payload of
the root. -/
structure Placed (log : Log) (traces : List (Option Trace)) (events : List Event)
    (id role q : F) (root : Digest) (member ordinal flag : F) : Prop where
  slot : ∃ u ty v hv ax tail,
    ((7, id :: (4 + role) :: u :: ty :: v :: hv :: ax :: q :: tail), (1 : F)) ∈ events
  privacy : ((127, [id, flag]), (1 : F)) ∈ events
  opened : ∃ payload : Digest, payload.length = 8 ∧ Payload log events q root flag payload ∧
    Absorb log zero [[54, role, member, ordinal, 0, 0, 0, 0], payload] (Address.read traces id)

private theorem flag_bit (b : Block) (h : Active params events b.rule r) :
    (cell r.cur b.flag = 1 ∧ cell r.cur (b.flag + 1) = 0) ∨
      (cell r.cur b.flag = 0 ∧ cell r.cur (b.flag + 1) = 1) := by
  have flip := h.poly (e := .sub (.add (k 1) (.mul (c b.flag) (k (-1)))) (c (b.flag + 1)))
    (by simp [Block.rule, Block.zeros])
  have bit := h.poly (e := .mul (c (b.flag + 1)) (.add (k (-1)) (c (b.flag + 1))))
    (by simp [Block.rule, Block.zeros])
  simp only [total] at flip bit
  rcases (babyBear_mul_eq_zero _ _).mp bit with off | on
  · exact .inl ⟨by grind, off⟩
  · exact .inr ⟨by grind, by grind⟩

/-- A row with these registers admits a member at its indices. -/
theorem Block.placed (b : Block) (shape : b.shaped) (batch : Batch key params pvs heights traces events)
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (h : Active params events b.rule r) :
    Placed log traces events (cell r.cur b.slot) b.role (cell r.cur b.rank) (rowDigest r b.root)
      (total params r b.member) (total params r b.ordinal) (cell r.cur b.flag) := by
  have live : cell r.cur b.gate = 1 := h.live
  have kind : cell r.cur b.record = 4 + b.role := h.column (rhs := k (4 + b.role)) (by simp [Block.rule, Block.zeros])
  have rank : cell r.cur (b.record + 6) = cell r.cur b.rank :=
    h.column (rhs := c b.rank) (by simp [Block.rule, Block.zeros])
  have read := h.request (bus := 7) (message := c b.slot :: (List.range' b.record 23).map c)
    (by simp [Block.rule, Block.reads])
  simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, total, Nat.add_assoc,
    Nat.reduceAdd, kind, rank] at read
  have stored : Address.read traces (cell r.cur b.slot) = rowDigest r b.address := by
    have copy : rowDigest r b.address = rowDigest r (b.record + 15) :=
      copied live fun e mem => h.zero (by simp only [Block.rule, Block.zeros, List.mem_append]; exact .inr mem)
    rw [Address.read_slot batch read, copy]
    simp [rowDigest, List.range_succ, Nat.add_assoc]
  refine ⟨⟨_, _, _, _, _, _, read⟩, ?_, ?_⟩
  · exact h.request (bus := 127) (message := [c b.slot, c b.flag]) (by simp [Block.rule, Block.reads])
  have mask : ∀ n < 8, cell r.cur (b.state + 16 + n) =
      cell r.cur b.flag * (cell r.cur (b.root + n) + cell r.cur (b.state + 8 + n) * (-1)) := by
    intro n hn
    have z := h.poly (e := .sub (.mul (c b.flag)
      (.add (c (b.root + n)) (.mul (c (b.state + 8 + n)) (k (-1))))) (c (b.state + 16 + n)))
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr hn))))
    simp only [total] at z
    grind
  let payload := (shifted (b.state + 8) (b.state + 16)).map (total params r)
  have width : payload.length = 8 := by simp [payload, shifted]
  refine ⟨payload, width, ?_, ?_⟩
  · rcases flag_bit b h with ⟨on, _⟩ | ⟨off, opened⟩
    · refine .inl ⟨on, ?_⟩
      simp only [payload, shifted, rowDigest, List.map_map, Function.comp_def, total]
      refine List.map_congr_left fun n hn => ?_
      rw [mask n (List.mem_range.mp hn), on]
      grind
    · have counted : total params r b.opened = 1 := by
        simp only [Block.opened, total, live, opened, Fin.one_mul]
      have plain : payload = rowDigest r (b.state + 8) := by
        simp only [payload, shifted, rowDigest, List.map_map, Function.comp_def, total]
        refine List.map_congr_left fun n hn => ?_
        rw [mask n (List.mem_range.mp hn), off]
        grind
      refine .inr ⟨off, rowDigest r b.interfaces, ?_, ?_⟩
      · have sent := h.send (it := ⟨139, c b.rank :: digest b.interfaces, b.opened, 1⟩)
          (by simp [Block.rule, Block.reads])
        simpa only [emit, List.map_cons, digest_total, total, counted] using sent
      have header : Header params log 17 [58, 0, 0, 0, 0, 0, 0, 0] :=
        ⟨setup_bound replay, fun i hi => by
          simpa only [show 16 * 17 + (2 * i + 1) = 272 + 1 + 2 * i by omega,
            show 16 * 17 + 2 * i = 272 + 2 * i by omega] using setup_negative replay i hi⟩
      have first := open_setup header compress (by simp [digest, Limbs.exprs]) counted
        (h.send (it := setupStep b.opened 17 (digest b.root) b.state) (by simp [Block.rule, Block.reads]))
      rw [digest_total] at first
      have second := logged_compressStep (gate := b.gate) (left := b.state) (right := b.interfaces)
        (out := b.state + 8) compress live (by
          have sent := h.send (it := { compressStep b.gate b.state b.interfaces (b.state + 8) with
            count := b.opened }) (by simp [Block.rule, Block.reads])
          simpa only [emit, compressStep, counted, total, live] using sent)
      rw [plain]
      exact Literals.absorb_snoc first second
  · rw [stored]
    have closing : ∀ it ∈ b.closing, emit params r it ∈ events := fun it mem =>
      h.send (List.mem_append_right _ mem)
    unfold Block.closing at closing
    unfold Block.address
    cases direct : b.direct with
    | true =>
      obtain ⟨role, member, ordinal⟩ := shape direct
      simp only [direct, ite_true, List.mem_singleton, forall_eq] at closing
      rw [role, member, ordinal]
      exact open_setup (headers_of_replay replay).former compress (by simp [shifted])
        (show total params r (c b.gate) = 1 from live) closing
    | false =>
      simp only [direct, Bool.false_eq_true, ite_false] at closing ⊢
      have first := logged_header (by rfl) compress live (closing _ List.mem_cons_self)
      have sent := closing _ (List.mem_cons_of_mem _ List.mem_cons_self)
      let raw := (List.range 8).map fun n =>
        cell r.cur (b.state + 24 + n) * (-1) + cell r.cur (b.state + 32 + n)
      have event : ((2, rowDigest r (b.state + 24) ++ payload ++ raw), (1 : F)) ∈ events := by
        simpa only [emit, need, List.map_append, digest_total, List.map_map, Function.comp_def, total,
          live, raw, payload] using sent
      have call := compress _ _ _ (by simp [rowDigest]) width (by simp [raw]) event
      have feed : List.zipWith (· + ·) raw (rowDigest r (b.state + 24)) = rowDigest r (b.state + 32) := by
        apply List.ext_getElem (by simp [raw, rowDigest])
        intro j _ _
        simp only [raw, rowDigest, List.getElem_zipWith, List.getElem_map, List.getElem_range]
        grind
      rw [feed] at call
      exact .step first (.step call .done)

/-! ## The pair of a type and its constructor -/

/-- The slot `parent` is an inductive type and the slot `id` is one of its
constructors, both with the last rank `q`. Their addresses open to one member
index and one payload. -/
structure Paired (log : Log) (traces : List (Option Trace)) (events : List Event)
    (id parent q : F) : Prop where
  former : ∃ u ty v hv ax tail,
    ((7, parent :: 4 :: u :: ty :: v :: hv :: ax :: q :: tail), (1 : F)) ∈ events
  ctor : ∃ u ty v hv ax tail, ((7, id :: 5 :: u :: ty :: v :: hv :: ax :: q :: tail), (1 : F)) ∈ events
  opened : ∃ (member ordinal : F) (payload : Digest), payload.length = 8 ∧
    Absorb log zero [[54, 0, member, 0, 0, 0, 0, 0], payload] (Address.read traces parent) ∧
    Absorb log zero [[54, 1, member, ordinal, 0, 0, 0, 0], payload] (Address.read traces id)

/-- A type and a constructor of one block that are placed at the same rank,
root and member index form a pair. -/
theorem paired_of_placed (batch : Batch key params pvs heights traces events)
    (checked : checkInterface key = true) (header : Nested.Header.checkInventory key = true)
    (functional : Functional log) {id parent q member ordinal flag : F} {root : Digest}
    (former : Placed log traces events parent 0 q root member 0 flag)
    (ctor : Placed log traces events id 1 q root member ordinal flag) :
    Paired log traces events id parent q := by
  obtain ⟨x, width, left, openedX⟩ := former.opened
  obtain ⟨y, _, right, openedY⟩ := ctor.opened
  obtain rfl := left.unique batch checked header functional right
  exact ⟨former.slot, ctor.slot, member, ordinal, x, width, openedX, openedY⟩

end VLean.K.Family.Parent
