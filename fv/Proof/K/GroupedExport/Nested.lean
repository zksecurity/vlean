import Proof.K.GroupedExport.Chain

/-! Recursors of a nested block. A recursor's row of AIR 242 computes the
head of its interface and starts bus 413. Each rule row absorbs one rule
digest and counts it. The recursor's row requests the state after the
last rule.

The fixed fields of bus 413 are the block, the family, the member and
the offset of its rules. They do not include the recursor's Slot index.
A head with the same fields is therefore the provider's own head only if
one row per member computes it. This file proves the opening relative to
the row that computed the head, and the provider's own arity and type
under that uniqueness. `Heads` proves the uniqueness from the name of
the recursor. -/

set_option autoImplicit false
namespace VLean.K.GroupedExport.Nested
open Swirl J0 Expressions ExportCore

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- A selector of AIR 242 that computes a recursor head. The message
holds the block in column 67, then the family, the member, a zero rule
count and the rule offset, followed by a copy of the state after the
type. -/
structure Start where
  gate : Nat
  family : Nat
  member : Nat
  rules : Nat
  first : Nat
  slot : Nat
  address : Nat
  head : Plan

def Start.provider (s : Start) : Interaction :=
  ⟨413, [c 67, c s.family, c s.member, k 0, c s.rules] ++ (Limbs.row s.first).exprs,
    .neg (c s.gate), 1⟩

def Start.check (s : Start) (a : Air) : Bool :=
  s.head.tag == 70 && s.head.head a s.gate &&
  Address.tied a (c s.gate) (Limbs.row s.first).exprs (Limbs.row (s.head.state + 16)).exprs &&
  a.interactions.any (fun slot => bindsSlot a s.gate s.slot s.head.arity s.head.typeIndex slot &&
    Address.tied a (c s.gate) (Limbs.row s.address).exprs (slot.message.drop 16))

def Start.site (s : Start) : Site := ⟨242, s.gate, s.provider, s.check⟩

/-- The recursor of an original member, and an auxiliary recursor. -/
def starts : List Start :=
  [⟨52, 118, 121, 160, 313, 184, 399,
      ⟨70, 1881, 186, [c 142, c 178, c 136, c 139, k 0, c 181], 289, 192, 187, 281, 1880⟩⟩,
   ⟨53, 107, 110, 149, 295, 176, 392,
      ⟨70, 2009, 178, [c 131, c 167, c 125, c 128, k 0, c 170], 271, 184, 179, 263, 2008⟩⟩]

/-- A selector of AIR 242 that absorbs one rule. The provided state is a
copy of the compression's output. -/
structure Shape where
  gate : Nat
  family : Nat
  member : Nat
  index : Nat
  rules : Nat
  left : Nat
  rule : Nat
  out : Nat
  next : Nat
  lo : Nat
  hi : Nat

def Shape.request (s : Shape) : Interaction :=
  ⟨413, [c 67, c s.family, c s.member, c s.index, c s.rules] ++ (Limbs.row s.left).exprs,
    c s.gate, 1⟩

def Shape.provider (s : Shape) : Interaction :=
  ⟨413, [c 67, c s.family, c s.member, .add (k 1) (c s.index), c s.rules] ++
    (Limbs.row s.next).exprs, .neg (c s.gate), 1⟩

def Shape.check (s : Shape) (a : Air) : Bool :=
  stepRegisters a s.request s.gate s.left s.rule s.out &&
  Address.tied a (c s.gate) (Limbs.row s.next).exprs (Limbs.row s.out).exprs &&
  Range.splitMatches a (c s.gate) (c s.index) (c s.lo) (c s.hi)

def Shape.site (s : Shape) : Site := ⟨242, s.gate, s.provider, s.check⟩

def shapes : List Shape :=
  [⟨54, 116, 128, 134, 176, 314, 306, 322, 330, 135, 136⟩,
   ⟨55, 98, 110, 116, 155, 293, 285, 301, 309, 117, 118⟩]

def sites : List Site := starts.map Start.site ++ shapes.map Shape.site

/-- The recursor's row requests the state after its last rule. -/
def ending : Nat → Nat → Option Ending
  | 242, 1905 => some ⟨⟨413, [c 67, c 118, c 121, c 181, c 160] ++ (Limbs.row 321).exprs,
      c 52, 1⟩, 5, 186, 187⟩
  | 242, 2039 => some ⟨⟨413, [c 67, c 107, c 110, c 170, c 149] ++ (Limbs.row 303).exprs,
      c 53, 1⟩, 5, 178, 179⟩
  | _, _ => none

def keyed (e : Ending) (_ : Route) : Bool := e.request.bus == 413

def checkInventory (key : OracleCircuit) : Bool :=
  checkBus 413 sites key && checkEndings ending keyed key

/- Executable check against the decoded production fixture. -/
#guard Generated.candidateCircuit.any checkInventory

/- The heads are the plans of the two providers, and the endings use
the plans' columns. -/
example : starts.all (fun s => s.head.tag == 70 && s.head.fields.length == 6) = true := by decide

example : (plan 242 1905).any (fun p => p.arity == 186 && p.typeIndex == 187 && p.state == 289 &&
    p.typeDigest == 281 && p.header == 1881 && p.name == 192 && p.hash == 1880) = true := by
  decide

example : (plan 242 2039).any (fun p => p.arity == 178 && p.typeIndex == 179 && p.state == 271 &&
    p.typeDigest == 263 && p.header == 2009 && p.name == 184 && p.hash == 2008) = true := by
  decide

def fixed (m : List F) : List F := m.take 3 ++ (m.drop 4).take 1
def rank (m : List F) : Nat := (m.getD 3 0).val
def state (m : List F) : Digest := m.drop 5

/-- The block, family, member and rule offset of a head row. -/
def Start.key (s : Start) (r : Frame) : List F :=
  [cell r.cur 67, cell r.cur s.family, cell r.cur s.member, cell r.cur s.rules]

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {a : Air} {r : Frame} {out : List Event}

theorem tied_digest {gate left right : Nat}
    (tied : Address.tied a (c gate) (Limbs.row left).exprs (Limbs.row right).exprs = true)
    (accepted : row a params r = some out) (live : cell r.cur gate = 1) :
    rowDigest r left = rowDigest r right := by
  have eq := Address.tied_sound (row_total accepted).1
    (show total params r (c gate) = 1 from live) tied
  simpa only [rowDigest, Limbs.exprs, List.map_map, Function.comp_def, total] using eq

/-- A message on bus 413 starts a chain, or follows the requested message
of the previous rule index by one rule. -/
theorem step (batch : Batch key params pvs heights traces events)
    (guard : checkBus 413 sites key = true) (compress : UnitCompressLogged log events)
    (message : List F) (sent : ((413, message), (1 : F)) ∈ events) :
    (∃ s ∈ starts, Origin key params events s.site message) ∨
      ∃ prior rule, ((413, prior), (1 : F)) ∈ events ∧ rank prior < rank message ∧
        fixed prior = fixed message ∧ (⟨state prior, rule, state message⟩ : Call) ∈ log := by
  obtain ⟨s, listed, a, r, out, answer, eq⟩ := site_of_request batch guard (by decide) sent
  rcases List.mem_append.mp listed with first | later
  · obtain ⟨st, known, rfl⟩ := List.mem_map.mp first
    exact .inl ⟨st, known, a, r, out, answer, eq⟩
  obtain ⟨shape, _, rfl⟩ := List.mem_map.mp later
  right
  have inv : shape.check a = true := answer.checked
  simp only [Shape.check, Bool.and_eq_true] at inv
  obtain ⟨⟨registers, tied⟩, split⟩ := inv
  have live : cell r.cur shape.gate = 1 := answer.live
  obtain ⟨earlier, call⟩ := step_of_row registers answer.accepted answer.included live compress
  have bound : (cell r.cur shape.index).val < 2 ^ 28 :=
    (Range.split_of_row batch.bounds answer.accepted answer.included split live).2
  have same := tied_digest tied answer.accepted live
  have provided : message = [cell r.cur 67, cell r.cur shape.family, cell r.cur shape.member,
      1 + cell r.cur shape.index, cell r.cur shape.rules] ++ rowDigest r shape.out := by
    rw [← eq, ← same]
    simp only [Shape.site, Shape.provider, List.map_append, List.map_cons, List.map_nil, total,
      rowDigest, Limbs.exprs, List.map_map, Function.comp_def]
  have requested : shape.request.message.map (total params r) =
      [cell r.cur 67, cell r.cur shape.family, cell r.cur shape.member,
        cell r.cur shape.index, cell r.cur shape.rules] ++ rowDigest r shape.left := by
    simp only [Shape.request, List.map_append, List.map_cons, List.map_nil, total, rowDigest,
      Limbs.exprs, List.map_map, Function.comp_def]
  refine ⟨_, rowDigest r shape.rule, earlier, ?_, ?_, ?_⟩
  · rw [requested, provided]
    show (cell r.cur shape.index).val < (1 + cell r.cur shape.index).val
    rw [valAddOne bound]
    omega
  · rw [requested, provided]
    rfl
  · rw [requested, provided]
    exact call

variable {route : Route} {bus : Nat} {occurrence : F} {core : Digest} {e : Ending}

/-- A row that computed a recursor head with the block, family, member
and rule offset of the provider row. The exported INFO extends this head
by rules. The row reads the Slot record whose arity and type the head
uses, and the address of this record is the one that the row computes. -/
structure Source (key : OracleCircuit) (log : Log) (events : List Event) (params : Array F)
    (fields : List F) (info : Digest) (s : Start) (r0 : Frame) : Prop where
  row : ∃ a0 out0, Answer key params events s.site a0 r0 out0
  coordinates : s.key r0 = fields
  head : Head log events params r0 s.head
  rules : ∃ rules, Absorb log (rowDigest r0 (s.head.state + 16)) rules info
  slot : ∃ (kind : F) (rest : List F), ((7, cell r0.cur s.slot :: kind ::
    cell r0.cur s.head.arity :: cell r0.cur s.head.typeIndex :: rest), (1 : F)) ∈ events ∧
    rest.drop 12 = rowDigest r0 s.address

/-- The exported INFO of a nested recursor is the head of some row with
the provider's coordinates, followed by rule digests. -/
theorem source_of_provider (batch : Batch key params pvs heights traces events)
    (inv : checkInventory key = true) (airMem : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (ended : ending route.air route.register = some e)
    (compress : UnitCompressLogged log events) :
    ∃ s ∈ starts, ∃ r0, Source key log events params
      (fixed (e.request.message.map (total params r))) (route.entry params r).info s r0 := by
  simp only [checkInventory, Bool.and_eq_true] at inv
  obtain ⟨checked, onBus⟩ := ending_of_provider inv.2 airMem provider ended
  obtain ⟨sent, info⟩ := Ending.sent checked provider
  rw [beq_iff_eq.mp onBus] at sent
  obtain ⟨origin, rules, ⟨s, known, a0, r0, out0, answer, eq0⟩, unchanged, chain⟩ :=
    chain_of_local rank fixed state (fun m => ∃ s ∈ starts, Origin key params events s.site m)
      (step batch inv.1 compress) sent
  have checked0 : s.check a0 = true := answer.checked
  simp only [Start.check, Bool.and_eq_true, beq_iff_eq] at checked0
  obtain ⟨⟨⟨_, headed⟩, tied⟩, bound⟩ := checked0
  have live : cell r0.cur s.gate = 1 := answer.live
  obtain ⟨slot0, mem0, both0⟩ := List.any_eq_true.mp bound
  obtain ⟨binds0, address0⟩ := Bool.and_eq_true_iff.mp both0
  obtain ⟨kind0, rest0, shape0, _, sent0⟩ :=
    slot_of_row mem0 binds0 answer.accepted answer.included live
  have stored : (rest0.map (total params r0)).drop 12 = rowDigest r0 s.address := by
    have eq := Address.tied_sound (row_total answer.accepted).1
      (show total params r0 (c s.gate) = 1 from live) address0
    rw [← List.map_drop, ← shape0, List.drop_drop, ← eq]
    simp only [rowDigest, Limbs.exprs, List.map_map, Function.comp_def, total]
  have first : state origin = rowDigest r0 (s.head.state + 16) := by
    rw [← eq0, ← tied_digest tied answer.accepted live]
    simp only [Start.site, Start.provider, List.map_append, List.map_cons, List.map_nil, total,
      rowDigest, Limbs.exprs, List.map_map, Function.comp_def]
    rfl
  have last : state (e.request.message.map (total params r)) = (route.entry params r).info := by
    rw [← info]
    have at5 : e.stateAt = 5 := by
      unfold ending at ended
      split at ended <;> first | contradiction | (cases ended; rfl)
    rw [at5]
    rfl
  rw [first, last] at chain
  refine ⟨s, known, r0, ⟨a0, out0, answer⟩, ?_,
    head_of_row headed answer.accepted answer.included live compress,
    ⟨rules, chain⟩, ⟨kind0, _, sent0, stored⟩⟩
  rw [← unchanged, ← eq0]
  rfl

private theorem head_tag {s : Start} (known : s ∈ starts) : s.head.tag = 70 := by
  have all : starts.all (fun s => s.head.tag == 70) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp all s known)

/-- If the source reads the provider row's Slot index, the head's arity
and type are those of the provider row's record. -/
theorem Source.member {fields : List F} {info : Digest} {s : Start} {r0 : Frame}
    {id kind arity typeIndex : F} {rest : List F}
    (source : Source key log events params fields info s r0)
    (batch : Batch key params pvs heights traces events) (known : s ∈ starts)
    (same : cell r0.cur s.slot = id)
    (slot : ((7, id :: kind :: arity :: typeIndex :: rest), (1 : F)) ∈ events) :
    Member log events info arity typeIndex := by
  obtain ⟨rules, chain⟩ := source.rules
  obtain ⟨kind0, rest0, slot0, _⟩ := source.slot
  rw [same] at slot0
  exact member_of_chain batch source.head (head_tag known) slot0 slot chain

/-- The exported INFO is the interface of a recursor with the arity and
the type of the source's own Slot record. -/
theorem Source.memberAt {fields : List F} {info : Digest} {s : Start} {r0 : Frame}
    (source : Source key log events params fields info s r0) (known : s ∈ starts) :
    Member log events info (cell r0.cur s.head.arity) (cell r0.cur s.head.typeIndex) := by
  obtain ⟨rules, chain⟩ := source.rules
  have opened : Opening log (rowDigest r0 (s.head.state + 16)) 70 (cell r0.cur s.head.arity)
      (rowDigest r0 s.head.typeDigest) := ⟨_, _, [], head_tag known ▸ source.head.blocks⟩
  exact ⟨70, rowDigest r0 s.head.typeDigest, by decide, opened.append chain, source.head.hash⟩

/-- One row per member computes a recursor head: every source with the
provider row's coordinates reads the provider row's Slot index. -/
def OneHead (key : OracleCircuit) (log : Log) (events : List Event) (params : Array F)
    (route : Route) (e : Ending) (r : Frame) : Prop :=
  ∀ s ∈ starts, ∀ r0,
    Source key log events params (fixed (e.request.message.map (total params r)))
      (route.entry params r).info s r0 → cell r0.cur s.slot = cell r.cur route.occurrence

/-- The provider row's Slot record for the recursor, with the exported address. -/
theorem slot_of_provider (inv : checkInventory key = true) (airMem : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (ended : ending route.air route.register = some e) :
    ∃ (kind : F) (rest : List F),
      ((7, cell r.cur route.occurrence :: kind :: cell r.cur e.arity ::
        cell r.cur e.typeIndex :: rest), (1 : F)) ∈ events ∧
      rest.drop 12 = (route.entry params r).address := by
  simp only [checkInventory, Bool.and_eq_true] at inv
  exact Ending.slot (ending_of_provider inv.2 airMem provider ended).1 provider

/-- The export of a nested recursor opens to a head followed by rules.
The arity and the type index are those of the provider row's Slot
record when one row computes the head of this member. -/
theorem member (batch : Batch key params pvs heights traces events)
    (inv : checkInventory key = true) (airMem : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (ended : ending route.air route.register = some e)
    (compress : UnitCompressLogged log events)
    (unique : OneHead key log events params route e r) :
    Member log events (route.entry params r).info (cell r.cur e.arity)
      (cell r.cur e.typeIndex) := by
  obtain ⟨s, known, r0, source⟩ := source_of_provider batch inv airMem provider ended compress
  obtain ⟨kind, rest, slot, _⟩ := slot_of_provider inv airMem provider ended
  exact source.member batch known (unique s known r0 source) slot

variable {d : Decoders} {refs : References} {Γ : Core.Families.Context}

open Core.Admission

/-- Without the uniqueness of the head row, the history must declare
the record of every row that computed a head for this member, at the
slot of the exported address. -/
theorem entryMeaning_of_sources {prior : List Declaration}
    (batch : Batch key params pvs heights traces events)
    (inv : checkInventory key = true) (airMem : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (ended : ending route.air route.register = some e)
    (compress : UnitCompressLogged log events) (good : ¬Bad log)
    (external : OpenExpr.ExternalReads d refs log traces events)
    (history : Admits prior Γ)
    (declared : ∀ s ∈ starts, ∀ r0,
      Source key log events params (fixed (e.request.message.map (total params r)))
        (route.entry params r).info s r0 →
      Declared prior (refs.slot (route.entry params r).address) (cell r0.cur s.head.arity).val
        (readExpr d traces (cell r0.cur s.head.typeIndex))) :
    Judgment.EntryMeaning Γ refs log (route.entry params r) := by
  obtain ⟨s, known, r0, source⟩ := source_of_provider batch inv airMem provider ended compress
  exact (source.memberAt known).entryMeaning_of_admits good external history
    (declared s known r0 source)

end VLean.K.GroupedExport.Nested
