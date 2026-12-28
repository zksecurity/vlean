import Proof.K.Judgment.Rule

/-! Route a ConstValue request to the evaluated import or definition row
that answers it. The import must open the value hash. The definition
supplies a positive rank and a slot record at that rank. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Delta

open Swirl Expressions
open private enablesRank active_rank_gate from Proof.K.Ranks.Provider
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

def importValue : Interaction := ⟨25, [c 1, c 5, k 0], .neg (c 164), 0⟩
def definitionValue : Interaction := ⟨25, [c 30, c 34, c 91], .neg (c 240), 0⟩

private def importRequirements : List Requirement :=
  [.request 7 (List.range' 1 24) (c 0),
   .request 41 (1 :: List.range' 148 8) (c 0),
   .request 29 (5 :: List.range' 68 8) (c 163),
   equalWhen 163 6 (k 1)]

private def definitionRequirements : List Requirement :=
  [.request 7 (List.range' 30 24) (c 0), equalWhen 0 31 (k 1), equalWhen 0 35 (k 1),
   equalWhen 0 37 (c 91),
   .split (c 0) (c 91) 92 93, .split (c 0) (.add (k (-1)) (c 91)) 94 95]

private def importMatches (a : Air) (it : Interaction) : Bool :=
  a.id == 51 && it == importValue && decide (a.interactions[19]? = some it) &&
    enablesRank a (c 0) 164 && enablesRank a (c 163) 164 &&
    importRequirements.all (Requirement.matches a)

private def definitionMatches (a : Air) (it : Interaction) : Bool :=
  a.id == 202 && it == definitionValue && decide (a.interactions[47]? = some it) &&
    enablesRank a (c 0) 240 && definitionRequirements.all (Requirement.matches a)

/-- Every bus 25 interaction is a bit-count request or an exact provider
register, with checks for the requests and rank constraints used on that row. -/
def checkValueProviders (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a => a.interactions.all fun it =>
    it.bus != 25 || (if it.weight == 1 then Range.requestCountBit a.zeros it.count
      else importMatches a it || definitionMatches a it)

/-- The answering register, its concrete checked row, and its matched
signed contribution to the requested bus message. -/
structure ValueRow (key : OracleCircuit) (params : Array F) (events : List Event)
    (air reg : Nat) (it : Interaction) (a : Air) (r : Frame) (out : List Event)
    (slot value rank : F) : Prop where
  member : a ∈ key.circuit.airs
  airId : a.id = air
  register : a.interactions[reg]? = some it
  accepted : row a params r = some out
  included : ∀ e ∈ out, e ∈ events
  matched : ∃ m : F, m ≠ 0 ∧ m ≠ 1 ∧ emit params r it = ((25, [slot, value, rank]), m)
  live : cell r.cur 0 = 1

structure ImportedValue (key : OracleCircuit) (params : Array F) (events : List Event)
    (slot value : F) (a : Air) (r : Frame) (out : List Event) : Prop where
  source : ValueRow key params events 51 19 importValue a r out slot value 0
  slotRecord : ((7, slot :: L.cols r.cur 2 23), (1 : F)) ∈ events
  importCore : ((41, slot :: L.cols r.cur 148 8), (1 : F)) ∈ events
  valueHash : ((29, value :: L.cols r.cur 68 8), (1 : F)) ∈ events
  hasValue : cell r.cur 6 = 1

structure LocalValue (key : OracleCircuit) (params : Array F) (events : List Event)
    (slot value rank : F) (a : Air) (r : Frame) (out : List Event) : Prop where
  source : ValueRow key params events 202 47 definitionValue a r out slot value rank
  slotRecord : ((7, slot :: L.cols r.cur 31 23), (1 : F)) ∈ events
  kind : cell r.cur 31 = 1
  hasValue : cell r.cur 35 = 1
  slotRank : cell r.cur 37 = rank
  positive : 0 < rank.val
  bounded : rank.val < 2 ^ 28

variable {key : OracleCircuit} {params : Array F} {events out : List Event}
  {a : Air} {r : Frame} {it : Interaction} {slot value rank m : F}

private theorem import_of_match (member : a ∈ key.circuit.airs)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (bounds : Range.LookupBounds events) (ok : importMatches a it = true)
    (eq : emit params r it = ((25, [slot,value,rank]), m)) (nz : m ≠ 0) (no : m ≠ 1) :
    rank = 0 ∧ ImportedValue key params events slot value a r out := by
  simp only [importMatches, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨air, rfl⟩, reg⟩, gate⟩, bind⟩, requirements⟩ := ok
  have mass : -cell r.cur 164 = m := congrArg Prod.snd eq
  have nonzero : -cell r.cur 164 ≠ 0 := mass ▸ nz
  have live := active_rank_gate gate accepted nonzero
  have on := active_rank_gate bind accepted nonzero
  have msg := congrArg (fun e : Event => e.1.2) eq
  simp only [emit, importValue, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
  obtain ⟨slotEq, valueEq, rfl⟩ := msg
  have checked := Checked.of_row bounds accepted included live
    (by decide : importRequirements.all Requirement.current = true) requirements rfl
  refine ⟨rfl, ⟨⟨member, air, reg, accepted, included, ⟨m, nz, no, eq⟩, live⟩, ?_, ?_, ?_, ?_⟩⟩
  · have sent := checked.requestAt (bus := 7) (cols := List.range' 1 24) (gate := c 0)
      (by decide) live
    change ((7, cell r.cur 1 :: L.cols r.cur 2 23), (1 : F)) ∈ events at sent
    rwa [slotEq] at sent
  · have sent := checked.requestAt (bus := 41) (cols := 1 :: List.range' 148 8) (gate := c 0)
      (by decide) live
    change ((41, cell r.cur 1 :: L.cols r.cur 148 8), (1 : F)) ∈ events at sent
    rwa [slotEq] at sent
  · have sent := checked.requestAt (bus := 29) (cols := 5 :: List.range' 68 8) (gate := c 163)
      (by decide) on
    change ((29, cell r.cur 5 :: L.cols r.cur 68 8), (1 : F)) ∈ events at sent
    rwa [valueEq] at sent
  · exact checked.equalAt (col := 6) (rhs := k 1) (by decide) on

private theorem definition_of_match (member : a ∈ key.circuit.airs)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (bounds : Range.LookupBounds events) (ok : definitionMatches a it = true)
    (eq : emit params r it = ((25, [slot,value,rank]), m)) (nz : m ≠ 0) (no : m ≠ 1) :
    LocalValue key params events slot value rank a r out := by
  simp only [definitionMatches, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨air, rfl⟩, reg⟩, gate⟩, requirements⟩ := ok
  have mass : -cell r.cur 240 = m := congrArg Prod.snd eq
  have live := active_rank_gate gate accepted (mass ▸ nz)
  have msg := congrArg (fun e : Event => e.1.2) eq
  simp only [emit, definitionValue, List.map_cons, List.map_nil, total, List.cons.injEq,
    and_true] at msg
  have checked := Checked.of_row bounds accepted included live
    (by decide : definitionRequirements.all Requirement.current = true) requirements rfl
  have rankBound := checked.splitAt (gate := c 0) (value := c 91) (lo := 92) (hi := 93)
    (by decide) live
  have difference := checked.splitAt (gate := c 0) (value := .add (k (-1)) (c 91))
    (lo := 94) (hi := 95) (by decide) live
  have positive := (Range.lt28 (show (0 : F).val < 2 ^ 28 by decide) rankBound difference
    (by simp only [total]; grind)).1
  refine ⟨⟨member, air, reg, accepted, included, ⟨m, nz, no, eq⟩, live⟩, ?_,
    checked.equalAt (col := 31) (rhs := k 1) (by decide) live,
    checked.equalAt (col := 35) (rhs := k 1) (by decide) live, ?_, ?_, ?_⟩
  · have sent := checked.requestAt (bus := 7) (cols := List.range' 30 24) (gate := c 0)
      (by decide) live
    change ((7, cell r.cur 30 :: L.cols r.cur 31 23), (1 : F)) ∈ events at sent
    rwa [msg.1] at sent
  · exact (checked.equalAt (col := 37) (rhs := c 91) (by decide) live).trans msg.2.2
  · change 0 < (cell r.cur 91).val at positive
    rwa [msg.2.2] at positive
  · change (cell r.cur 91).val < 2 ^ 28 at rankBound
    rwa [msg.2.2] at rankBound

/-- A unit ConstValue request is matched within the evaluation. The bus
guard rules out every request register as the source of the matching count. -/
theorem value_provider {pvs : List (Array F)} {heights : List (Option Nat)}
    {traces : List (Option Trace)} (batch : Batch key params pvs heights traces events)
    (inventory : checkValueProviders key = true)
    (sent : ((25, [slot,value,rank]), (1 : F)) ∈ events) :
    (rank = 0 ∧ ∃ a r out, ImportedValue key params events slot value a r out) ∨
      ∃ a r out, LocalValue key params events slot value rank a r out := by
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  obtain ⟨_, balanced, boundaryBus⟩ := batch.balance
  obtain ⟨m, matched, nz, no⟩ :=
    Stores.match_local balanced (Generated.event_bound layout batch.evaluation)
      boundaryBus (by decide) sent
  obtain ⟨_, a, trace, pv, j, out, it, airAt, traceAt, pvAt, hj, accepted, reg, eq⟩ :=
    Stores.event_origin batch.evaluation matched
  obtain ⟨out', accepted', included⟩ :=
    Range.evaluated_row batch.evaluation airAt traceAt pvAt hj
  cases Option.some.inj (accepted'.symm.trans accepted)
  have member := List.mem_of_getElem? airAt
  have checked := List.all_eq_true.mp (List.all_eq_true.mp inventory a member) it reg
  have bus : it.bus = 25 := congrArg (fun e : Event => e.1.1) eq
  simp only [bus, bne_self_eq_false, Bool.false_or] at checked
  split at checked
  · have bit := Range.requestCountBit_sound checked (row_total accepted).1
    rw [show total params (frameAt trace pv j) it.count = m from congrArg Prod.snd eq] at bit
    exact (bit.elim nz no).elim
  · rcases Bool.or_eq_true_iff.mp checked with imported | localDef
    · obtain ⟨zero, source⟩ := import_of_match member accepted included batch.bounds imported eq nz no
      exact .inl ⟨zero, _, _, _, source⟩
    · exact .inr ⟨_, _, _, definition_of_match member accepted included batch.bounds localDef eq nz no⟩

end VLean.K.Judgment.Delta
