import Proof.K.Slot.SourceRow
import Proof.K.Ranks.Provider
import Batteries.Tactic.OpenPrivate

/-! A rank carried by a ConstType request need not be the slot's final
rank. A family type can be visible at the beginning of its admission span,
and a nested member at a stage inside the span. Recover the exact supporting
requests in those cases. -/

set_option autoImplicit false
namespace VLean.K.Slot
open Swirl Expressions
open private enablesRank active_rank_gate from Proof.K.Ranks.Provider

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

private def agrees (a : Air) (gate left right : Swirl.Expr) : Bool :=
  left == right || a.zeros.contains (.mul gate (.sub left right)) ||
    (right == k 0 && a.zeros.contains (.mul gate left))

/-- The two staged cases have dedicated requests. Their first and last
ranks are identified by their own constraints. -/
private def stage (a : Air) (gate id kind ty finalRank rank : Swirl.Expr) : Bool :=
  (id == c 24 && rank == c 72 && agrees a gate finalRank (c 60) && agrees a gate kind (k 4) &&
   a.interactions.contains ⟨59, [k 1,c 17,rank,c 60], gate, 1⟩ &&
   a.interactions.contains ⟨67, [c 17,rank,c 60], gate, 1⟩ &&
   a.interactions.contains ⟨47, [ty,c 17,k 0], gate, 1⟩) ||
  (rank == c 49 && agrees a gate finalRank (c 46) &&
    Range.splitMatches a gate (c 43) (c 44) (c 45) &&
    Range.splitMatches a gate (c 46) (c 47) (c 48) &&
    Range.splitMatches a gate rank (c 50) (c 51) &&
    a.interactions.contains ⟨130, [c 12,id,c 43,c 46], gate, 1⟩ &&
    Range.splitMatches a gate (.add (.add (k (-1)) (.mul (c 43) (k (-1)))) rank) (c 54) (c 55) &&
    Range.splitMatches a gate (.add (.add (k (-1)) (c 46)) (.mul rank (k (-1)))) (c 56) (c 57))

def suppliesType (a : Air) (it slot : Interaction) : Bool :=
  match it.count, it.message, slot.message with
  | .neg (.cur mult), [id,u,ty,rank], ix :: kind :: arity :: t :: _ :: _ :: _ :: finalRank :: _ =>
    slot.bus == 7 && ix == id && t == ty && enablesRank a slot.count mult &&
      agrees a slot.count arity u &&
      (agrees a slot.count finalRank rank || stage a slot.count id kind ty finalRank rank)
  | _, _, _ => false

def checkTypes (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a => a.interactions.all fun it =>
    it.bus != 24 || (if it.weight == 1 then Range.requestCountBit a.zeros it.count
      else a.interactions.any (suppliesType a it))

/-- An earlier type can come only from the actual family or nested-stage
premises. Nested stages lie strictly inside the block interval. -/
inductive Available (events : List Event) (id kind ty finalRank rank : F) : Prop where
  | atSlot (same : finalRank = rank)
  | family (block : F) (inductiveKind : kind = 4)
      (span : ((59, [1,block,rank,finalRank]), (1 : F)) ∈ events)
      (done : ((67, [block,rank,finalRank]), (1 : F)) ∈ events)
      (occurs : ((47, [ty,block,0]), (1 : F)) ∈ events)
  | nested (block first : F)
      (request : ((130, [block,id,first,finalRank]), (1 : F)) ∈ events)
      (lower : first.val < rank.val) (upper : rank.val < finalRank.val)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {a : Air} {r : Frame} {out : List Event} {id arity ty rank : F}
  {gate : Swirl.Expr}

private theorem agrees_eq {x y : Swirl.Expr} (accepted : row a params r = some out)
    (live : total params r gate = 1) (test : agrees a gate x y = true) :
    total params r x = total params r y := by
  simp only [agrees, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.contains_iff_mem] at test
  rcases test with (rfl | eq) | ⟨rfl, zero⟩
  · rfl
  · have z := L.row_zero accepted eq
    simp only [total, live, Fin.one_mul] at z
    grind
  · simpa only [total, live, Fin.one_mul] using L.row_zero accepted zero

private theorem stage_of_row {i kind t finalRank q : Swirl.Expr}
    (bounds : Range.LookupBounds events)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : total params r gate = 1) (check : stage a gate i kind t finalRank q = true) :
    Available events (total params r i) (total params r kind) (total params r t)
      (total params r finalRank) (total params r q) := by
  simp only [stage, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.contains_iff_mem] at check
  rcases check with family | nested
  · obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, last⟩, ind⟩, span⟩, done⟩, occurs⟩ := family
    rw [agrees_eq accepted live last]
    refine .family (cell r.cur 17) (agrees_eq accepted live ind) ?_ ?_ ?_
    · simpa only [emit, List.map_cons, List.map_nil, total, live] using
        included _ (L.row_emit accepted span)
    · simpa only [emit, List.map_cons, List.map_nil, total, live] using
        included _ (L.row_emit accepted done)
    · simpa only [emit, List.map_cons, List.map_nil, total, live] using
        included _ (L.row_emit accepted occurs)
  · obtain ⟨⟨⟨⟨⟨⟨⟨rfl, last⟩, firstSplit⟩, endSplit⟩, rankSplit⟩, sent⟩, low⟩, high⟩ := nested
    have firstBound := (Range.split_of_row bounds accepted included firstSplit live).2
    have endBound := (Range.split_of_row bounds accepted included endSplit live).2
    have rankBound := (Range.split_of_row bounds accepted included rankSplit live).2
    rw [agrees_eq accepted live last]
    refine .nested (cell r.cur 12) (cell r.cur 43) ?_ ?_ ?_
    · simpa only [emit, List.map_cons, List.map_nil, total, live] using
        included _ (L.row_emit accepted sent)
    · exact (Range.lt28 firstBound rankBound
        (Range.split_of_row bounds accepted included low live).2 (by simp only [total]; grind)).1
    · exact (Range.lt28 rankBound endBound
        (Range.split_of_row bounds accepted included high live).2 (by simp only [total]; grind)).1

/-- A matched declaration provider makes a unit read of the same slot,
arity and type. For staged types the final rank remains available. -/
def TypeRecord (events : List Event) (id arity ty rank : F) : Prop :=
  ∃ (kind value hasValue ax finalRank : F) (tail : List F),
    ((7, id :: kind :: arity :: ty :: value :: hasValue :: ax :: finalRank :: tail),
      (1 : F)) ∈ events ∧ Available events id kind ty finalRank rank

private theorem type_of_match {it slot : Interaction} {m : F}
    (bounds : Range.LookupBounds events)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (registered : slot ∈ a.interactions) (test : suppliesType a it slot = true)
    (eq : emit params r it = ((24, [id,arity,ty,rank]), m)) (nonzero : m ≠ 0) :
    TypeRecord events id arity ty rank := by
  unfold suppliesType at test
  split at test
  · rename_i mult i u t q ix kind n type value has ax finalRank tail count msg payload
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at test
    obtain ⟨⟨⟨⟨⟨bus, rfl⟩, rfl⟩, active⟩, arityEq⟩, position⟩ := test
    have mass : total params r it.count = m := congrArg Prod.snd eq
    rw [count] at mass
    have live := active_rank_gate active accepted (fun z => nonzero (mass.symm.trans z))
    have same := congrArg (fun event : Event => event.1.2) eq
    simp only [emit, msg, List.map_cons, List.map_nil, List.cons.injEq, and_true] at same
    obtain ⟨rfl, rfl, rfl, rfl⟩ := same
    have sent := included _ (L.row_emit accepted registered)
    simp only [emit, bus, payload, live, List.map_cons, agrees_eq accepted live arityEq] at sent
    refine ⟨_, _, _, _, _, _, sent, ?_⟩
    rcases position with normal | staged
    · exact .atSlot (agrees_eq accepted live normal)
    · exact stage_of_row bounds accepted included live staged
  · contradiction

theorem type_of_provider (batch : Batch key params pvs heights traces events)
    (checked : checkTypes key = true)
    (provider : Ranks.MatchedProvider key params events 24 [id,arity,ty,rank]) :
    TypeRecord events id arity ty rank := by
  obtain ⟨a, r, out, it, m, member, reg, accepted, included, eq, nz, no⟩ := provider
  have inv := List.all_eq_true.mp (List.all_eq_true.mp checked a member) it reg
  have bus : it.bus = 24 := congrArg (fun e : Event => e.1.1) eq
  simp only [bus, bne_self_eq_false, Bool.false_or] at inv
  split at inv
  · have bit := Range.requestCountBit_sound inv (row_total accepted).1
    rw [show total params r it.count = m from congrArg Prod.snd eq] at bit
    exact (bit.elim nz no).elim
  obtain ⟨slot, mem, test⟩ := List.any_eq_true.mp inv
  exact type_of_match batch.bounds accepted included mem test eq nz

/-- The slot that answers a ConstType request also has a declaration
source. The rank on the type lookup can be an intermediate stage. -/
theorem TypeRecord.source {valid : Entry → Prop} {arena : Nat → Vector F 8} {log : J0.Log}
    (record : TypeRecord events id arity ty rank)
    (batch : Batch key params pvs heights traces events) (owner : checkOwner key = true)
    (sourcesOk : checkSources key = true) (replay : ExportCore.SetupReplay arena params log)
    (compress : UnitCompressLogged log events) (good : ¬J0.Bad log)
    (prior : ImportsBacked log valid events) :
    ∃ (kind value hasValue ax finalRank : F) (tail : List F) (route : ExportCore.Route)
      (a : Air) (r : Frame) (out : List Event),
      ((7, id :: kind :: arity :: ty :: value :: hasValue :: ax :: finalRank :: tail),
        (1 : F)) ∈ events ∧
      Available events id kind ty finalRank rank ∧
      Address.read traces id = (route.entry params r).address ∧
      Entry.Opens log (route.output.read params r) (route.entry params r) ∧
      ((finalRank = 0 ∧ SourceRow key params events 27 id [] route a r out ∧ valid (route.entry params r)) ∨
       (finalRank ≠ 0 ∧ SourceRow key params events 26 id [finalRank] route a r out)) := by
  obtain ⟨_, _, _, _, _, _, sent, position⟩ := record
  obtain ⟨route, a, r, out, link⟩ := (owner_of_request batch owner sent).source
    batch sourcesOk replay compress good prior
  exact ⟨_, _, _, _, _, _, route, a, r, out, sent, position, link⟩

end VLean.K.Slot
