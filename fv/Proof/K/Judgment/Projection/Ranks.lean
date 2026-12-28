import Proof.K.Judgment.Rule
import Proof.K.CandidateSlots

/-! Rank bounds for the ranked helper buses of projection typing. A
premise of `Rule::projection_type` carries its rank in the last field and
the typing row only checks the difference to its own rank. The bound on the
requested rank comes from the provider that answers the request. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Projection
open Swirl Expressions

private def inactive (a : Air) (gate : Swirl.Expr) (mult : Nat) : Bool :=
  a.zeros.contains (.mul (.sub (.lit 1) gate) (.cur mult)) ||
  a.zeros.contains (.mul (.add (.lit 1) (.mul gate (.lit (-1)))) (.cur mult))

private def rankSplit (a : Air) (rank : Swirl.Expr) (mult : Nat) : Bool :=
  a.zeros.any fun
    | .mul gate (.sub value (.add lo (.mul hi (.lit 65536)))) =>
      value == rank && inactive a gate mult && Range.splitMatches a gate value lo hi
    | _ => false

private def rankedInteraction (a : Air) (it : Interaction) : Bool :=
  match it.count with
  | .neg (.cur mult) => it.message.getLast?.any fun rank =>
      rank == .lit 0 || rankSplit a rank mult
  | _ => Range.requestCountBit a.zeros it.count

/-- Requests on the bus have bit counts. Every provider carries either the
import rank zero or a rank split enabled by its actual multiplicity. -/
def checkRanked (key : OracleCircuit) (bus : Nat) : Bool :=
  key.circuit.airs.all fun a =>
    a.interactions.all fun it => it.bus != bus || rankedInteraction a it

/-- The recursor, declaration data, projection result and projection guard buses. -/
def rankedBuses : List Nat := [81, 83, 84, 85, 88, 158]

def checkRanks (key : OracleCircuit) : Bool :=
  rankedBuses.all (checkRanked key)

#guard Generated.candidateCircuit.any checkRanks

private theorem rankSplit_sound {a : Air} {rank : Swirl.Expr} {mult : Nat}
    {params : Array F} {r : Frame} {out events : List Event}
    (checked : rankSplit a rank mult = true) (accepted : row a params r = some out)
    (included : ∀ e ∈ out, e ∈ events) (bounds : Range.LookupBounds events)
    (nonzero : cell r.cur mult ≠ 0) : (total params r rank).val < 2 ^ 28 := by
  obtain ⟨z, _, shape⟩ := List.any_eq_true.mp checked
  split at shape
  · simp only [Bool.and_eq_true, beq_iff_eq] at shape
    obtain ⟨⟨rfl, off⟩, splitOK⟩ := shape
    apply (Range.split_of_row bounds accepted included splitOK ?_).2
    simp only [inactive, Bool.or_eq_true, List.contains_iff_mem] at off
    rcases off with direct | expanded
    · have eq := L.row_zero accepted direct
      simp only [total] at eq
      have := ((babyBear_mul_eq_zero _ _).mp eq).resolve_right nonzero
      grind
    · have eq := L.row_zero accepted expanded
      simp only [total] at eq
      have := ((babyBear_mul_eq_zero _ _).mp eq).resolve_right nonzero
      grind
  · contradiction

private theorem interaction_rank {a : Air} {it : Interaction} {params : Array F} {r : Frame}
    {out events : List Event} {bus : Nat} {pre : List F} {rank m : F}
    (checked : rankedInteraction a it = true)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (bounds : Range.LookupBounds events)
    (eq : emit params r it = ((bus, pre ++ [rank]), m))
    (notZero : m ≠ 0) (notOne : m ≠ 1) : rank.val < 2 ^ 28 := by
  have count := congrArg Prod.snd eq
  unfold rankedInteraction at checked
  split at checked
  · rename_i mult countShape
    have message : it.message.map (total params r) = pre ++ [rank] :=
      congrArg (fun e : Event => e.1.2) eq
    have last := congrArg List.getLast? message
    simp only [List.getLast?_map, List.getLast?_append, List.getLast?_singleton,
      Option.some_or] at last
    obtain ⟨source, sourceAt, rfl⟩ := Option.map_eq_some_iff.mp last
    simp only [sourceAt, Option.any_some, Bool.or_eq_true, beq_iff_eq] at checked
    rcases checked with rfl | splitOK
    · change (0 : F).val < 2 ^ 28
      decide
    · have nonzero : cell r.cur mult ≠ 0 := by
        change total params r it.count = m at count
        rw [countShape] at count
        intro z
        apply notZero
        simpa [total, z] using count.symm
      exact rankSplit_sound splitOK accepted included bounds nonzero
  · have bit := Range.requestCountBit_sound checked (row_total accepted).1
    change total params r it.count = m at count
    rw [count] at bit
    exact (bit.elim notZero notOne).elim

/-- Recover a matching provider and its rank bound from the same balanced
evaluation that contains the unit request. -/
theorem ranked_request {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {bus : Nat} {pre : List F} {rank : F} (batch : Batch key params pvs heights traces events)
    (inventory : checkRanked key bus = true) (localBus : bus ≠ 2)
    (sent : ((bus, pre ++ [rank]), (1 : F)) ∈ events) :
    rank.val < 2 ^ 28 ∧ Ranks.MatchedProvider key params events bus (pre ++ [rank]) := by
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  obtain ⟨_, balanced, boundaryBus⟩ := batch.balance
  obtain ⟨m, hm, notZero, notOne⟩ :=
    Stores.match_local balanced (Generated.event_bound layout batch.evaluation)
      boundaryBus localBus sent
  obtain ⟨_, a, trace, pv, j, out, it, airAt, traceAt, pvAt, hj, accepted, registered, eq⟩ :=
    Stores.event_origin batch.evaluation hm
  obtain ⟨out', accepted', included⟩ :=
    Range.evaluated_row batch.evaluation airAt traceAt pvAt hj
  cases Option.some.inj (accepted'.symm.trans accepted)
  have airMem := List.mem_of_getElem? airAt
  have checked := List.all_eq_true.mp (List.all_eq_true.mp inventory a airMem) it registered
  have busEq : it.bus = bus := congrArg (fun e : Event => e.1.1) eq
  simp only [busEq, bne_self_eq_false, Bool.false_or] at checked
  exact ⟨interaction_rank checked accepted included batch.bounds eq notZero notOne,
    ⟨a, _, out, it, m, airMem, registered, accepted, included, eq, notZero, notOne⟩⟩

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {l : Rule.Layout} {r : Frame}

/-- A ranked helper request made by a typing row lies strictly below the
row's own rank, once its provider has bounded the requested rank. -/
theorem helper_descent (h : Rule.Active l params events r)
    (batch : Batch key params pvs heights traces events) {bus child : Nat} {pre : List F}
    (inventory : checkRanked key bus = true) (localBus : bus ≠ 2)
    (req : ((bus, pre ++ [cell r.cur child]), (1 : F)) ∈ events)
    (mem : Rule.smaller l.rank child ∈ l.reqs) :
    (cell r.cur child).val < (cell r.cur l.rank).val ∧
    Ranks.MatchedProvider key params events bus (pre ++ [cell r.cur child]) := by
  obtain ⟨bound, provider⟩ := ranked_request batch inventory localBus req
  have diff := h.checked.splitAt (gate := .cur 0) (value := Rule.gap l.rank child)
    (lo := child+1) (hi := child+2) mem h.checked.live
  exact ⟨(Range.lt28 bound h.rank diff (by simp only [Rule.gap, total]; grind)).1, provider⟩

end VLean.K.Judgment.Projection
