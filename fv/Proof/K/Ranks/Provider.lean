import Proof.K.Range

/-! Rank certificates for the provider side of the Check, Red and DefEq buses. -/

set_option autoImplicit false
namespace VLean.K.Ranks

open Swirl

/-- The buses carry their judgment rank in the last field of the message. -/
def judgmentBus (bus : Nat) : Bool := bus == 18 || bus == 20 || bus == 21

private def inactive (a : Air) (gate : Expr) (mult : Nat) : Bool :=
  a.zeros.contains (.mul (.sub (.lit 1) gate) (.cur mult)) ||
    a.zeros.contains (.mul (.add (.lit 1) (.mul gate (.lit (-1)))) (.cur mult))

private theorem active_of_inactive {a : Air} {gate : Expr} {mult : Nat}
    {params : Array F} {r : Frame} {out : List Event}
    (checked : inactive a gate mult = true) (accepted : row a params r = some out)
    (live : -cell r.cur mult ≠ 0) : total params r gate = 1 := by
  have nonzero : cell r.cur mult ≠ 0 := by
    intro h
    exact live (by rw [h]; rfl)
  simp only [inactive, Bool.or_eq_true, List.contains_iff_mem] at checked
  rcases checked with h | h
  · have z := (row_total accepted).1 _ h
    simp only [total] at z
    have := ((babyBear_mul_eq_zero _ _).mp z).resolve_right nonzero
    grind
  · have z := (row_total accepted).1 _ h
    simp only [total] at z
    have := ((babyBear_mul_eq_zero _ _).mp z).resolve_right nonzero
    grind

/-- Ungrouped strict DefEq providers use an extra product gate. The rank
split only needs the row gate. Grouped providers instead have a direct
inactive constraint tying the multiplicity to the member selector. -/
private def enablesRank (a : Air) (gate : Expr) (mult : Nat) : Bool :=
  inactive a gate mult ||
    (Compression.countBit a.zeros gate && a.zeros.any fun
      | .sub (.mul rowGate _) strict =>
        decide (rowGate = gate) && inactive a strict mult
      | _ => false)

private theorem active_rank_gate {a : Air} {gate : Expr} {mult : Nat}
    {params : Array F} {r : Frame} {out : List Event}
    (checked : enablesRank a gate mult = true) (accepted : row a params r = some out)
    (live : -cell r.cur mult ≠ 0) : total params r gate = 1 := by
  simp only [enablesRank, Bool.or_eq_true, Bool.and_eq_true] at checked
  rcases checked with direct | ⟨bit, product⟩
  · exact active_of_inactive direct accepted live
  · obtain ⟨z, hz, shape⟩ := List.any_eq_true.mp product
    have h := (row_total accepted).1 z hz
    cases z <;> try contradiction
    rename_i product strict
    cases product <;> try contradiction
    rename_i rowGate flag
    simp only [Bool.and_eq_true, decide_eq_true_eq] at shape
    obtain ⟨rfl, off⟩ := shape
    have strictLive := active_of_inactive off accepted live
    rcases Compression.countBit_sound bit (row_total accepted).1 with zero | one
    · simp only [total, zero, strictLive, Fin.zero_mul] at h
      exact False.elim ((by decide : (0 : F) - 1 ≠ 0) h)
    · exact one

private def hasRankSplit (a : Air) (rank : Expr) (mult : Nat) : Bool :=
  a.zeros.any fun
    | .mul gate (.sub value (.add low (.mul high (.lit 65536)))) =>
      decide (value = rank) && enablesRank a gate mult && Range.splitMatches a gate value low high
    | _ => false

private theorem rank_split_of_guard {a : Air} {rank : Expr} {mult : Nat}
    (checked : hasRankSplit a rank mult = true) :
    ∃ gate low high, enablesRank a gate mult = true ∧
      Range.splitMatches a gate rank low high = true := by
  obtain ⟨z, _, shape⟩ := List.any_eq_true.mp checked
  split at shape
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at shape
    obtain ⟨⟨rfl, live⟩, splitOK⟩ := shape
    exact ⟨_, _, _, live, splitOK⟩
  · contradiction

private def multiplicityColumn : Expr → Option Nat
  | .neg (.cur mult) => some mult
  | _ => none

private theorem count_of_multiplicity {count : Expr} {mult : Nat}
    (column : multiplicityColumn count = some mult) :
    count = .neg (.cur mult) := by
  unfold multiplicityColumn at column
  split at column
  · cases Option.some.inj column
    rfl
  · contradiction

private def interactionMatches (a : Air) (i : Interaction) : Bool :=
  match multiplicityColumn i.count with
  | some mult => i.message.getLast?.any fun rank =>
      decide (rank = .lit 0) || hasRankSplit a rank mult
  | none => Range.requestCountBit a.zeros i.count

/-- Check each interaction on the three buses. Requests have bit counts.
Provider counts are signed multiplicities, with either a zero rank literal
(the imported judgments) or a rank split enabled by the corresponding row. -/
def checkProviderInventory (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a =>
    a.interactions.all fun i => !judgmentBus i.bus || interactionMatches a i

private theorem interaction_of_inventory {key : OracleCircuit} {a : Air} {i : Interaction}
    (inventory : checkProviderInventory key = true)
    (airMem : a ∈ key.circuit.airs) (atRow : i ∈ a.interactions)
    (onBus : judgmentBus i.bus = true) : interactionMatches a i = true := by
  have check := List.all_eq_true.mp (List.all_eq_true.mp inventory a airMem) i atRow
  simpa only [onBus, Bool.not_true, Bool.false_or] using check

/-- For every live signed provider, its last message field is a bounded rank.
This applies to every nonzero multiplicity on the three judgment buses. -/
theorem provider_rank_lt {key : OracleCircuit} {a : Air} {i : Interaction}
    {params : Array F} {r : Frame} {out events : List Event} {mult : Nat} {rank : Expr}
    (inventory : checkProviderInventory key = true) (airMem : a ∈ key.circuit.airs)
    (atRow : i ∈ a.interactions) (onBus : judgmentBus i.bus = true)
    (count : i.count = .neg (.cur mult)) (lastRank : i.message.getLast? = some rank)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : -cell r.cur mult ≠ 0) (bounds : Range.LookupBounds events) :
    (total params r rank).val < 2 ^ 28 := by
  have check := interaction_of_inventory inventory airMem atRow onBus
  simp only [interactionMatches, count, multiplicityColumn, lastRank, Option.any_some,
    Bool.or_eq_true, decide_eq_true_eq] at check
  rcases check with rfl | splitOK
  · change (0 : F).val < 2 ^ 28
    decide
  · obtain ⟨gate, low, high, gateOK, rankOK⟩ := rank_split_of_guard splitOK
    exact (Range.split_of_row bounds accepted included rankOK
      (active_rank_gate gateOK accepted live)).2

/-- A matching provider interaction on a checked row. Routing supplies the
actual row, its interaction, and its membership in the same execution. The
inventory rules out request counts using the two inequalities on the count. -/
def MatchedProvider (key : OracleCircuit) (params : Array F) (events : List Event)
    (bus : Nat) (message : List F) : Prop :=
  ∃ (a : Air) (r : Frame) (out : List Event) (i : Interaction) (m : F),
    a ∈ key.circuit.airs ∧ i ∈ a.interactions ∧ row a params r = some out ∧
    (∀ e ∈ out, e ∈ events) ∧ emit params r i = ((bus, message), m) ∧ m ≠ 0 ∧ m ≠ 1

/-- The rank bound in the message supplied by a routed provider. -/
theorem MatchedProvider.rank_lt {key : OracleCircuit} {params : Array F} {events : List Event}
    {bus : Nat} {pre : List F} {rank : F}
    (inventory : checkProviderInventory key = true) (onBus : judgmentBus bus = true)
    (bounds : Range.LookupBounds events)
    (provider : MatchedProvider key params events bus (pre ++ [rank])) :
    rank.val < 2 ^ 28 := by
  obtain ⟨a, r, out, i, m, ha, hi, accepted, included, matched, notZero, notOne⟩ := provider
  have busEq : i.bus = bus := congrArg (fun e : Event => e.1.1) matched
  have onRowBus : judgmentBus i.bus = true := busEq ▸ onBus
  have countEq : total params r i.count = m := congrArg Prod.snd matched
  cases column : multiplicityColumn i.count with
  | none =>
    have check := interaction_of_inventory inventory ha hi onRowBus
    simp only [interactionMatches, column] at check
    have bit := Range.requestCountBit_sound check (row_total accepted).1
    rw [countEq] at bit
    exact False.elim (bit.elim notZero notOne)
  | some mult =>
    have messageEq : i.message.map (total params r) = pre ++ [rank] :=
      congrArg (fun e : Event => e.1.2) matched
    have ranks := congrArg List.getLast? messageEq
    simp only [List.getLast?_map, List.getLast?_append, List.getLast?_singleton, Option.some_or] at ranks
    obtain ⟨source, sourceAt, rfl⟩ := Option.map_eq_some_iff.mp ranks
    have count := count_of_multiplicity column
    rw [count, total, total] at countEq
    exact provider_rank_lt inventory ha hi onRowBus count sourceAt accepted included
      (countEq ▸ notZero) bounds

#guard Generated.candidateCircuit.any checkProviderInventory

#print axioms provider_rank_lt
#print axioms MatchedProvider.rank_lt

end VLean.K.Ranks
