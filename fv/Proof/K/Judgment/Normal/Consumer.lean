import Proof.K.Judgment.Normal

/-! Strict rank descent for the five Normal reads in conversion AIRs
178–180. A conversion proof can use `readBelow` at each read with the
Normal arm of the induction at the parent rank. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Normal
open Swirl Core Core.Families

inductive Consumer where
  | eta | irrelLeft | irrelRight | projLeft | projRight

def Consumer.rule : Consumer → Equality.Rule
  | .eta => Conversion.eta
  | .irrelLeft | .irrelRight => Conversion.irrel
  | .projLeft | .projRight => Conversion.proj

def Consumer.term : Consumer → Nat
  | .eta => 83
  | .irrelLeft => 28
  | .irrelRight => 37
  | .projLeft => 1
  | .projRight => 10

def Consumer.stage : Consumer → F
  | .eta => 2
  | _ => 1

def Consumer.rank : Consumer → Nat
  | .eta => 226
  | .irrelLeft => 100
  | .irrelRight => 103
  | .projLeft => 79
  | .projRight => 82

def Consumer.split (site : Consumer) (a : Air) : Bool :=
  Range.splitMatches a (.cur 0) (childDifference site.rule.header.rank site.rank)
    (.cur (site.rank + 1)) (.cur (site.rank + 2))

def checkConsumerRanks (key : OracleCircuit) : Bool :=
  [Consumer.eta, .irrelLeft, .irrelRight, .projLeft, .projRight].all fun site =>
    (key.circuit.airs[site.rule.header.air]?).any site.split

#guard Generated.candidateCircuit.any checkConsumerRanks

private theorem Consumer.request (site : Consumer) :
    Conversion.normal site.term site.stage site.rank ∈ site.rule.reads := by
  cases site <;> decide

private theorem Consumer.split_at {key : OracleCircuit} {a : Air}
    (checked : checkConsumerRanks key = true) (site : Consumer)
    (airAt : key.circuit.airs[site.rule.header.air]? = some a) : site.split a = true := by
  have found := List.all_eq_true.mp checked site (by cases site <;> simp)
  simpa only [airAt, Option.any_some] using found

theorem readBelow {key : OracleCircuit} {a : Air} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {r : Frame}
    {out events : List Event} {d : Point.Reading} {Γ : Context}
    (site : Consumer) (batch : Expressions.Batch key params pvs heights traces events)
    (inventory : checkInventory key = true) (checked : checkConsumerRanks key = true)
    (airAt : key.circuit.airs[site.rule.header.air]? = some a)
    (h : Equality.Active site.rule a params r out events)
    (earlier : Below d Γ events (cell r.cur site.rule.header.rank).val) :
    Recursive.Normal (Recursive.Full Γ.1 Γ.2) (d.expr (cell r.cur site.term)) site.stage.val := by
  have sent : ((155, [cell r.cur site.term, site.stage, cell r.cur site.rank]), (1 : F)) ∈ events := by
    simpa only [Conversion.normal, emit, List.map_cons, List.map_nil, total, h.live]
      using h.send site.request
  have parent := (Range.split_of_row batch.bounds h.accepted h.included
    (site.rule.rank_split h.matched) h.live).2
  have diff := (Range.split_of_row batch.bounds h.accepted h.included
    (site.split_at checked airAt) h.live).2
  have eq := Range.strictDifferenceMatches_sound (params := params) (r := r)
    (left := .cur site.rank) (right := .cur site.rule.header.rank)
    (diff := childDifference site.rule.header.rank site.rank)
    (by simp [Range.strictDifferenceMatches, childDifference, previous])
  exact earlier (Range.lt28 (rank_bound batch inventory sent) parent diff eq).1 sent

end VLean.K.Judgment.Normal
