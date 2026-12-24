import Proof.K.Judgment.Conversion.Eta
import Proof.K.Judgment.Conversion.Irrelevance
import Proof.K.Judgment.Conversion.Projection

/-! Term interpretation of AIRs 178–180 in both DefEq modes.
Check, Infer, Red and DefEq requests use `Point.Below` at a strictly
smaller rank. Eta's spine request is interpreted by `Spine.readsSpine`,
and proof irrelevance reads the level-store zero flag. The Normal reads
are justified by strict descent from each conversion conclusion. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Conversion

open Swirl Core Core.Families JudgmentRouting Expressions
open Point (Below)
open Application (Store ReadsInst)

/-- The conversion AIRs interpreted by `defeq_of_rule`. -/
def solved : List Nat := [178, 179, 180]

/-- Every DefEq provider on these AIRs, in the form consumed by the
simultaneous judgment induction. -/
theorem defeq_of_rule {key : OracleCircuit} {route : Route} {a : Air} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {trace : Trace} {pv : Array F} {j : Nat} {out events : List Event} {x y k : F}
    {mode : Bool} {d : Decoders} {Γ : Context}
    (inventory : checkInventory key = true)
    (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d)
    (terms : Equality.ReadsTerms (d.reading traces) events)
    (normalRows : Normal.checkInventory key = true)
    (consumerRanks : Normal.checkConsumerRanks key = true)
    (norms : Normal.Below (d.reading traces) Γ events k.val)
    (slots : Equality.SlotKinds Γ.1 d events)
    (spines : Spine.checkInventory key = true)
    (inst : ReadsInst d traces events)
    (levels : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 21
      [x, y, if mode then 1 else 0, k])
    (air : route.air ∈ solved)
    (ih : Below key params pvs traces events (d.reading traces) Γ k.val) :
    DefEq Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) mode := by
  simp only [solved, List.mem_cons, List.not_mem_nil, or_false] at air
  rcases air with eta | irrel | proj
  · exact defeq_of_eta inventory routing store terms normalRows consumerRanks norms slots (Spine.readsSpine store spines)
      inst provider eta ih
  · exact defeq_of_irrel inventory routing store terms normalRows consumerRanks norms levels reader provider irrel ih
  · exact defeq_of_proj inventory routing store terms normalRows consumerRanks norms provider proj ih

/-- The auxiliary Normal interface admits a nonempty list of unit
requests at both stages, including distinct ranks. -/
example : ∃ (d : Point.Reading) (events : List Event),
    ReadsNormal d Admission.empty events ∧
    ((155, [7, 1, 3]), (1 : F)) ∈ events ∧ ((155, [7, 2, 4]), (1 : F)) ∈ events := by
  refine ⟨⟨fun _ => .sort .zero, fun _ => .zero, fun _ => 0⟩,
    [((155, [7, 1, 3]), 1), ((155, [7, 2, 4]), 1)], ?_, by decide, by decide⟩
  intro i stage rank sent
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, List.cons.injEq,
    and_true] at sent
  refine Equality.base (Γ := Admission.empty) (.normal_shape _ _ ?_
    (.shape_other _ (.sort .zero) [] (.spine_head _ (fun _ _ eq => nomatch eq)) trivial))
  rcases sent with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩
  · exact .inl rfl
  · exact .inr rfl

end VLean.K.Judgment.Conversion
