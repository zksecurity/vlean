import Proof.K.Judgment.CheckLeaves
import Proof.K.Judgment.InferCheck
import Proof.K.Judgment.Equality

/-! Simultaneous induction on the natural rank carried in four K
judgment messages. The induction hypothesis is the one used directly
by the theorem-admission proof. -/

set_option autoImplicit false
namespace VLean.K
open Swirl Core Core.Families JudgmentRouting
open Point (Reading Below)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {traces : List (Option Trace)} {events : List Event} {d : Reading}
  {Γ : Context} {n m : Nat}

theorem Point.Below.mono (h : Below key params pvs traces events d Γ n) (le : m ≤ n) :
    Below key params pvs traces events d Γ m where
  check lt := h.check (lt.trans_le le)
  infer lt := h.infer (lt.trans_le le)
  red lt := h.red (lt.trans_le le)
  defeq lt := h.defeq (lt.trans_le le)

namespace Judgment

/-- The non-import rules may only use judgments at strictly smaller
ranks. The induction handles imports, Check and Infer leaves,
Check-to-Infer and the conversion rules listed in Equality.solved. -/
structure Remaining (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Reading) (Γ : Context)
    (limit : Nat) : Prop where
  check : ∀ {x y k : F} {route a trace pv j out},
    k.val < limit → Below key params pvs traces events d Γ k.val →
    ProviderRow key route a params pvs traces trace pv j out events 18 [x, y, k] →
    route.air ≠ 36 → route.air ≠ 133 → route.air ≠ 136 → Check Γ.1 Γ.2 (d.expr x) (d.expr y)
  infer : ∀ {x y k : F} {route a trace pv j out},
    k.val < limit → Below key params pvs traces events d Γ k.val →
    ProviderRow key route a params pvs traces trace pv j out events 19 [x, y, k] →
    route.air ≠ 38 → route.air ≠ 143 → route.air ≠ 146 → route.air ≠ 152 →
    Infer Γ.1 Γ.2 (d.expr x) (d.expr y)
  red : ∀ {x y k : F} {route a trace pv j out},
    k.val < limit → Below key params pvs traces events d Γ k.val →
    ProviderRow key route a params pvs traces trace pv j out events 20 [x, y, k] →
    route.air ≠ 40 → Red Γ.1 Γ.2 (d.expr x) (d.expr y)
  defeq : ∀ {x y k : F} {mode : Bool} {route a trace pv j out},
    k.val < limit → Below key params pvs traces events d Γ k.val →
    ProviderRow key route a params pvs traces trace pv j out events 21
      [x, y, if mode then 1 else 0, k] →
    route.air ≠ 42 → route.air ∉ Equality.solved → DefEq Γ.1 Γ.2 (d.expr x) (d.expr y) mode

theorem below_of_rows {limit : Nat} {log : J0.Log} {valid : Entry → Prop}
    {read : J0.Digest → VLean.Expr}
    (boundary : checkBoundary key = true)
    (setup : Setup params log) (compress : UnitCompressLogged log events)
    (good : ¬J0.Bad log) (prior : ImportsBacked log valid events)
    (operands : ReadsOperands d read events)
    (history : ∀ e, valid e → Meaning Γ read log e)
    (inferRule : checkInferFromCheck key = true)
    (routing : Routing key params pvs traces events)
    (inventory : checkLeaves key = true) (store : ReadsLeaves d events)
    {heights : List (Option Nat)} (batch : Expressions.Batch key params pvs heights traces events)
    (buses : JudgmentRouting.checkInventory key = true)
    (equalities : Equality.checkEquality key = true) (terms : Equality.ReadsTerms d events)
    (guards : Equality.ShapeGuards d Γ events) (norms : Equality.LevelNorms d events)
    (steps : Remaining key params pvs traces events d Γ limit) :
    Below key params pvs traces events d Γ limit := by
  suffices ∀ n ≤ limit, Below key params pvs traces events d Γ n from this limit le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    constructor <;> intros <;> omega
  | succ n ih =>
    intro le
    have earlier := ih (Nat.le_of_succ_le le)
    constructor
    · rintro x y k lt ⟨route, a, trace, pv, j, out, provider⟩
      by_cases imported : route.air = 36
      · exact (import_of_provider boundary provider (by simp [imported]) setup compress
          good prior).check operands history
      by_cases leaf : route.air = 133 ∨ route.air = 136
      · exact check_of_leaf inventory store provider leaf Γ
      exact steps.check (lt.trans_le le) (earlier.mono (Nat.le_of_lt_succ lt)) provider imported
        (fun eq => leaf (.inl eq)) (fun eq => leaf (.inr eq))
    · rintro x y k lt ⟨route, a, trace, pv, j, out, provider⟩
      by_cases imported : route.air = 38
      · exact (import_of_provider boundary provider (by simp [imported]) setup compress
          good prior).infer operands history
      by_cases leaf : route.air = 143 ∨ route.air = 146
      · exact (typing_of_leaf inventory store provider (by simp; tauto) Γ).2
      have ih := earlier.mono (Nat.le_of_lt_succ lt)
      by_cases fromCheck : route.air = 152
      · exact infer_of_check_row inferRule routing provider fromCheck ih
      exact steps.infer (lt.trans_le le) ih provider imported
        (fun eq => leaf (.inl eq)) (fun eq => leaf (.inr eq)) fromCheck
    · rintro x y k lt ⟨route, a, trace, pv, j, out, provider⟩
      by_cases imported : route.air = 40
      · exact (import_of_provider boundary provider (by simp [imported]) setup compress
          good prior).red operands history
      exact steps.red (lt.trans_le le) (earlier.mono (Nat.le_of_lt_succ lt)) provider imported
    · rintro x y k mode lt ⟨route, a, trace, pv, j, out, provider⟩
      by_cases imported : route.air = 42
      · exact (import_of_provider boundary provider (by simp [imported]) setup compress
          good prior).defeq operands history mode
      have ih := earlier.mono (Nat.le_of_lt_succ lt)
      by_cases supported : route.air ∈ Equality.solved
      · exact Equality.defeq_of_rule batch buses routing.ranks equalities terms guards norms
          provider supported ih
      exact steps.defeq (lt.trans_le le) ih provider imported supported

end Judgment
end VLean.K
