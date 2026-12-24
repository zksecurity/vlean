import Proof.K.Judgment.CheckLeaves

/-! Simultaneous induction on the natural rank carried in three K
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
  red lt := h.red (lt.trans_le le)
  defeq lt := h.defeq (lt.trans_le le)

namespace Judgment

/-- Each case has a live register and trace row, and may use the three
judgments only at strictly smaller ranks. Rank-zero imports therefore
have to be justified from the preceding batches. -/
structure Remaining (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Reading) (Γ : Context)
    (limit : Nat) : Prop where
  check : ∀ {x y k : F} {route a trace pv j out},
    k.val < limit → Below key params pvs traces events d Γ k.val →
    ProviderRow key route a params pvs traces trace pv j out events 18 [x, y, k] →
    route.air ≠ 133 → route.air ≠ 136 → Check Γ.1 Γ.2 (d.expr x) (d.expr y)
  red : ∀ {x y k : F} {route a trace pv j out},
    k.val < limit → Below key params pvs traces events d Γ k.val →
    ProviderRow key route a params pvs traces trace pv j out events 20 [x, y, k] →
    Red Γ.1 Γ.2 (d.expr x) (d.expr y)
  defeq : ∀ {x y k : F} {mode : Bool} {route a trace pv j out},
    k.val < limit → Below key params pvs traces events d Γ k.val →
    ProviderRow key route a params pvs traces trace pv j out events 21
      [x, y, if mode then 1 else 0, k] →
    DefEq Γ.1 Γ.2 (d.expr x) (d.expr y) mode

theorem below_of_rows {limit : Nat}
    (inventory : checkLeaves key = true) (store : ReadsLeaves d events)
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
      by_cases leaf : route.air = 133 ∨ route.air = 136
      · exact check_of_leaf inventory store provider leaf Γ
      exact steps.check (lt.trans_le le) (earlier.mono (Nat.le_of_lt_succ lt)) provider
        (fun eq => leaf (.inl eq)) (fun eq => leaf (.inr eq))
    · rintro x y k lt ⟨route, a, trace, pv, j, out, provider⟩
      exact steps.red (lt.trans_le le) (earlier.mono (Nat.le_of_lt_succ lt)) provider
    · rintro x y k mode lt ⟨route, a, trace, pv, j, out, provider⟩
      exact steps.defeq (lt.trans_le le) (earlier.mono (Nat.le_of_lt_succ lt)) provider

end Judgment
end VLean.K
