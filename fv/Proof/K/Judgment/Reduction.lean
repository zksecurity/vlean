import Proof.K.Judgment.Rule

/-! Reduction under application and transitivity, from the two
standalone provider rows on AIRs 169 and 170. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Rule
open Swirl Core Core.Families Expressions JudgmentRouting
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

def appAt (i fn arg : Nat) : List Requirement :=
  [equalWhen 0 (i + 1) (k 4), equalWhen 0 (i + 2) (c fn), equalWhen 0 (i + 3) (c arg)]

def appRule : Layout where
  air := 169
  left := 10
  right := 19
  rank := 46
  reads := appAt 10 28 1 ++ appAt 19 37 1 ++
    [.request 20 [28,37,51] (c 0), smaller 46 51]

def transRule : Layout where
  air := 170
  left := 1
  right := 19
  rank := 28
  reads := [.request 20 [1,10,33] (c 0), smaller 28 33,
    .request 20 [10,19,36] (c 0), smaller 28 36]

def checkReduction (key : OracleCircuit) : Bool :=
  appRule.matches key && transRule.matches key

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {l : Layout} {r : Frame} {d : Decoders} {Γ : Context}
  {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat} {out : List Event}
  {x y rank : F}

theorem Active.app (h : Active l params events r)
    (store : Application.Store key params pvs heights traces events d)
    {i fn arg : Nat} (rec : record i ∈ l.reqs)
    (sites : ∀ req ∈ appAt i fn arg, req ∈ l.reqs) :
    readExpr d traces (cell r.cur i) =
      .app (readExpr d traces (cell r.cur fn)) (readExpr d traces (cell r.cur arg)) := by
  have tag : cell r.cur (i+1) = 4 := h.col (v := k 4) (sites _ (by simp [appAt]))
  have f : cell r.cur (i+2) = cell r.cur fn := h.col (v := c fn) (sites _ (by simp [appAt]))
  have x : cell r.cur (i+3) = cell r.cur arg := h.col (v := c arg) (sites _ (by simp [appAt]))
  have eq := store.app (h.expr rec).fields tag
  rwa [f, x] at eq

theorem Active.red (h : Active l params events r)
    (routing : Routing key params pvs traces events)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur l.rank).val)
    {left right child : Nat} (req : .request 20 [left,right,child] (c 0) ∈ l.reqs)
    (diff : smaller l.rank child ∈ l.reqs) :
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur left)) (readExpr d traces (cell r.cur right)) := by
  have sent := h.checked.requestAt req h.checked.live
  obtain ⟨lt, p⟩ := h.descent routing (bus := 20)
    (pre := [cell r.cur left, cell r.cur right]) (by decide) sent diff
  exact ih.red lt p

theorem red_app (inventory : checkReduction key = true)
    (routing : Routing key params pvs traces events)
    (store : Application.Store key params pvs heights traces events d)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 [x,y,rank])
    (selected : route.air = 169)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    Red Γ.1 Γ.2 (readExpr d traces x) (readExpr d traces y) := by
  obtain ⟨h, rfl, rfl, rfl⟩ :=
    of_provider (l := appRule) (Bool.and_eq_true_iff.mp inventory).1 routing provider selected
      (by decide) (by
        intro t listed air
        have m : t ∈ routes.filter (fun u => u.air == 169) :=
          List.mem_filter.mpr ⟨listed, beq_iff_eq.mpr air⟩
        change t ∈ [_] at m
        obtain rfl := List.mem_singleton.mp m
        exact ⟨rfl, rfl⟩)
  have f := h.app store (i := appRule.left) (fn := 28) (arg := 1) (by decide)
    (by intro req mem; simp only [appRule] at mem; simp [Layout.reqs, appRule, mem])
  have g := h.app store (i := appRule.right) (fn := 37) (arg := 1) (by decide)
    (by intro req mem; simp only [appRule] at mem; simp [Layout.reqs, appRule, mem])
  have closed := h.closed store
  rw [f, g] at closed ⊢
  exact Recursive.baseFull (.red_app _ _ _
    (h.red routing ih (left := 28) (right := 37) (child := 51) (by decide) (by decide)) closed)

theorem red_trans (inventory : checkReduction key = true)
    (routing : Routing key params pvs traces events)
    (store : Application.Store key params pvs heights traces events d)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 [x,y,rank])
    (selected : route.air = 170)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    Red Γ.1 Γ.2 (readExpr d traces x) (readExpr d traces y) := by
  obtain ⟨h, rfl, rfl, rfl⟩ :=
    of_provider (l := transRule) (Bool.and_eq_true_iff.mp inventory).2 routing provider selected
      (by decide) (by
        intro t listed air
        have m : t ∈ routes.filter (fun u => u.air == 170) :=
          List.mem_filter.mpr ⟨listed, beq_iff_eq.mpr air⟩
        change t ∈ [_] at m
        obtain rfl := List.mem_singleton.mp m
        exact ⟨rfl, rfl⟩)
  have first := h.red routing ih (left := 1) (right := 10) (child := 33) (by decide) (by decide)
  have second := h.red routing ih (left := 10) (right := 19) (child := 36) (by decide) (by decide)
  exact Recursive.baseFull (.red_trans _ _ _ first second (h.closed store))

end VLean.K.Judgment.Rule
