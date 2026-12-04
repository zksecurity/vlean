import Spec.Rules.RecursiveRecursor

set_option autoImplicit false
namespace VLean.Core.Examples.Inversion
open Recursive (Fact BaseRow)
private theorem noSortSpine {l : Level} {c : Nat} {us : List Level} {xs : List Expr}
    (h : Spine (.sort l) (.const c us) xs) : False := by cases h
private theorem noIota {s : Environment} {ds : RecursorRows.Declarations} {l : Level}
    {w : RecursorRows.Row} (h : RecursorRows.Prefix s ds (.sort l) w) : False := noSortSpine h.2.2.1

theorem noSort {s : Environment} {ds : RecursorRows.Declarations} {l : Level} {t : Expr}
    (h : Recursive.Full s ds (.red (.sort l) t)) : False := by
  generalize he : Fact.red (.sort l) t = f at h
  induction h generalizing t with
  | step inputs row _ ih =>
    cases he
    cases row with
    | core row =>
      cases row with
      | reduce r => cases r
      | base row => cases row with | red_trans _ _ _ a _ _ => exact ih _ a rfl
    | iota row => cases row <;> (apply noIota; assumption)
    | lift row => cases row with | red_quot_lift _ _ _ _ _ _ _ _ _ _ fire _ _ => exact noSortSpine fire.1
    | ind row => cases row with | red_quot_ind _ _ _ _ _ _ _ _ fire _ => exact noSortSpine fire.1

theorem literalCap {s : Environment} {ds : RecursorRows.Declarations} {n : Nat} {t : Expr}
    (large : 64 * 16777216 ≤ n.log2) (h : Recursive.Full s ds (.check (.natLit n) t)) : False := by
  cases h with
  | step _ row _ =>
    cases row with
    | core row =>
      cases row with
      | base row =>
        cases row with
        | check_nat _ _ _ _ bound _ _ _ _ =>
          change (n.log2 / 8 + 1 + 7) / 8 ≤ 16777216 at bound
          omega
end VLean.Core.Examples.Inversion
