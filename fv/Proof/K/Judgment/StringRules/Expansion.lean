import Proof.K.Judgment.StringRules.List
import Proof.CoreSoundness.RecursorConversion

/-! Interpretation of the StringExpansion requests on bus 117. Their only
provider is `string-expand` of AIR 233. Its StringList request, its Check
request and its ConstType premise lie strictly below the rank of the row. -/

set_option autoImplicit false
namespace VLean.K.Judgment.StringRules
open Swirl Core Expressions JudgmentRouting
open Core.Families (Context)
open LevelNorm (Member Split on eq need natural)
open Normal (Active)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame}

theorem expandBus (inventory : checkInventory key = true) :
    Normal.checkBus key 117 [expand] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp inventory).1).2

/-- The rank of a StringExpansion request is a 28-bit natural. -/
theorem expansionRank (batch : Batch key params pvs heights traces events)
    (inventory : checkInventory key = true) {s expanded rank : F}
    (sent : ((117, [s, expanded, rank]), (1 : F)) ∈ events) : rank.val < 2 ^ 28 := by
  obtain ⟨m, hm, r, h, payload⟩ :=
    Normal.provider_of_request batch (expandBus inventory) (by decide) sent
  obtain rfl := List.mem_singleton.mp hm
  simp only [expand, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at payload
  obtain ⟨_, _, rfl⟩ := payload
  exact h.natBound (by decide)

/-- `string-expand`: the expansion applies `String.ofList` at no levels to
the list of the characters of the literal, and the literal is typed. -/
theorem expand_row (h : Active params events expand r)
    (inventory : checkInventory key = true) (routing : Routing key params pvs traces events)
    (reads : RankedReads key params pvs heights traces events d Γ (cell r.cur 42).val)
    (pins : Pins params d Γ.1 events expand)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 42).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 42).val) :
    readExpr d traces (cell r.cur 33) = .strLit (stringAt d traces (cell r.cur 33)) ∧
      Recursive.StringExpansion (Recursive.Full Γ.1 Γ.2) (stringAt d traces (cell r.cur 33))
        (readExpr d traces (cell r.cur 15)) := by
  have listSent : ((116, [cell r.cur 33, 0, cell r.cur 18, cell r.cur 47]), (1 : F)) ∈ events := by
    simpa only [List.map_cons, List.map_nil, total] using
      h.request (bus := 116) (message := [c 33, k 0, c 18, c 47]) (by decide)
  have listLt : (cell r.cur 47).val < (cell r.cur 42).val :=
    Stuck.smaller h (gate := c 2) (parent := 42) (rank := 47) (by decide) (by decide) h.live
      (listRank reads.store.batch inventory listSent)
  obtain ⟨str, characters⟩ := list_of_request inventory reads decl ih listSent listLt.le
  have checkSent : ((18, [cell r.cur 33, cell r.cur 6, cell r.cur 99]), (1 : F)) ∈ events := by
    simpa only [List.map_cons, List.map_nil, total] using
      h.request (bus := 18) (message := [c 33, c 6, c 99]) (by decide)
  obtain ⟨bound, provider⟩ := routing.ranked (bus := 18)
    (pre := [cell r.cur 33, cell r.cur 6]) (by decide) checkSent
  have checkLt : (cell r.cur 99).val < (cell r.cur 42).val :=
    Stuck.smaller h (gate := c 2) (parent := 42) (rank := 99) (by decide) (by decide) h.live bound
  have literal : Check Γ.1 Γ.2 (readExpr d traces (cell r.cur 33))
      (readExpr d traces (cell r.cur 6)) := ih.check checkLt provider
  rw [str] at literal
  have app : readExpr d traces (cell r.cur 15) =
      .app (readExpr d traces (cell r.cur 17)) (readExpr d traces (cell r.cur 18)) :=
    app_record h reads.store (start := 15) (by decide) (by decide)
  have head : readExpr d traces (cell r.cur 17) = .const (d.slot (cell r.cur 51)) [] :=
    expandHead.shape h (parent := 42) (by decide) reads.store reads.levels reads.reader
      reads.arrays
  have headDecl : stringConstant Γ.1 (d.slot (cell r.cur 51)) .ofList 0 (cell r.cur 96).val :=
    expandHead.declared h (parent := 42) (by decide) reads.store reads.ranks decl
      reads.types ih (pins (expandHead, .ofList) (.head _))
  refine ⟨str, ?_⟩
  rw [app, head]
  exact Recursive.baseFull (.string_expand _ _ _ _ _ characters headDecl literal)

/-- A unit StringExpansion request expands its string literal. The
judgments and declarations are used only below the rank of the request. -/
theorem expansion_of_request (inventory : checkInventory key = true)
    (routing : Routing key params pvs traces events)
    {limit : Nat} (reads : RankedReads key params pvs heights traces events d Γ limit)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ limit)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ limit)
    {s expanded rank : F} (sent : ((117, [s, expanded, rank]), (1 : F)) ∈ events)
    (le : rank.val ≤ limit) :
    readExpr d traces s = .strLit (stringAt d traces s) ∧
      Recursive.StringExpansion (Recursive.Full Γ.1 Γ.2) (stringAt d traces s)
        (readExpr d traces expanded) := by
  obtain ⟨m, hm, r, h, payload, pins⟩ := reads.expansions (prior := [s, expanded]) sent le
  obtain rfl := List.mem_singleton.mp hm
  simp only [expand, List.map_cons, List.map_nil, total, List.cons_append, List.nil_append,
    List.cons.injEq, and_true] at payload
  obtain ⟨rfl, rfl, rfl⟩ := payload
  exact expand_row h inventory routing (reads.mono le) pins (decl.mono le) (below_mono ih le)

/-- An expansion within the limit makes the address of `String.ofList`
available to every row, since its provider introduces that constant. -/
theorem ofList_of_request {limit : Nat}
    (reads : RankedReads key params pvs heights traces events d Γ limit)
    {s expanded rank : F} (sent : ((117, [s, expanded, rank]), (1 : F)) ∈ events)
    (le : rank.val ≤ limit) :
    LiteralTyping.ReadsPin params d events Γ.1 expandHead.pin fun slot =>
      Γ.1.stringAddress slot = some .ofList := by
  obtain ⟨m, hm, _, _, _, pins⟩ := reads.expansions (prior := [s, expanded]) sent le
  obtain rfl := List.mem_singleton.mp hm
  exact pins (expandHead, .ofList) (.head _)

end VLean.K.Judgment.StringRules
