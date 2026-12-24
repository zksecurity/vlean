import Proof.K.Family.Recursive.Field

/-! The four rows of `FamilyHyps` (AIR 215, bus 69) give the four rules of
`MutualFields`. The fold's own rank and the ranks of its requests are split
in the rows, so each premise is used below the row's rank. -/

set_option autoImplicit false
namespace VLean.K.Family.Recursive
open Swirl Core Core.Families Expressions
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request const_read)
open Judgment.Stuck (array_nil array_snoc)
open Nested.Occur (bit)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {Γ : Context} {b : Block} {annotations : Nat → Option Nat}

/-- What a fold request says: its columns are the lists of the recursive
field fold, and later fields avoid the recursive ones. -/
def Folds (annotations : Nat → Option Nat) (Γ : Context) (d : Decoders)
    (traces : List (Option Trace)) (b : Block)
    (ps pre motives least fields domains hyps calls recursive flag : F) : Prop :=
  ∃ walked v, flag = bit v ∧
    MutualFields annotations Γ b (Arrays.readArray d traces ps) (Arrays.readArray d traces pre)
      (Arrays.readArray d traces motives) least.val (Arrays.readArray d traces fields)
      (Arrays.readArray d traces domains) (Arrays.readArray d traces hyps)
      (Arrays.readArray d traces calls) walked (Arrays.readArray d traces recursive) v ∧
    Separated (Arrays.readArray d traces fields) walked (Arrays.readArray d traces recursive)

theorem nil_row (store : Store key params pvs heights traces events d)
    (live : Active params events hypsNil r) :
    Folds annotations Γ d traces b (cell r.cur 49) (cell r.cur 56) (cell r.cur 42) (cell r.cur 39)
      (cell r.cur 25) (cell r.cur 18) (cell r.cur 32) (cell r.cur 11) (cell r.cur 70) 0 := by
  refine ⟨[], false, rfl, ?_⟩
  rw [array_nil live store (start := 25) (by decide) (live.poly (e := c 26) (by decide)),
    array_nil live store (start := 18) (by decide) (live.poly (e := c 19) (by decide)),
    array_nil live store (start := 32) (by decide) (live.poly (e := c 33) (by decide)),
    array_nil live store (start := 11) (by decide) (live.poly (e := c 12) (by decide)),
    array_nil live store (start := 70) (by decide) (live.poly (e := c 71) (by decide))]
  exact ⟨.nil, .nil⟩

theorem plain_row (store : Store key params pvs heights traces events d)
    (helpers : Helpers d traces events) (live : Active params events hypsPlain r) {recs levels : F}
    (keyed : Keyed d traces b (cell r.cur 4) recs levels)
    (prior : Folds annotations Γ d traces b (cell r.cur 65) (cell r.cur 72) (cell r.cur 51)
      (cell r.cur 48) (cell r.cur 86) (cell r.cur 79) (cell r.cur 41) (cell r.cur 11)
      (cell r.cur 103) (cell r.cur 93)) :
    Folds annotations Γ d traces b (cell r.cur 65) (cell r.cur 72) (cell r.cur 51) (cell r.cur 48)
      (cell r.cur 34) (cell r.cur 27) (cell r.cur 41) (cell r.cur 11) (cell r.cur 103)
      (cell r.cur 93) := by
  obtain ⟨walked, v, flag, fold, separated⟩ := prior
  have fields := array_snoc live store (start := 34) (prior := 86) (entry := 123) (by decide)
    (live.column (rhs := k 1) (by decide)) (live.column (rhs := c 86) (by decide))
    (live.column (rhs := c 123) (by decide))
  have domains := array_snoc live store (start := 27) (prior := 79) (entry := 18) (by decide)
    (live.column (rhs := k 1) (by decide)) (live.column (rhs := c 79) (by decide))
    (live.column (rhs := c 18) (by decide))
  have none := array_nil live store (start := 58) (by decide) (live.poly (e := c 59) (by decide))
  have subject := array_snoc live store (start := 116) (prior := 58) (entry := 18) (by decide)
    (live.column (rhs := k 1) (by decide)) (live.column (rhs := c 58) (by decide))
    (live.column (rhs := c 18) (by decide))
  rw [none, List.nil_append] at subject
  have clear := clearLocals_of_gate live store helpers.clear (locals := 103) (xs := 116)
    (product := 137) (gate := 138) (by decide) (by decide) (by decide) (by decide) (by decide)
  have absent := ReadsOccurs.absent helpers.occurs
    (live.request (bus := 47) (message := [c 18, c 4, k 0]) (by decide))
  refine ⟨walked ++ [readExpr d traces (cell r.cur 18)], v, flag, ?_⟩
  rw [fields, domains]
  refine ⟨.plain _ _ _ _ _ _ _ _ _ fold (keyed.formers.occurs absent), separated.snoc ?_⟩
  exact fun depth A mem => clear depth A mem _ (by rw [subject]; exact List.mem_singleton_self _)

theorem recursive_row (store : Store key params pvs heights traces events d)
    (helpers : Helpers d traces events) (routing : Judgment.Routing key params pvs traces events)
    (checked : checkInventory key = true) (live : Active params events hypsRecursive r)
    (keyed : Keyed d traces b (cell r.cur 27) (cell r.cur 240) (cell r.cur 270))
    (targets : ReadsTarget d traces events b (cell r.cur 27) (cell r.cur 240) (cell r.cur 170)
      (cell r.cur 270) (cell r.cur 177) (cell r.cur 153))
    (telescopes : ReadsTelescope annotations Γ d traces events (cell r.cur 304).val)
    (below : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 304).val)
    (prior : Folds annotations Γ d traces b (cell r.cur 170) (cell r.cur 177) (cell r.cur 153)
      (cell r.cur 132) (cell r.cur 198) (cell r.cur 191) (cell r.cur 205) (cell r.cur 184)
      (cell r.cur 212) (cell r.cur 219)) :
    Folds annotations Γ d traces b (cell r.cur 170) (cell r.cur 177) (cell r.cur 153)
      (cell r.cur 132) (cell r.cur 75) (cell r.cur 68) (cell r.cur 116) (cell r.cur 43)
      (cell r.cur 256) 1 := by
  obtain ⟨walked, v, _, fold, separated⟩ := prior
  -- the extended lists
  have fields := array_snoc live store (start := 75) (prior := 198) (entry := 295) (by decide)
    (live.column (rhs := k 1) (by decide)) (live.column (rhs := c 198) (by decide))
    (live.column (rhs := c 295) (by decide))
  have domains := array_snoc live store (start := 68) (prior := 191) (entry := 59) (by decide)
    (live.column (rhs := k 1) (by decide)) (live.column (rhs := c 191) (by decide))
    (live.column (rhs := c 59) (by decide))
  have recursives := array_snoc live store (start := 256) (prior := 212) (entry := 295) (by decide)
    (live.column (rhs := k 1) (by decide)) (live.column (rhs := c 212) (by decide))
    (live.column (rhs := c 295) (by decide))
  have hyps := array_snoc live store (start := 116) (prior := 205) (entry := 89) (by decide)
    (live.column (rhs := k 1) (by decide)) (live.column (rhs := c 205) (by decide))
    (live.column (rhs := c 89) (by decide))
  have calls := array_snoc live store (start := 43) (prior := 184) (entry := 247) (by decide)
    (live.column (rhs := k 1) (by decide)) (live.column (rhs := c 184) (by decide))
    (live.column (rhs := c 247) (by decide))
  have none := array_nil live store (start := 163) (by decide) (live.poly (e := c 164) (by decide))
  have subject := array_snoc live store (start := 276) (prior := 163) (entry := 286) (by decide)
    (live.column (rhs := k 1) (by decide)) (live.column (rhs := c 163) (by decide))
    (live.column (rhs := c 286) (by decide))
  rw [none, List.nil_append] at subject
  -- separation
  have clearDomains := clearLocals_of_gate live store helpers.clear (locals := 212) (xs := 20)
    (product := 309) (gate := 310) (by decide) (by decide) (by decide) (by decide) (by decide)
  have clearTerminal := clearLocals_of_gate live store helpers.clear (locals := 212) (xs := 276)
    (product := 311) (gate := 312) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- the opened field
  have reduces := reduces_of_row live routing below (cursor := 50) (terminal := 286) (same := 316)
    (inverse := 317) (gate := 318) (child := 319) (lo := 320) (hi := 321) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have opened := live.request (bus := 76)
    (message := [c 59, c 27, c 163, k 0, k 0, c 4, c 20, c 50, c 313]) (by decide)
  have view := fieldView helpers keyed telescopes
    (live.request (bus := 47) (message := [c 59, c 27, k 1]) (by decide))
    (live.request (bus := 77) (message := [c 59, c 27, c 170, c 270]) (by decide))
    (live.request (bus := 64) (message := [c 4, c 132]) (by decide)) opened
    (live.child_lt (parent := 304) (child := 313) (lo := 314) (hi := 315) (by decide) (by decide)
      (telescope_rank store.batch checked opened)) none reduces
    (live.request (bus := 80) (message := [c 20, c 27, k 0]) (by decide))
  -- the target member
  obtain ⟨member, memberAt, motiveAt, head, applied, indexCount⟩ := targets
    (live.request (bus := 74)
      (message := [c 27, c 240, c 170, c 270, c 177, c 153, c 283, c 123, c 135, c 222, c 160])
      (by decide))
  simp only [total] at memberAt motiveAt head applied indexCount
  have headLevels := const_read store (live.expr (start := 123) (by decide))
    (live.column (col := 124) (rhs := k 3) (by decide))
  rw [head, recursiveFamily] at headLevels
  have levels : universes b.numUniverses b.large.toNat = d.readLevels (cell r.cur 126) :=
    (VLean.Expr.const.inj headLevels).2
  have full := helpers.concat (live.request (bus := 60) (message := [c 170, c 263, c 82])
    (by decide))
  have shape := helpers.apps (live.request (bus := 61) (message := [c 123, c 82, c 286])
    (by decide))
  have result := keyed.formers.application (helpers.application
    (live.request (bus := 58) (message := [c 286, c 27, c 283, c 126, c 170, c 160]) (by decide)))
  simp only [total] at full shape result
  rw [full, head] at shape
  rw [← levels, indexCount] at result
  -- the hypothesis and the recursive call
  have argument := helpers.apps (live.request (bus := 61) (message := [c 295, c 4, c 11])
    (by decide))
  have motiveIndices := helpers.apps
    (live.request (bus := 61) (message := [c 135, c 263, c 144]) (by decide))
  have recursorIndices := helpers.apps
    (live.request (bus := 61) (message := [c 222, c 263, c 231]) (by decide))
  have hyp := helpers.closePi (live.request (bus := 62) (message := [c 98, c 4, c 107]) (by decide))
  have call := helpers.closeLam (live.request (bus := 63) (message := [c 34, c 4, c 247])
    (by decide))
  have hypBody := app_read store (live.expr (start := 98) (by decide))
    (live.column (col := 99) (rhs := k 4) (by decide))
  rw [live.column (col := 100) (rhs := c 144) (by decide),
    live.column (col := 101) (rhs := c 11) (by decide)] at hypBody
  have callBody := app_read store (live.expr (start := 34) (by decide))
    (live.column (col := 35) (rhs := k 4) (by decide))
  rw [live.column (col := 36) (rhs := c 231) (by decide),
    live.column (col := 37) (rhs := c 11) (by decide)] at callBody
  have hypLocal := fvar_read store (live.expr (start := 89) (by decide))
    (live.column (col := 90) (rhs := k 1) (by decide))
  rw [live.column (col := 92) (rhs := c 107) (by decide)] at hypLocal
  simp only [total] at argument motiveIndices recursorIndices hyp call hypBody callBody hypLocal
  rw [hypBody, motiveIndices, argument] at hyp
  rw [callBody, recursorIndices, applied, argument] at call
  refine ⟨walked ++ [closeArguments (Arrays.readArray d traces (cell r.cur 4))
    (Arrays.readArray d traces (cell r.cur 20)) (readExpr d traces (cell r.cur 286))], true, rfl,
        ?_⟩
  rw [fields, domains, recursives, hyps, calls, hypLocal]
  refine ⟨.recursive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fold view memberAt motiveAt shape
    result hyp call, separated.snocRecursive fun depth A mem => ?_⟩
  exact closeArguments_clear _ (clearDomains depth A mem)
    (clearTerminal depth A mem _ (by rw [subject]; exact List.mem_singleton_self _))

theorem erased_row (store : Store key params pvs heights traces events d)
    (helpers : Helpers d traces events) (routing : Judgment.Routing key params pvs traces events)
    (checked : checkInventory key = true) (live : Active params events hypsErased r) {recs : F}
    (keyed : Keyed d traces b (cell r.cur 18) recs (cell r.cur 133))
    (telescopes : ReadsTelescope annotations Γ d traces events (cell r.cur 164).val)
    (below : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 164).val)
    (prior : Folds annotations Γ d traces b (cell r.cur 88) (cell r.cur 95) (cell r.cur 74)
      (cell r.cur 71) (cell r.cur 109) (cell r.cur 102) (cell r.cur 64) (cell r.cur 25)
      (cell r.cur 126) (cell r.cur 116)) :
    Folds annotations Γ d traces b (cell r.cur 88) (cell r.cur 95) (cell r.cur 74) (cell r.cur 71)
      (cell r.cur 57) (cell r.cur 50) (cell r.cur 64) (cell r.cur 25) (cell r.cur 126) 1 := by
  obtain ⟨walked, v, _, fold, separated⟩ := prior
  have fields := array_snoc live store (start := 57) (prior := 109) (entry := 155) (by decide)
    (live.column (rhs := k 1) (by decide)) (live.column (rhs := c 109) (by decide))
    (live.column (rhs := c 155) (by decide))
  have domains := array_snoc live store (start := 50) (prior := 102) (entry := 41) (by decide)
    (live.column (rhs := k 1) (by decide)) (live.column (rhs := c 102) (by decide))
    (live.column (rhs := c 41) (by decide))
  have none := array_nil live store (start := 81) (by decide) (live.poly (e := c 82) (by decide))
  have subject := array_snoc live store (start := 139) (prior := 81) (entry := 146) (by decide)
    (live.column (rhs := k 1) (by decide)) (live.column (rhs := c 81) (by decide))
    (live.column (rhs := c 146) (by decide))
  rw [none, List.nil_append] at subject
  have clearDomains := clearLocals_of_gate live store helpers.clear (locals := 126) (xs := 11)
    (product := 169) (gate := 170) (by decide) (by decide) (by decide) (by decide) (by decide)
  have clearTerminal := clearLocals_of_gate live store helpers.clear (locals := 126) (xs := 139)
    (product := 171) (gate := 172) (by decide) (by decide) (by decide) (by decide) (by decide)
  have reduces := reduces_of_row live routing below (cursor := 32) (terminal := 146) (same := 176)
    (inverse := 177) (gate := 178) (child := 179) (lo := 180) (hi := 181) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have opened := live.request (bus := 76)
    (message := [c 41, c 18, c 81, k 0, k 0, c 4, c 11, c 32, c 173]) (by decide)
  have view := fieldView helpers keyed telescopes
    (live.request (bus := 47) (message := [c 41, c 18, k 1]) (by decide))
    (live.request (bus := 77) (message := [c 41, c 18, c 88, c 133]) (by decide))
    (live.request (bus := 64) (message := [c 4, c 71]) (by decide)) opened
    (live.child_lt (parent := 164) (child := 173) (lo := 174) (hi := 175) (by decide) (by decide)
      (telescope_rank store.batch checked opened)) none reduces
    (live.request (bus := 80) (message := [c 11, c 18, k 0]) (by decide))
  have absent := ReadsOccurs.absent helpers.occurs
    (live.request (bus := 47) (message := [c 146, c 18, k 0]) (by decide))
  refine ⟨walked ++ [closeArguments (Arrays.readArray d traces (cell r.cur 4))
    (Arrays.readArray d traces (cell r.cur 11)) (readExpr d traces (cell r.cur 146))], true, rfl,
        ?_⟩
  rw [fields, domains]
  refine ⟨.erased _ _ _ _ _ _ _ _ _ _ _ _ _ fold view (keyed.formers.occurs absent),
    separated.snoc fun depth A mem => ?_⟩
  exact closeArguments_clear _ (clearDomains depth A mem)
    (clearTerminal depth A mem _ (by rw [subject]; exact List.mem_singleton_self _))

/-- Every unit request on `FamilyHyps` is a fold over the constructor's
fields. The telescope and judgment premises are used only below its rank. -/
theorem folds_of_request (store : Store key params pvs heights traces events d)
    (helpers : Helpers d traces events) (routing : Judgment.Routing key params pvs traces events)
    (checked : checkInventory key = true)
    {block recs ps levels pre motives least fields domains hyps calls recursive flag rank : F}
    (keyed : Keyed d traces b block recs levels)
    (targets : ReadsTarget d traces events b block recs ps levels pre motives)
    (telescopes : ReadsTelescope annotations Γ d traces events rank.val)
    (below : Point.Below key params pvs traces events (d.reading traces) Γ rank.val)
    (sent : ((69, [block, recs, ps, levels, pre, motives, least, fields, domains, hyps, calls,
      recursive, flag, rank]), (1 : F)) ∈ events) :
    Folds annotations Γ d traces b ps pre motives least fields domains hyps calls recursive
      flag := by
  induction height : rank.val using Nat.strong_induction_on
    generalizing fields domains hyps calls recursive flag rank with
  | ind _ ih =>
    subst height
    obtain ⟨m, among, r, live, payload⟩ := provider_of_request store.batch
      (checkInventory_bus checked (bus := 69) (members := hypsMembers) (by simp [rules]))
      (by decide) sent
    simp only [hypsMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl
    all_goals
      simp only [hypsNil, hypsPlain, hypsRecursive, hypsErased, List.map_cons, List.map_nil, total,
        List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
    · exact nil_row store live
    · have before := live.request (bus := 69) (message := [c 4, c 96, c 65, c 110, c 72, c 51, c 48,
        c 86, c 79, c 41, c 11, c 103, c 93, c 139]) (by decide)
      have lt := live.child_lt (parent := 132) (child := 139) (lo := 140) (hi := 141) (by decide)
        (by decide) (fold_rank store.batch checked before)
      exact plain_row store helpers live keyed
        (ih _ lt (telescopes.mono lt.le) (below.mono lt.le) before rfl)
    · have before := live.request (bus := 69) (message := [c 27, c 240, c 170, c 270, c 177, c 153,
        c 132, c 198, c 191, c 205, c 184, c 212, c 219, c 322]) (by decide)
      have lt := live.child_lt (parent := 304) (child := 322) (lo := 323) (hi := 324) (by decide)
        (by decide) (fold_rank store.batch checked before)
      exact recursive_row store helpers routing checked live keyed targets telescopes below
        (ih _ lt (telescopes.mono lt.le) (below.mono lt.le) before rfl)
    · have before := live.request (bus := 69) (message := [c 18, c 119, c 88, c 133, c 95, c 74,
        c 71, c 109, c 102, c 64, c 25, c 126, c 116, c 182]) (by decide)
      have lt := live.child_lt (parent := 164) (child := 182) (lo := 183) (hi := 184) (by decide)
        (by decide) (fold_rank store.batch checked before)
      exact erased_row store helpers routing checked live keyed telescopes below
        (ih _ lt (telescopes.mono lt.le) (below.mono lt.le) before rfl)

end VLean.K.Family.Recursive
