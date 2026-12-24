import Proof.K.Nested.Recursor.Shape

/-! NpResAll, NpRecTyDom, NpRecTy and NpRuleAgree: the resolution of the
generated binders, and the comparison of a stored recursor type or right-hand
side with the generated one. The typing and comparison judgments are those of
one stage bundle `S`, at index 4. -/

set_option autoImplicit false
namespace VLean.K.Nested.Recursor
open Swirl Expressions Core Core.Families.Nested Core.Families.Nested.PublicCheck
open Judgment.Normal (provider_of_request)
open Shift (readTerm readTerms)
open Typing (levelNames Request GeneratedScope Typed)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {b first : F} {p : PublicBlock} {w : RelaxedWitness}
  {source : Environment} {S : StageBundle}

/-- A unit NpResAll request resolves every entry from its index on. -/
theorem npResAll_of_request (set : Setting key params pvs heights traces events d b first p w)
    {view : ConLeche.Env} (resolve : Tables.ResolveReads events d b first source view 2)
    {r j xs i : F} (sent : Request events 382 [b, first, r, j, xs, i]) :
    ∀ e ∈ (readTerms (levelNames p.original.large) d traces xs).drop i.val, ResolvesAt source view e := by
  induction size : (readTerms (levelNames p.original.large) d traces xs).length - i.val
      using Nat.strong_induction_on generalizing i with
  | ind _ ih =>
    obtain ⟨m, among, row, live, message⟩ :=
      provider_of_request set.store.batch (checkedBus set.checked (bus := 382) (rows := resMembers)
        (by simp [buses])) (by decide) sent
    simp only [resMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _, _, _, _] = _ at message
      simp only [total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
    · have length := (Occur.array_length set.store live (start := 46) (by decide)).1
      rw [show cell row.cur (46 + 4) = cell row.cur 40 from
        live.column (col := 50) (rhs := c 40) (by decide)] at length
      intro e mem
      rw [List.drop_eq_nil_of_le (by rw [readTerms, List.length_map, length])] at mem
      cases mem
    · have next := valAddOne (live.natBound (col := 23) (by decide))
      have entry := Occur.getTermAt set.store set.helpers.get (levelNames p.original.large)
        (live.request (bus := 8) (message := [c 32, c 23, c 4]) (by decide))
      have resolved := Tables.npRes_of_request set.store set.helpers.tables (levelNames p.original.large)
        rfl resolve (level := 2) (live.request (bus := 399) (message := [c 13, c 20, k 2, c 4]) (by decide))
      simp only [total] at entry resolved
      obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp entry
      have rest := ih _ (by simp only [total, next]; omega) (live.request (bus := 382)
        (message := [c 13, c 20, c 29, c 26, c 32, k 1 +ₑ c 23]) (by decide)) rfl
      simp only [total, next] at rest
      intro e mem
      rw [List.drop_eq_getElem_cons inside, value] at mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact resolved
      · exact rest e later

/-- `NpRecTyDom(r, n)`: below `n`, the opened domains of the stored and the
generated type of recursor `r` are compared at their own depth. -/
def DomainsPrefix (source : Environment) (S : StageBundle) (p : PublicBlock) (w : RelaxedWitness)
    (r n : Nat) : Prop :=
  ∀ rc g, p.recursors[r]? = some rc → w.gtys[r]? = some g →
    ∀ j < n, ∃ sfvs srest gfvs grest x y,
      ConLeche.openPisAtFvars (p.recPrefix + rc.numIndices + 1) (stored p rc.constant.type) 0 =
        some (sfvs, srest) ∧
      ConLeche.openPisAtFvars (p.recPrefix + rc.numIndices + 1) g 0 = some (gfvs, grest) ∧
      sfvs[j]? = some x ∧ gfvs[j]? = some y ∧ S.streamCompare source j x.fvarTypeD y.fvarTypeD

/-- The type entries of one row: the stored type, and the generated type in
the level representation. -/
theorem Setting.types (set : Setting key params pvs heights traces events d b first p w)
    (generated : GeneratedScope p w) {r id ni tgt nr ty cls gty : F}
    (sent : Request events 228 [b, first, r, id, ni, tgt, nr, ty, cls, gty]) :
    ∃ rc, p.recursors[r.val]? = some rc ∧ rc.numIndices = ni.val ∧
      rc.constant.type = readExpr d traces ty ∧
      w.gtys[r.val]? = some (readTerm (levelNames p.original.large) d traces gty) := by
  obtain ⟨rc, _, atRec, type, indices, _⟩ := set.entries.recursors sent
  obtain ⟨_, _, _, _, atType⟩ := set.block.recursors sent
  refine ⟨rc, atRec, indices, type, ?_⟩
  rw [atType]
  exact congrArg some (stored_eq (generated _ (List.mem_of_getElem? atType))).symm

theorem npRecTyDom_of_request (set : Setting key params pvs heights traces events d b first p w)
    (generated : GeneratedScope p w)
    (typed : Typed events d traces b first 4 source p.original.large S)
    {r n : F} (sent : Request events 380 [b, first, r, n]) :
    DomainsPrefix source S p w r.val n.val := by
  induction size : n.val using Nat.strong_induction_on generalizing n with
  | ind _ ih =>
    obtain ⟨m, among, row, live, message⟩ :=
      provider_of_request set.store.batch (checkedBus set.checked (bus := 380) (rows := domMembers)
        (by simp [buses])) (by decide) sent
    simp only [domMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _, _] = _ at message
      simp only [total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl⟩ := message
      subst size
    · intro _ _ _ _ j lt
      exact (Nat.not_lt_zero j lt).elim
    · have next := valAddOne (live.natBound (col := 117) (by decide))
      have earlier := ih _ (by omega : (cell row.cur 117).val < _)
        (live.request (bus := 380) (message := [c 27, c 37, c 126, c 117]) (by decide)) rfl
      obtain ⟨rc, atRec, indices, type, atType⟩ := set.types generated (live.request (bus := 228)
        (message := [c 27, c 37, c 126, c 136, c 120, c 172, c 123, c 175, c 34, c 56]) (by decide))
      obtain ⟨_, _, _, _, _, before, _⟩ := set.entries.header (live.request (bus := 222)
        (message := [c 27, c 37, c 101, c 98, c 83, c 71, c 68, c 86, c 74, c 92, c 77, c 80, c 89,
          c 95, c 104, c 110, c 65, c 107]) (by decide))
      have depth := val_add_three (x := 1) (by decide) (live.natBound (col := 104) (by decide))
        (live.natBound (col := 120) (by decide))
      have openS := Tele.npOpen_of_request set.store set.helpers.opened set.helpers.concat set.helpers.one
        (levelNames p.original.large) (live.request (bus := 202)
          (message := [c 175, (k 1 +ₑ c 104) +ₑ c 120, k 0, c 129, c 160]) (by decide))
      have openG := Tele.npOpen_of_request set.store set.helpers.opened set.helpers.concat set.helpers.one
        (levelNames p.original.large) (live.request (bus := 202)
          (message := [c 56, (k 1 +ₑ c 104) +ₑ c 120, k 0, c 40, c 47]) (by decide))
      have getS := Occur.getTermAt set.store set.helpers.get (levelNames p.original.large)
        (live.request (bus := 8) (message := [c 129, c 117, c 184]) (by decide))
      have getG := Occur.getTermAt set.store set.helpers.get (levelNames p.original.large)
        (live.request (bus := 8) (message := [c 40, c 117, c 193]) (by decide))
      have stream := typed.stream (live.request (bus := 268)
        (message := [c 27, c 37, k 4, c 169, c 117, c 187, c 196]) (by decide))
      obtain ⟨_, nodeS, tagS, _, typeS, _⟩ := Apps.expr_at set.store live (start := 184) (by decide)
      obtain ⟨_, nodeG, tagG, _, typeG, _⟩ := Apps.expr_at set.store live (start := 193) (by decide)
      have kindS := live.column (col := 185) (rhs := k 1) (by decide)
      have kindG := live.column (col := 194) (rhs := k 1) (by decide)
      have fvarS : (readTerm (levelNames p.original.large) d traces (cell row.cur 184)).fvarTypeD =
          readTerm (levelNames p.original.large) d traces (cell row.cur 187) := by
        simp [readTerm, nodeS, construct, tagS, typeS, kindS, total, CoreSoundness.term,
          ConLeche.Expr.fvarTypeD]
      have fvarG : (readTerm (levelNames p.original.large) d traces (cell row.cur 193)).fvarTypeD =
          readTerm (levelNames p.original.large) d traces (cell row.cur 196) := by
        simp [readTerm, nodeG, construct, tagG, typeG, kindG, total, CoreSoundness.term,
          ConLeche.Expr.fvarTypeD]
      simp only [total] at indices type atType before openS openG getS getG stream
      have depthEq : (1 + cell row.cur 104 + cell row.cur 120).val = p.recPrefix + rc.numIndices + 1 := by
        rw [depth, ← before, ← indices, show (1 : F).val = 1 from rfl]
        omega
      rw [depthEq, show (0 : F).val = 0 from rfl] at openS openG
      intro rc' g atRec' atG j lt
      rw [next] at lt
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with before | rfl
      · exact earlier rc' g atRec' atG j before
      · cases Option.some.inj (atRec'.symm.trans atRec)
        cases Option.some.inj (atG.symm.trans atType)
        exact ⟨_, _, _, _, _, _, by rw [stored, type]; exact openS, openG, getS, getG, by rw [fvarS, fvarG]; exact stream⟩

/-- A unit NpRecTy request compares the stored type with the generated one, as
`RecTypeAt` states it. -/
theorem npRecTy_of_request (set : Setting key params pvs heights traces events d b first p w)
    (generated : GeneratedScope p w)
    (typed : Typed events d traces b first 4 source p.original.large S)
    {r : F} (sent : Request events 379 [b, first, r]) :
    ∀ rc g, p.recursors[r.val]? = some rc → w.gtys[r.val]? = some g →
      RecTypeAt source S (recursorFormals p.original) (p.recPrefix + rc.numIndices + 1)
        (encode (recursorFormals p.original) rc.constant.type) g := by
  obtain ⟨m, among, row, live, message⟩ :=
    provider_of_request set.store.batch (checkedBus set.checked (bus := 379) (rows := recTyMembers)
      (by simp [buses])) (by decide) sent
  cases List.mem_singleton.mp among
  change [_, _, _] = _ at message
  simp only [total, List.cons.injEq, and_true] at message
  obtain ⟨rfl, rfl, rfl⟩ := message
  have entry := live.request (bus := 228)
    (message := [c 27, c 37, c 135, c 145, c 129, c 181, c 132, c 184, c 34, c 56]) (by decide)
  have header := live.request (bus := 222)
    (message := [c 27, c 37, c 101, c 98, c 83, c 71, c 68, c 86, c 74, c 92, c 77, c 80, c 89,
      c 95, c 104, c 110, c 65, c 107]) (by decide)
  obtain ⟨rc, atRec, indices, type, atType⟩ := set.types generated entry
  obtain ⟨universes, _, isLarge⟩ := set.block.header header
  obtain ⟨_, _, _, _, _, before, _⟩ := set.entries.header header
  have closed := set.closed (live.natBound (col := 71) (by decide)) (live.natBound (col := 98) (by decide))
    universes isLarge (live.request (bus := 194) (message := [c 184, k 0]) (by decide))
    (live.request (bus := 195) (message := [c 184]) (by decide))
    (live.request (bus := 190) (message := [c 184, k 0, c 71 +ₑ c 98]) (by decide))
  have closedG := Occur.npNoFv_of_request set.store set.helpers.noFvar (levelNames p.original.large)
    (live.request (bus := 195) (message := [c 56]) (by decide))
  have infer := typed.infer (live.request (bus := 253)
    (message := [c 27, c 37, k 4, c 117, k 0, c 184, c 120]) (by decide))
  have depth := val_add_three (x := 1) (by decide) (live.natBound (col := 104) (by decide))
    (live.natBound (col := 129) (by decide))
  have openS := Tele.npOpen_of_request set.store set.helpers.opened set.helpers.concat set.helpers.one
    (levelNames p.original.large) (live.request (bus := 202)
      (message := [c 184, (k 1 +ₑ c 104) +ₑ c 129, k 0, c 138, c 169]) (by decide))
  have openG := Tele.npOpen_of_request set.store set.helpers.opened set.helpers.concat set.helpers.one
    (levelNames p.original.large) (live.request (bus := 202)
      (message := [c 56, (k 1 +ₑ c 104) +ₑ c 129, k 0, c 40, c 47]) (by decide))
  have domains := npRecTyDom_of_request set generated typed (live.request (bus := 380)
    (message := [c 27, c 37, c 135, (k 1 +ₑ c 104) +ₑ c 129]) (by decide))
  have stream := typed.stream (live.request (bus := 268)
    (message := [c 27, c 37, k 4, c 178, (k 1 +ₑ c 104) +ₑ c 129, c 169, c 47]) (by decide))
  have sort := sort_at set.store live (levelNames p.original.large) (start := 120) (by decide) (by decide)
  simp only [total] at indices type atType before closed closedG infer openS openG domains stream
  have depthEq : (1 + cell row.cur 104 + cell row.cur 129).val = p.recPrefix + rc.numIndices + 1 := by
    rw [depth, ← before, ← indices, show (1 : F).val = 1 from rfl]
    omega
  rw [depthEq, show (0 : F).val = 0 from rfl] at openS openG
  rw [depthEq] at domains stream
  intro rc' g atRec' atG
  cases Option.some.inj (atRec'.symm.trans atRec)
  cases Option.some.inj (atG.symm.trans atType)
  obtain ⟨u, sort⟩ := sort
  rw [type, ← closed.encoded]
  rw [sort] at infer
  refine ⟨⟨closed.bound, closed.noFvar, closedG, closed.defined⟩, ⟨u, infer⟩, _, _, _, _, openS, openG, ?_, stream⟩
  intro j lt
  obtain ⟨_, _, _, _, x, y, domS, domG, atS, atG', compared⟩ := domains rc _ atRec atType j lt
  rw [stored, type] at domS
  cases Option.some.inj (openS.symm.trans domS)
  cases Option.some.inj (openG.symm.trans domG)
  exact ⟨x, y, atS, atG', compared⟩

/-- A unit NpRuleAgree request compares a stored right-hand side with the
generated one, as `RuleAgreeAt` states it. The generated term must have
declared universe names, which NpRuleOk checks on the same entry. -/
theorem npRuleAgree_of_request (set : Setting key params pvs heights traces events d b first p w)
    (typed : Typed events d traces b first 4 source p.original.large S)
    {r j : F} (sent : Request events 381 [b, first, r, j]) :
    ∀ rc rule gens g, p.recursors[r.val]? = some rc → rc.rules[j.val]? = some rule →
      w.gens[r.val]? = some gens → gens[j.val]? = some g →
      g.allLevelParamsDefined (recursorFormals p.original) = true →
      RuleAgreeAt source S (recursorFormals p.original)
        (encode (recursorFormals p.original) rule.rhs) g := by
  obtain ⟨m, among, row, live, message⟩ :=
    provider_of_request set.store.batch (checkedBus set.checked (bus := 381) (rows := agreeMembers)
      (by simp [buses])) (by decide) sent
  cases List.mem_singleton.mp among
  change [_, _, _, _] = _ at message
  simp only [total, List.cons.injEq, and_true] at message
  obtain ⟨rfl, rfl, rfl, rfl⟩ := message
  obtain ⟨rc, rule, gens, atRec, atRule, _, _, rhs, atGens, atGen⟩ := set.entries.rules
    (live.request (bus := 229) (message := [c 27, c 58, c 140, c 134, c 34, c 137, c 143, c 61])
      (by decide))
  obtain ⟨universes, _, isLarge⟩ := set.block.header (live.request (bus := 222)
    (message := [c 27, c 58, c 118, c 115, c 100, c 88, c 85, c 103, c 91, c 109, c 94, c 97, c 106,
      c 112, c 121, c 127, c 82, c 124]) (by decide))
  have closed := set.closed (live.natBound (col := 88) (by decide)) (live.natBound (col := 115) (by decide))
    universes isLarge (live.request (bus := 194) (message := [c 143, k 0]) (by decide))
    (live.request (bus := 195) (message := [c 143]) (by decide))
    (live.request (bus := 190) (message := [c 143, k 0, c 88 +ₑ c 115]) (by decide))
  have closedG := Occur.npNoFv_of_request set.store set.helpers.noFvar (levelNames p.original.large)
    (live.request (bus := 195) (message := [c 61]) (by decide))
  have inferS := typed.infer (live.request (bus := 253)
    (message := [c 27, c 58, k 4, c 70, k 0, c 143, c 161]) (by decide))
  have inferG := typed.infer (live.request (bus := 253)
    (message := [c 27, c 58, k 4, c 73, k 0, c 61, c 152]) (by decide))
  have types := typed.stream (live.request (bus := 268)
    (message := [c 27, c 58, k 4, c 76, k 0, c 161, c 152]) (by decide))
  have terms := typed.stream (live.request (bus := 268)
    (message := [c 27, c 58, k 4, c 79, k 0, c 143, c 61]) (by decide))
  simp only [total] at rhs atGen closed closedG inferS inferG types terms
  intro rc' rule' gens' g atRec' atRule' atGens' atG defined
  cases Option.some.inj (atRec'.symm.trans atRec)
  cases Option.some.inj (atRule'.symm.trans atRule)
  cases Option.some.inj (atGens'.symm.trans atGens)
  cases Option.some.inj (atG.symm.trans atGen)
  rw [rhs, ← closed.encoded, ← stored_eq defined]
  exact ⟨⟨closed.bound, closed.noFvar, closedG, closed.defined⟩, _, _, inferS, inferG, types, terms⟩

end VLean.K.Nested.Recursor
