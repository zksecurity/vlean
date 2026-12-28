import Proof.K.Nested.Iota.Parts
import Proof.K.Nested.Iota.Lists

/-! `NpIota` and `NpIotaAll`: the equation of one rule, and of all rules of a
block. -/

set_option autoImplicit false
namespace VLean.K.Nested.Iota
open Swirl Expressions
open CoreSoundness (Names term level)
open Compare (Setting UnitRequest)
open Core.Families.Nested.PublicCheck (indexNames formals encode RulePartsAt AnnotationListAt)
open Judgment.Normal (Active provider_of_request)
open Shift (readTerm readTerms)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {names : Names} {sh : ConLeche.BlockShape} {pre large : Nat}
  {find : ConLeche.Name → Option ConLeche.ConstantInfo} {annotations : Nat → Option Nat}

/-- Rule `j` of recursor `i` satisfies the certificate's `iota` clause at the
firing mode that installation computes. -/
def RuleMeaning (sh : ConLeche.BlockShape) (find : ConLeche.Name → Option ConLeche.ConstantInfo)
    (annotations : Nat → Option Nat) (i j : Nat) : Prop :=
  ∃ rc rl, sh.recs[i]? = some rc ∧ rc.rules[j]? = some rl ∧
    RulePartsAt annotations find rc.cvR rc.mI rc.rP j { rl with fire := ConLeche.recFire sh rc }

theorem npIota_of_request (set : Setting key params pvs heights traces events d)
    (checked : checkInventory key = true) (look : Lookups events d traces names) (named : Named names)
    (own : ∀ i, names.levelParam (large + i) = indexNames.levelParam i) {b first i j : F}
    (block : BlockReads events d traces names b first sh pre large find annotations)
    (sent : UnitRequest events 393 [b, first, i, j]) :
    RuleMeaning sh find annotations i.val j.val := by
  obtain ⟨m, among, r, live, message⟩ :=
    provider_of_request set.store.batch (checkedBus checked (rows := ruleMembers) (by simp [buses]))
      (by decide : 393 ≠ 2) sent
  simp only [ruleMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  · change [cell r.cur 48, cell r.cur 108, cell r.cur 140, cell r.cur 120] = _ at message
    simp only [List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl, rfl⟩ := message
    obtain ⟨rc, rl, found, rule, minor⟩ := npPartsOf_of_request set checked look block
      (live.request (bus := 388) (message := [c 48, c 108, c 140, c 120, c 94, c 123, c 152, c 133]) (by decide))
    obtain ⟨rc', rl', cv, np, nf, parent, found', rule', ctor, at_⟩ :=
      npPartsAt_of_request set checked look named own block
        (live.request (bus := 389) (message := [c 48, c 108, c 140, c 120, c 101, c 123, c 152, c 133]) (by decide))
    cases found.symm.trans found'
    cases rule.symm.trans rule'
    have same := npLvlEqL_of_request set checked look
      (live.request (bus := 390) (message := [c 48, c 108, c 94, c 101, k 0]) (by decide))
    exact ⟨rc, rl, found, rule, ⟨cv, np, nf, parent, _, _, minor, ctor, at_, rfl, rfl, rfl,
      .inl (listRel_of_from _ _ _ same)⟩⟩
  · change [cell r.cur 48, cell r.cur 120, cell r.cur 241, cell r.cur 193] = _ at message
    simp only [List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl, rfl⟩ := message
    obtain ⟨rc, rl, found, rule, minor⟩ := npPartsOf_of_request set checked look block
      (live.request (bus := 388) (message := [c 48, c 120, c 241, c 193, c 106, c 196, c 305, c 218]) (by decide))
    obtain ⟨rc', rl', cv, np, nf, parent, found', rule', ctor, at_⟩ :=
      npPartsAt_of_request set checked look named own block
        (live.request (bus := 389) (message := [c 48, c 120, c 241, c 193, c 113, c 196, c 305, c 218]) (by decide))
    cases found.symm.trans found'
    cases rule.symm.trans rule'
    obtain ⟨rc', rl', found', rule', name, _⟩ := block.rule
      (live.request (bus := 229) (message := [c 48, c 120, c 241, c 193, c 73, c 215, c 251, c 123]) (by decide))
    cases found.symm.trans found'
    cases rule.symm.trans rule'
    obtain ⟨rc', found', _, _, _, _, type⟩ := block.recursor (live.request (bus := 228)
      (message := [c 48, c 120, c 241, c 269, c 209, c 293, c 212, c 296, c 55, c 132]) (by decide))
    cases found.symm.trans found'
    obtain ⟨cv', parent', ctor', lps, ctype, bound⟩ := block.constructor
      (live.request (bus := 245) (message := [c 48, c 120, c 73, c 45, c 97, c 61, c 58]) (by decide))
    rw [← name] at ctor'
    cases ctor.symm.trans ctor'
    obtain ⟨largeEq, _⟩ := block.header (live.request (bus := 222)
      (message := [c 48, c 120, c 177, c 174, c 159, c 147, c 144, c 162, c 150, c 168, c 153, c 156,
        c 165, c 171, c 180, c 186, c 141, c 183]) (by decide))
    obtain ⟨rc', found', ⟨_, fire⟩ | ⟨one, _⟩⟩ := npFire_of_request set checked look block
      (live.request (bus := 385) (message := [c 48, c 120, c 241, k 0, k 0, k 0]) (by decide))
    swap
    · exact absurd (show (0 : F) = 1 from one) (by decide)
    cases found.symm.trans found'
    have usLen : (Arrays.readLevels traces (cell r.cur 203)).length = (cell r.cur 207).val :=
      (levels_length set live (start := 203) (by decide)).1
    have arity : cell r.cur 207 = cell r.cur 45 := live.column (col := 207) (rhs := c 45) (by decide)
    have params' := (look.levelParams (live.request (bus := 48) (message := [c 203, c 147]) (by decide))).2
    simp only [total] at params' largeEq
    rw [usLen, arity, largeEq] at params'
    have levels : cv.levelParams.map .param = readLvls names traces (cell r.cur 203) := by
      rw [readLvls, params', lps]
      simp only [formals, List.map_map]
      exact List.map_congr_left fun i _ => congrArg ConLeche.Level.param (own i).symm
    have formal : (formals (cell r.cur 45).val).length = (cell r.cur 45).val := by simp [formals]
    have specialized : cv.type.instantiateLevelParams cv.levelParams (cv.levelParams.map .param) =
        readTerm names d traces (cell r.cur 64) := by
      have inst := look.levelInst
        (live.request (bus := 174) (message := [c 97, c 203, c 64]) (by decide))
      simp only [total] at inst lps ctype bound
      rw [levels, ctype, lps, readTerm, inst]
      exact (term_instantiate named (Typing.formals_nodup _) (by rw [formal, usLen, arity])
        (by rw [formal]; exact bound)).symm
    have ofRec := look.strip (live.request (bus := 199) (message := [c 296, c 61, c 244, c 260]) (by decide))
    have ofCtor := look.strip (live.request (bus := 199) (message := [c 64, c 61, c 225, c 232]) (by decide))
    have paramsEq := annotationList_of_from (npAnnL_of_request set checked look named block
      (live.request (bus := 392) (message := [c 48, c 120, c 244, c 225, k 0]) (by decide)))
    have fieldsEq := annotationList_of_from (npAnnL_of_request set checked look named block
      (live.request (bus := 392) (message := [c 48, c 120, c 106, c 113, k 0]) (by decide)))
    rw [← type] at ofRec
    refine ⟨rc, rl, found, rule, ⟨cv, _, _, parent, _, _, minor, ctor, at_, rfl, rfl, rfl,
      .inr ⟨fire, ⟨_, _, _, readTerm names d traces (cell r.cur 232), ofRec, ?_, paramsEq⟩, fieldsEq⟩⟩⟩
    simp only [ConLeche.RecRule.ctorLevels, fire]
    rw [specialized]
    exact ofCtor

/-- Every rule before position `(i, j)`, in the order of recursors and then
of rules, satisfies its clause. -/
def BeforeMeaning (sh : ConLeche.BlockShape) (find : ConLeche.Name → Option ConLeche.ConstantInfo)
    (annotations : Nat → Option Nat) (i j : Nat) : Prop :=
  ∀ i' j', (i' < i ∧ (∃ rc, sh.recs[i']? = some rc ∧ j' < rc.rules.length)) ∨ (i' = i ∧ j' < j) →
    RuleMeaning sh find annotations i' j'

theorem npIotaAll_of_request (set : Setting key params pvs heights traces events d)
    (checked : checkInventory key = true) (look : Lookups events d traces names) (named : Named names)
    (own : ∀ i, names.levelParam (large + i) = indexNames.levelParam i) {b first i j : F}
    (block : BlockReads events d traces names b first sh pre large find annotations)
    (sent : UnitRequest events 394 [b, first, i, j]) :
    BeforeMeaning sh find annotations i.val j.val := by
  induction outer : i.val using Nat.strong_induction_on generalizing i j with
  | ind _ ihOuter =>
  subst outer
  induction inner : j.val using Nat.strong_induction_on generalizing j with
  | ind _ ihInner =>
    subst inner
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request set.store.batch (checkedBus checked (rows := allMembers) (by simp [buses]))
        (by decide : 394 ≠ 2) sent
    simp only [allMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl
    · change [cell r.cur 45, cell r.cur 52, 0, 0] = _ at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl⟩ := message
      rintro i' j' (⟨lt, _⟩ | ⟨_, lt⟩) <;> exact absurd lt (Nat.not_lt_zero _)
    · change [cell r.cur 45, cell r.cur 52, cell r.cur 58, total params r (k 1 +ₑ c 55)] = _ at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl⟩ := message
      have next : (total params r (k 1 +ₑ c 55)).val = (cell r.cur 55).val + 1 :=
        val_succ (live.natBound (col := 55) (by decide))
      have before := ihInner (cell r.cur 55).val (by omega)
        (live.request (bus := 394) (message := [c 45, c 52, c 58, c 55]) (by decide)) rfl
      have here := npIota_of_request set checked look named own block
        (live.request (bus := 393) (message := [c 45, c 52, c 58, c 55]) (by decide))
      rw [next]
      rintro i' j' (earlier | ⟨rfl, lt⟩)
      · exact before i' j' (.inl earlier)
      · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | lt
        · exact here
        · exact before _ j' (.inr ⟨rfl, lt⟩)
    · change [cell r.cur 45, cell r.cur 55, total params r (k 1 +ₑ c 76), 0] = _ at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl⟩ := message
      have next : (total params r (k 1 +ₑ c 76)).val = (cell r.cur 76).val + 1 :=
        val_succ (live.natBound (col := 76) (by decide))
      have before := ihOuter (cell r.cur 76).val (by omega)
        (live.request (bus := 394) (message := [c 45, c 55, c 76, c 67]) (by decide)) rfl
      obtain ⟨rc, found, _, _, _, count, _⟩ := block.recursor (live.request (bus := 228)
        (message := [c 45, c 55, c 76, c 79, c 70, c 103, c 73, c 106, c 52, c 58]) (by decide))
      have same : cell r.cur 67 = cell r.cur 73 := live.column (col := 67) (rhs := c 73) (by decide)
      simp only [total] at before count found
      rw [same, ← count] at before
      rw [next]
      rintro i' j' (⟨lt, rc', found', short⟩ | ⟨_, lt⟩)
      · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | lt
        · cases found.symm.trans found'
          exact before _ j' (.inr ⟨rfl, short⟩)
        · exact before i' j' (.inl ⟨lt, rc', found', short⟩)
      · exact absurd lt (Nat.not_lt_zero _)

/-- A request at the end of the recursors is the certificate's whole `iota`
clause. -/
theorem iota_of_before (last : BeforeMeaning sh find annotations sh.recs.length 0) :
    ∀ rc ∈ sh.recs, ∀ (i : Nat) rl, rc.rules[i]? = some rl →
      RulePartsAt annotations find rc.cvR rc.mI rc.rP i { rl with fire := ConLeche.recFire sh rc } := by
  intro rc member i rl rule
  obtain ⟨r, inside, rfl⟩ := List.getElem_of_mem member
  have get := List.getElem?_eq_getElem inside
  obtain ⟨rc', rl', found, rule', parts⟩ :=
    last r i (.inl ⟨inside, _, get, (List.getElem?_eq_some_iff.mp rule).1⟩)
  cases get.symm.trans found
  cases rule.symm.trans rule'
  exact parts

end VLean.K.Nested.Iota
