import Proof.K.Nested.Iota.Inventory
import Proof.K.Nested.Iota.Names
import Proof.K.Nested.Compare.Rows
import Proof.K.Nested.Occur.Collections
import Proof.K.Nested.Tele
import Proof.K.Nested.Close

/-! The shared lookups of the `iota` rules at the names of one block.

Each clause of `Lookups` is the exact meaning of a unit request on one bus of
another family. All clauses are proved from the providers of those buses in
`lookups_of_setting`; none is a premise of the final theorems. The bus
`NpLevelParams` (48) has no other interpretation and is read here. -/

set_option autoImplicit false
namespace VLean.K.Nested.Iota
open Swirl Expressions
open CoreSoundness (Names term level)
open Compare (Setting UnitRequest)
open Judgment.Normal (Active provider_of_request)
open Shift (readTerm readTerms)
open Substitution (positionalNames substExpr positionalLookup)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- The layout checks of the shared providers used by these rules, beyond
the stores and helpers of `Compare.Setting`. -/
structure HelperChecks (key : OracleCircuit) : Prop where
  map : Close.MapChecks key
  spine : Spine.checkInventory key = true
  strip : Tele.checkStrip key = true
  piAll : Tele.checkPiAll key = true
  bvarSeq : Tele.checkBvarSeq key = true
  dropL : Tele.checkDrop key = true
  equivList : Substitution.checkEquivList key = true
  lvlEq : Substitution.checkLvlEq key = true
  levelParams : checkLevelParams key = true

/-- The levels of an array, at the names of the block. -/
noncomputable def readLvls (names : Names) (traces : List (Option Trace)) (us : F) : List ConLeche.Level :=
  (Arrays.readLevels traces us).map (level names)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {names : Names}

/-- The unit requests of the `iota` rules on the buses of the other families. -/
structure Lookups (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (names : Names) : Prop where
  get : ∀ {xs j e : F}, UnitRequest events 8 [xs, j, e] →
    (readTerms names d traces xs)[j.val]? = some (readTerm names d traces e)
  spine : ∀ {e head args : F}, UnitRequest events 15 [e, head, args] →
    (readTerm names d traces e).getAppFn = readTerm names d traces head ∧
      (readTerm names d traces e).getAppArgs = readTerms names d traces args
  levelParams : ∀ {us start : F}, UnitRequest events 48 [us, start] →
    start.val < 2 ^ 28 ∧ Arrays.readLevels traces us =
      (List.range (Arrays.readLevels traces us).length).map fun i => .param (start.val + i)
  reverse : ∀ {xs ys : F}, UnitRequest events 108 [xs, ys] →
    readTerms names d traces ys = (readTerms names d traces xs).reverse
  instLift : ∀ {e vs depth out : F}, UnitRequest events 168 [e, vs, depth, out] →
    readTerm names d traces out =
      (readTerm names d traces e).instantiateLift (readTerms names d traces vs) depth.val
  levelInst : ∀ {e us out : F}, UnitRequest events 174 [e, us, out] →
    readExpr d traces out =
      substExpr (positionalLookup (Arrays.readLevels traces us)) (readExpr d traces e)
  liftIdx : ∀ {n ea la xs ys : F}, UnitRequest events 175 [3, n, 0, 0, ea, la, xs, ys] →
    readTerms names d traces ea = [] →
    readTerms names d traces ys =
      (readTerms names d traces xs).mapIdx fun j x => x.liftLooseBVars n.val j
  drop : ∀ {n ea la xs ys : F}, UnitRequest events 175 [4, n, 0, 0, ea, la, xs, ys] →
    readTerms names d traces ys = (readTerms names d traces xs).map (ConLeche.Expr.dropVars n.val)
  dropLift : ∀ {n m q ea la xs ys : F}, UnitRequest events 175 [5, n, m, q, ea, la, xs, ys] →
    readTerms names d traces ys = (readTerms names d traces xs).map
      fun x => (x.dropVars n.val).liftLooseBVars m.val q.val
  take : ∀ {xs n ys : F}, UnitRequest events 197 [xs, n, ys] →
    readTerms names d traces ys = (readTerms names d traces xs).take n.val
  dropL : ∀ {xs n ys : F}, UnitRequest events 198 [xs, n, ys] →
    readTerms names d traces ys = (readTerms names d traces xs).drop n.val
  strip : ∀ {e n ds body : F}, UnitRequest events 199 [e, n, ds, body] →
    (readTerm names d traces e).stripPis n.val =
      some (readTerms names d traces ds, readTerm names d traces body)
  piAll : ∀ {e n ds res : F}, UnitRequest events 201 [e, n, ds, res] →
    (readTerm names d traces e).piBinders =
        (readTerms names d traces ds, readTerm names d traces res) ∧
      n.val = (readTerms names d traces ds).length
  bvarSeq : ∀ {xs top : F}, UnitRequest events 205 [xs, top] →
    (readTerms names d traces xs).length ≤ top.val ∧
      readTerms names d traces xs = (List.range (readTerms names d traces xs).length).map
        fun i => ConLeche.Expr.bvar (top.val - 1 - i)
  lvlEq : ∀ {x y : F}, UnitRequest events 219 [x, y] →
    (readTerm names d traces x).lvlEq (readTerm names d traces y) = true

/-- A unit `NpLevelParams(us, start)` request lists consecutive parameters. -/
theorem levelParams_of_request (set : Setting key params pvs heights traces events d)
    (checked : checkLevelParams key = true) {us start : F} (sent : UnitRequest events 48 [us, start]) :
    start.val < 2 ^ 28 ∧ Arrays.readLevels traces us =
      (List.range (Arrays.readLevels traces us).length).map fun i => .param (start.val + i) := by
  induction rank : us.val using Nat.strong_induction_on generalizing us with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request set.store.batch checked (by decide : 48 ≠ 2) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · change [cell r.cur 15, cell r.cur 12] = [us, start] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
      refine ⟨live.natBound (col := 12) (by decide), ?_⟩
      rw [Compare.levels_nil set live (start := 15) (by decide) (by decide)]
      rfl
    · change [cell r.cur 28, cell r.cur 18] = [us, start] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
      have view : Arrays.View .level traces (cell r.cur 28) (cell r.cur 29) (cell r.cur 30)
          (cell r.cur 31) (cell r.cur 32) :=
        Arrays.view set.store.batch set.store.arrays (tail := [cell r.cur 33])
          (live.record (bus := 6) (start := 28) (width := 6) (by decide))
      have tag := live.column (col := 29) (rhs := k 1) (by decide)
      have prior := live.column (col := 30) (rhs := c 12) (by decide)
      have entry := live.column (col := 31) (rhs := c 21) (by decide)
      have kind := live.column (col := 22) (rhs := k 1) (by decide)
      have index := live.column (col := 23) (rhs := .add (.add (k (-1)) (c 18)) (c 32)) (by decide)
      simp only [total] at tag prior entry kind index
      obtain ⟨below, step⟩ : (cell r.cur 12).val < (cell r.cur 28).val ∧
          Arrays.Kind.level.read traces (cell r.cur 28) =
            Arrays.Kind.level.read traces (cell r.cur 12) ++ [cell r.cur 21] := by
        rcases view.cases with ⟨zero, _⟩ | ⟨_, lt, step⟩
        · exact absurd (tag.symm.trans zero) (by decide)
        · rw [prior] at lt step
          rw [entry] at step
          exact ⟨lt, step⟩
      obtain ⟨small, before⟩ := ih _ (rank ▸ below)
        (live.request (bus := 48) (message := [c 12, c 18]) (by decide)) rfl
      refine ⟨small, ?_⟩
      change (cell r.cur 18).val < _ at small
      have shape := LevelNorm.shape_of_record set.store.batch set.checks.levels.air (a := r.cur)
        (start := 21) (live.record (bus := 4) (start := 21) (width := 7) (by decide))
      have param := shape.param_of_tag kind
      have len := view.length
      have short := view.bound
      rw [step, List.length_append, List.length_singleton] at len
      have position : (cell r.cur 23).val =
          (cell r.cur 18).val + (Arrays.Kind.level.read traces (cell r.cur 12)).length := by
        have sum : 1 + cell r.cur 23 = cell r.cur 18 + cell r.cur 32 := by rw [index]; grind
        have eq := congrArg Fin.val sum
        rw [Fin.val_add, Fin.val_add] at eq
        change (1 + (cell r.cur 23).val) % 2013265921 = _ % 2013265921 at eq
        have := (cell r.cur 23).isLt
        omega
      rw [position] at param
      have split : Arrays.readLevels traces (cell r.cur 28) = Arrays.readLevels traces (cell r.cur 12) ++
          [.param ((cell r.cur 18).val + (Arrays.readLevels traces (cell r.cur 12)).length)] := by
        simp only [Arrays.readLevels, step, List.map_append, List.map_cons, List.map_nil, param,
          List.length_map]
      change Arrays.readLevels traces (cell r.cur 12) = List.map
        (fun i => .param ((cell r.cur 18).val + i))
          (List.range (Arrays.readLevels traces (cell r.cur 12)).length) at before
      rw [split, List.length_append, List.length_singleton, List.range_succ, List.map_append, ← before]
      rfl

theorem lookups_of_setting (set : Setting key params pvs heights traces events d)
    (checks : HelperChecks key) (named : Named names) : Lookups events d traces names := by
  have reader : Arrays.withLevels d traces = d := by
    rw [Arrays.withLevels, ← set.readLevel, ← set.readLevels]
  have store := set.store
  have lifted : Judgment.Application.Store key params pvs heights traces events
      (Arrays.withLevels d traces) := reader.symm ▸ store
  have renamed (xs : F) : (readTerms (positionalNames names.constant) d traces xs).map
      (TermAdmission.PublicRename.renameExpr id (onLevels names)) = readTerms names d traces xs := by
    simp only [readTerms, List.map_map, Function.comp_def, term_onLevels]
  have mapped {op n1 n2 n3 ea la xs ys : F}
      (sent : UnitRequest events 175 [op, n1, n2, n3, ea, la, xs, ys]) :
      Close.MapMeaning names.constant d traces op n1 n2 n3 ea la xs ys := by
    have h := Close.npMap_of_request lifted checks.map names.constant sent
    rwa [reader] at h
  constructor
  · exact fun sent => Occur.getTermAt store set.checks.get names sent
  · exact fun sent => CoreSoundness.spineAgreement _ _ _ _ _ (Spine.readsSpine store checks.spine sent)
  · exact levelParams_of_request set checks.levelParams
  · intro xs ys sent
    simp only [readTerms, ArrayOps.reverseReads store set.checks.reverse set.checks.concat sent,
      List.map_reverse]
  · exact Lift.npInstLift_of_request store checks.map.lift checks.map.instLift set.checks.get names
  · intro e us out sent
    have h := Substitution.npLInst_of_request lifted checks.map.levels checks.map.get
      checks.map.levelConcat checks.map.lsubst checks.map.lsubstArray checks.map.linst sent
    simpa only [Substitution.readTerm, reader] using h
  · intro n ea la xs ys sent empty
    have h := (mapped sent)
    have none : readTerms (positionalNames names.constant) d traces ea = [] := by
      simpa [readTerms] using empty
    simp only [Close.MapMeaning, true_or, ite_true, none, Fin.val_zero, List.drop_zero] at h
    have eq := congrArg (List.map (TermAdmission.PublicRename.renameExpr id (onLevels names))) h.2
    rw [renamed] at eq
    rw [eq, ← renamed xs]
    change List.map _ (List.mapIdx _ _) = _
    apply List.ext_getElem? fun i => ?_
    simp only [List.getElem?_map, List.getElem?_mapIdx, Option.map_map]
    congr 1
    funext x
    simp only [Function.comp_apply, Close.indexedElement, ite_true,
      TermAdmission.PublicRename.renameExpr_liftLooseBVars]
  · intro n ea la xs ys sent
    have h := mapped sent
    simp only [Close.MapMeaning, show ¬ ((4 : F) = 3 ∨ (4 : F) = 12) by decide, ite_false] at h
    have eq := congrArg (List.map (TermAdmission.PublicRename.renameExpr id (onLevels names))) h
    rw [renamed] at eq
    rw [eq, ← renamed xs]
    simp [Close.mapElement,
      TermAdmission.PublicRename.renameExpr_dropVars]
  · intro n m q ea la xs ys sent
    have h := mapped sent
    simp only [Close.MapMeaning, show ¬ ((5 : F) = 3 ∨ (5 : F) = 12) by decide, ite_false] at h
    have eq := congrArg (List.map (TermAdmission.PublicRename.renameExpr id (onLevels names))) h
    rw [renamed] at eq
    rw [eq, ← renamed xs]
    simp [Close.mapElement,
      TermAdmission.PublicRename.renameExpr_dropVars,
      TermAdmission.PublicRename.renameExpr_liftLooseBVars]
  · intro xs n ys sent
    simp only [readTerms, ArrayOps.takeReads store set.checks.take set.checks.concat sent, List.map_take]
  · intro xs n ys sent
    simp only [readTerms, Tele.npDropL_of_request store checks.dropL set.checks.concat sent, List.map_drop]
  · exact Tele.npStrip_of_request store checks.strip set.checks.concat names
  · exact Tele.npPiAll_of_request store checks.piAll set.checks.concat names
  · exact Tele.npBvarSeq_of_request store checks.bvarSeq names
  · intro x y sent
    have levels := set.checks.levels
    have h := Substitution.npLvlEq_of_request lifted levels.air set.checks.get levels.neq levels.top
      levels.equiv checks.equivList checks.lvlEq
      (Substitution.clSimp_of_request store.batch levels.air levels.comb levels.simp)
      (Leq.readsClLeq store.batch levels.air levels.neq levels.subst1 levels.byCases levels.comb
        levels.simp levels.leq) names.constant id sent
    simp only [Substitution.readTerm, reader] at h
    exact lvlEq_names named.distinct _ _ h

end VLean.K.Nested.Iota
