import Proof.K.Nested.Apart.Inventory
import Proof.K.Nested.Apart.LevelNames
import Proof.K.Nested.Infer
import Proof.K.Nested.Leq
import Proof.K.Nested.Membership
import Proof.K.Nested.Occur.Neq
import Proof.K.Nested.Replace.Const
import Proof.K.Nested.Substitution.ComparisonArrays
import Proof.K.Nested.Apps
import Spec.Rules.Families.NestedPublicSelection

/-! Premises of the apartness interpretations. The helper families whose
providers are already interpreted are used through their checked layouts. The
remaining lookups leave the apartness family, and `Reads` states the meaning
of each of them at the messages which are actually requested. No field of
`Reads` mentions one of the ten apartness buses 324 to 333. -/

set_option autoImplicit false
namespace VLean.K.Nested.Apart
open Swirl Expressions CoreSoundness
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (Active)
open LevelNorm (Member Split on eq need natural)
open Infer (Bundle Unit readE readA)
open Shift (readTerm readTerms)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- The data of the certificate header which the class keys refer to. -/
structure Header where
  shape : ConLeche.BlockShape
  formerTys : List ConLeche.Expr
  pfvs : List ConLeche.Expr
  classes : List ConLeche.TargetMajor

/-- The member abstraction of `KeyApartAt` at the header parameters. -/
def Header.absM (H : Header) : ConLeche.Expr → ConLeche.Expr :=
  ConLeche.targetAbs H.shape.memberNames (H.shape.lps.map .param)
    (ConLeche.targetHoles H.formerTys H.pfvs.length)

/-- The lookups of the apartness rules in other families, for one certificate
key `(block, first)`, its constructor-row bundle `B` and its header `H`. -/
structure Reads (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first : F) (B : Bundle) (H : Header) : Prop where
  /-- Lookups of the inference family at bundle 2. -/
  infer : Infer.Reads events d traces block first 2 B
  /-- `NpHdrA`, bus 223. -/
  header : ∀ {ps holes tHoles phs chs idLv shLv recLv elim names recs apps : F},
    Unit events 223 [block, first, ps, holes, tHoles, phs, chs, idLv, shLv, recLv, elim, names,
      recs, apps] →
    readA B d traces ps = H.pfvs ∧
      readA B d traces tHoles = ConLeche.targetHoles H.formerTys H.pfvs.length ∧
      Replace.readNames B.names (Arrays.withLevels d traces) traces names = H.shape.memberNames ∧
      (Arrays.readLevels traces shLv).map (level B.names) = H.shape.lps.map .param
  /-- The header parameters are openers. Only the exclusion of `bvar 0` is
  used: `NpRepF` treats it as an absent table entry. -/
  openers : .bvar 0 ∉ H.pfvs
  /-- `NpCls`, bus 232. -/
  cls : ∀ {i ind lvls ds nPc nIdx mem nCtors formerTy : F},
    Unit events 232 [block, first, i, ind, lvls, ds, nPc, nIdx, mem, nCtors, formerTy] →
    ∃ M, H.classes[i.val]? = some M ∧ (Arrays.readLevels traces lvls).map (level B.names) = M.lvls ∧
      readA B d traces ds = M.ds ∧ M.pfvs = H.pfvs
  /-- `NpStage` at stage 2 with the family flag, bus 246. -/
  stage : ∀ {slot : F}, Unit events 246 [block, first, 2, slot, 1] →
    ∃ arity template provider, B.stage.1.constType (d.slot slot) arity template provider ∧
      B.stage.2.isInd (d.slot slot) = true
  /-- `NpNonProof` at bundle 2 with result 1, bus 261. -/
  nonProof : ∀ {e : F}, Unit events 261 [block, first, 2, e, 1] →
    nonProofHead B.view (readE B d traces e) = true
  /-- `NpEndsSort` with result 1, bus 262. -/
  endsSort : ∀ {e : F}, Unit events 262 [e, 1] → endsInSort (readE B d traces e) = true
  /-- `NpLS`, bus 266. -/
  levelShape : ∀ {x y : F}, Unit events 266 [x, y] →
    LevelShape (readE B d traces x) (readE B d traces y)
  /-- `NpPairLit`, bus 314. -/
  pairLit : ∀ {a b : F}, Unit events 314 [block, first, a, b] →
    ParamPairLit B.view H.absM H.pfvs (readE B d traces a) (readE B d traces b)

/-- Checked layouts of the helper providers. -/
structure HelperChecks (key : OracleCircuit) : Prop where
  infer : Infer.HelperChecks key
  inferRows : Infer.checkInventory key = true
  spine : Spine.checkInventory key = true
  rep : Apps.checkRep key = true
  repConst : Replace.checkConst key = true
  member : Occur.checkIndMember key = true
  neq : Occur.checkNeq key = true
  levelNeq : Nested.Levels.checkClNeq key = true
  levelArrayNeq : Nested.Levels.checkNpLvNeqA key = true
  combining : Substitution.checkComb key = true
  simplify : Substitution.checkSimp key = true
  leq : Leq.checkClLeq key = true
  leqTop : Substitution.checkLeqTop key = true
  equiv : Substitution.checkEquiv key = true
  equivList : Substitution.checkEquivList key = true
  byCases : Substitution.checkByCases key = true
  substOne : Substitution.checkSubst1 key = true

/-- Slot and literal identification for the disequality provider. Slots are
injective for the decoder which numbers them, and the digest function is that
of the batch's permutation log. -/
structure Identity (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (B : Bundle) (digest : ConLeche.Literal → List F) : Prop where
  slots : Function.Injective d.slot
  literals : Occur.LiteralHashReads events (readE B d traces) digest

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {B : Bundle} {H : Header} {digest : ConLeche.Literal → List F}
  {block first : F} {m : Member} {r : Frame}

local notation "v" => cell r.cur

theorem bundle_constants (B : Bundle) : Function.Injective B.names.constant := by
  intro i j same
  simpa [Bundle.names, indexNames] using same

theorem neq_of_request (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (ident : Identity events d traces B digest) {x y : F}
    (sent : Unit events 193 [x, y]) : (readE B d traces x == readE B d traces y) = false :=
  Occur.npNeq_of_request store checks.neq checks.infer.levels checks.levelNeq checks.infer.levelConcat
    checks.levelArrayNeq (Occur.LevelNeqReads.production d traces events) B.names
    ((bundle_constants B).comp ident.slots) (bundle_levels_injective B) digest ident.literals sent

theorem simpReads (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) : Substitution.ReadsClSimp traces events :=
  Substitution.clSimp_of_request store.batch checks.infer.levels checks.combining checks.simplify

theorem leqReads (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) : Substitution.ReadsClLeq traces events :=
  Leq.readsClLeq store.batch checks.infer.levels checks.levelNeq checks.substOne checks.byCases
    checks.combining checks.simplify checks.leq

/-- ClEq at the names of the bundle. -/
theorem equiv_of_request (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) {l r res : F} (sent : Unit events 214 [l, r, res]) :
    Substitution.levelResultCode (ConLeche.Level.isEquiv (level B.names (Levels.read traces l))
      (level B.names (Levels.read traces r))) = res := by
  rw [← isEquiv_names (bundle_levels_injective B)]
  exact Substitution.clEq_of_request store.batch checks.infer.levels checks.levelNeq checks.leqTop
    checks.equiv (simpReads store checks) (leqReads store checks) sent

/-- ClEqL at the names of the bundle, from index 0. -/
theorem equivList_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) {us vs res : F} (sent : Unit events 215 [us, vs, 0, res]) :
    Substitution.levelResultCode (ConLeche.Level.isEquivList
      ((Arrays.readLevels traces us).map (level B.names))
      ((Arrays.readLevels traces vs).map (level B.names))) = res := by
  rw [← isEquivList_names (bundle_levels_injective B)]
  exact Substitution.clEqL_of_request store.batch checks.infer.levels store.arrays checks.infer.get
    checks.levelNeq checks.leqTop checks.equiv checks.equivList (simpReads store checks)
    (leqReads store checks) sent

theorem code_eq_one {x : Option Bool} (h : Substitution.levelResultCode x = 1) : x = some false := by
  cases x with
  | none => exact absurd h (by decide)
  | some b => cases b with
    | false => rfl
    | true => exact absurd h (by decide)

/-- NpRepF at the header parameters is `targetCanonParams`. -/
theorem canon_of_request (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) {pfvs : List ConLeche.Expr} (openers : .bvar 0 ∉ pfvs) {e ps out : F}
    (table : readA B d traces ps = pfvs) (sent : Unit events 176 [e, ps, out]) :
    readE B d traces out = ConLeche.targetCanonParams pfvs (readE B d traces e) := by
  have read := Apps.npRepF_conLeche_of_request store checks.infer.get checks.rep B.names sent
  refine read.trans ?_
  unfold ConLeche.targetCanonParams
  congr 1
  funext i
  rw [← table]
  simp only [readA, readTerms, List.getElem?_map, Apps.tableLookup]
  cases entry : (Arrays.readArray (Arrays.withLevels d traces) traces ps)[i]? with
  | none => rfl
  | some x =>
    have real : x ≠ .bvar 0 := by
      rintro rfl
      apply openers
      rw [← table]
      exact List.mem_map.mpr ⟨_, List.mem_of_getElem? entry, rfl⟩
    cases x with
    | bvar j => cases j with
      | zero => exact absurd rfl real
      | succ => rfl
    | _ => rfl

/-- NpRepConst at the header arrays is the member abstraction. -/
theorem absM_of_request (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (ident : Identity events d traces B digest) {e names shLv tHoles out : F}
    (member : Replace.readNames B.names (Arrays.withLevels d traces) traces names = H.shape.memberNames)
    (levels : (Arrays.readLevels traces shLv).map (level B.names) = H.shape.lps.map .param)
    (holes : readA B d traces tHoles = ConLeche.targetHoles H.formerTys H.pfvs.length)
    (sent : Unit events 180 [e, names, shLv, tHoles, out]) :
    readE B d traces out = H.absM (readE B d traces e) := by
  have read := Replace.npRepConst_of_request store checks.repConst checks.infer.get checks.infer.take
    checks.infer.concat (Replace.memberReads_of_inventory store checks.member ident.slots)
    checks.infer.levels checks.levelNeq checks.infer.levelConcat checks.levelArrayNeq rfl B.names
    (bundle_constants B) (bundle_levels_injective B) sent
  refine read.trans ?_
  rw [member]
  change ConLeche.targetAbs _ ((Arrays.readLevels traces shLv).map (level B.names))
    (readA B d traces tHoles) _ = _
  rw [levels, holes]
  rfl

theorem spine_of_request (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) {e head args : F} (sent : Unit events 15 [e, head, args]) :
    (readE B d traces e).getAppFn = readE B d traces head ∧
      (readE B d traces e).getAppArgs = readA B d traces args :=
  spineAgreement _ _ _ _ _ (Spine.readsSpine store checks.spine sent)

theorem array_length (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (live : Active params events m r) {start : Nat} (mem : Apps.arrayRecord m.selector start ∈ m.reads) :
    (readA B d traces (v start)).length = (v (start+4)).val ∧ (v (start+4)).val < 2 ^ 28 := by
  have h := Replace.array_length store live mem
  exact ⟨by simpa only [readA, readTerms, List.length_map] using h.1, h.2⟩

private theorem fvarRange_term (names : Names) (e : VLean.Expr) :
    (term names id e).fvarRange = e.fvb := by
  induction e <;> simp_all [term, ConLeche.Expr.fvarRange, VLean.Expr.fvb, Nat.max_assoc]

/-- The stored bounds of an expression record are con-leche's bounds. -/
theorem bounds_at (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (live : Active params events m r) {start : Nat} (mem : Apps.exprRecord m.selector start ∈ m.reads) :
    (readE B d traces (v start)).bvarB = (v (start+5)).val ∧
      (readE B d traces (v start)).fvarB = (v (start+6)).val ∧ (v (start+6)).val < 2 ^ 28 := by
  have request := (live.expr mem).fields
  have attr := store.batch.unit_attributes store.expressions store.agrees request
  obtain ⟨_, _, _, found⟩ := store.batch.lookupExpr request
  have fields := fields_eq found
  simp only [List.cons.injEq, and_true] at fields
  have bound := (store.batch.checkedRow store.expressions found).attributesBound.2.1
  rw [← fields.2.2.2.2.2.1] at bound
  refine ⟨?_, ?_, bound⟩
  · simp only [readE, readTerm, ConLeche.Expr.bvarB_eq, boundedTerm, attr.1]
  · simp only [readE, readTerm, ConLeche.Expr.fvarB_eq, fvarRange_term, attr.2.1]

/-- A strict split `right + 1 ≤ left` between a bounded pair. -/
theorem lt_at (live : Active params events m r) {left right : Swirl.Expr} {lo : Nat}
    (small : (total params r right).val < 2 ^ 28)
    (split : ⟨c m.selector, .add (.add (k (-1)) left) (.mul right (k (-1))), lo, lo + 1⟩ ∈ m.splits) :
    (total params r right).val < (total params r left).val := by
  have bound : (total params r (.add (.add (k (-1)) left) (.mul right (k (-1))))).val < 2 ^ 28 :=
    live.bound split live.live
  have sum : (1 + total params r right) +
      total params r (.add (.add (k (-1)) left) (.mul right (k (-1)))) = total params r left := by
    simp only [total]
    grind
  have val := congrArg Fin.val sum
  rw [Fin.val_add, valAddOne small, Nat.mod_eq_of_lt (by omega)] at val
  omega

end VLean.K.Nested.Apart
