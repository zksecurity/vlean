import Proof.K.Nested.Typing.Leaves
import Proof.K.Nested.Infer
import Proof.K.Nested.Close

/-! The inference and comparison judgments of one stage bundle.

`NpInfer` reads `NpCmpAt`, and the lambda telescopes of `NpStream` read
`NpInfer`. The dependency is not circular. `NpCmpAt` and the five relations
below it never read a typing request, so they are interpreted first. The
inference induction then uses that meaning, and the two stream relations use
the finished inference at every height. -/

set_option autoImplicit false
namespace VLean.K.Nested.Typing
open Swirl Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Shift (readTerm readTerms)

/-- A unit lookup. -/
abbrev Request (events : List Event) (bus : Nat) (args : List F) : Prop := ((bus, args), (1 : F)) ∈ events

/-- The four normalization relations read by typing and comparison at bundle
`b`, each at the codes with which these rules request it. The weak head
reduction `NpHR` has no key, and `NpNonProof` is read at result 1 only. -/
structure Normalization (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first b : F) (large : Bool) (S : StageBundle) : Prop where
  headNormal : ∀ {h e nf},
    Request events 257 [block, first, Compare.stageCode b, Compare.psCode b, h, e, nf] →
    HeadNormalAt S.stage S.formals (readTerm (levelNames large) d traces e)
      (readTerm (levelNames large) d traces nf)
  headReduction : ∀ {h e e'}, Request events 255 [h, e, e'] →
    HeadReduction (readTerm (levelNames large) d traces e) (readTerm (levelNames large) d traces e')
  rigid : ∀ {e}, Request events 258 [block, first, Compare.stageCode b, Compare.psCode b, e] →
    EncodedRigid S.stage S.formals (readTerm (levelNames large) d traces e)
  nonProof : ∀ {e}, Request events 261 [block, first, b, e, 1] →
    nonProofHead S.view (readTerm (levelNames large) d traces e) = true

/-- The two directions of comparison and the typing judgments of one bundle,
at every unit lookup. No height bound or typing premise remains. -/
structure Typed (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first b : F) (source : Environment) (large : Bool) (S : StageBundle) : Prop where
  infer : ∀ {h depth e ty}, Request events 253 [block, first, b, h, depth, e, ty] →
    S.infer source depth.val (readTerm (levelNames large) d traces e)
      (readTerm (levelNames large) d traces ty)
  spine : ∀ {h depth ty args j}, Request events 254 [block, first, b, h, depth, ty, args, j] →
    SpineAt source S.stage S.formals S.view depth.val (readTerm (levelNames large) d traces ty)
      ((readTerms (levelNames large) d traces args).drop j.val)
  lams : ∀ {h depth vs e ds j ty}, Request events 419 [block, first, b, h, depth, vs, e, ds, j, ty] →
    InferLams source S.stage S.formals S.view depth.val (readTerms (levelNames large) d traces vs)
      (readTerm (levelNames large) d traces e) ((readTerms (levelNames large) d traces ds).drop j.val)
      (readTerm (levelNames large) d traces ty)
  compare : ∀ {depth x y}, Request events 267 [block, first, b, depth, x, y] →
    S.compare depth.val (readTerm (levelNames large) d traces x) (readTerm (levelNames large) d traces y)
  derivation : ∀ {h fuel depth x y}, Request events 263 [block, first, b, h, fuel, depth, x, y] →
    CompareDerivation S.stage S.formals S.view fuel.val depth.val
      (readTerm (levelNames large) d traces x) (readTerm (levelNames large) d traces y)
  telescope : ∀ {h fuel depth fvs a x a' y},
    Request events 264 [block, first, b, h, fuel, depth, fvs, a, x, a', y] →
    TelescopeComparison S.stage S.formals S.view fuel.val depth.val
      (readTerms (levelNames large) d traces fvs) (readTerm (levelNames large) d traces a)
      (readTerm (levelNames large) d traces x) (readTerm (levelNames large) d traces a')
      (readTerm (levelNames large) d traces y)
  scalar : ∀ {h x y}, Request events 265 [block, first, b, h, x, y] →
    ScalarCompare S.stage S.formals S.view (readTerm (levelNames large) d traces x)
      (readTerm (levelNames large) d traces y)
  shape : ∀ {x y}, Request events 266 [x, y] →
    LevelShape (readTerm (levelNames large) d traces x) (readTerm (levelNames large) d traces y)
  stream : ∀ {h depth x y}, Request events 268 [block, first, b, h, depth, x, y] →
    S.streamCompare source depth.val (readTerm (levelNames large) d traces x)
      (readTerm (levelNames large) d traces y)
  lambdas : ∀ {h n depth fvs t₁ x t₂ y},
    Request events 269 [block, first, b, h, n, depth, fvs, t₁, x, t₂, y] →
    LambdaTeleAt source S.stage S.formals S.view n.val depth.val (readTerms (levelNames large) d traces fvs)
      (readTerm (levelNames large) d traces t₁) (readTerm (levelNames large) d traces x)
      (readTerm (levelNames large) d traces t₂) (readTerm (levelNames large) d traces y)

/-! ### The layout tests -/

/-- The layouts of every provider that these judgments use, as one test on a
key. The stores are tested separately. -/
def checkInventory (key : OracleCircuit) : Bool :=
  Infer.checkInventory key && Compare.checkInventory key && View.checkInventory key &&
    Compare.checkHelpers key && Shift.checkOne key && Nested.Levels.checkLConcat key &&
    Substitution.checkSubst key && Substitution.checkSubstArray key && Substitution.checkExpr key &&
    Close.checkAbs key && Close.checkClose key false && Lift.checkRange key &&
    Judgment.Delta.checkValueProviders key

structure Checks (key : OracleCircuit) : Prop where
  infer : Infer.checkInventory key = true
  compare : Compare.checkInventory key = true
  view : View.checkInventory key = true
  comparison : Compare.HelperChecks key
  inference : Infer.HelperChecks key
  abs : Close.checkAbs key = true
  close : Close.checkClose key false = true
  range : Lift.checkRange key = true
  values : Judgment.Delta.checkValueProviders key = true

theorem checks_of_test {key : OracleCircuit} (test : checkInventory key = true) : Checks key := by
  simp only [checkInventory, Bool.and_eq_true, and_assoc] at test
  obtain ⟨infer, compare, view, helpers, one, concat, subst, array, expr, abs, close, range, values⟩ := test
  have shared := Compare.helperChecks_of_test helpers
  exact ⟨infer, compare, view, shared, ⟨shared.levels.air, shared.get, shared.concat, one, shared.list,
    shared.take, shared.reverse, concat, subst, array, expr⟩, abs, close, range, values⟩

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {block first b : F}

theorem withLevels_eq (level : d.readLevel = Levels.read traces)
    (levels : d.readLevels = Arrays.readLevels traces) : Arrays.withLevels d traces = d := by
  rw [Arrays.withLevels, ← level, ← levels]

/-! ### Any stage bundle -/

/-- The declaration and literal leaves of a bundle, in the form shared by the
two families. -/
structure LeafReads (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first b : F) (source : Environment) (view : ConLeche.Env) : Prop where
  viewAny : ∀ {lvl slot arity ty}, Request events 240 [block, first, lvl, slot, arity, ty] →
    lvl.val ≤ (Compare.stageCode b).val →
    ∃ ci, view.find? (indexNames.constant (d.slot slot)) = some ci ∧
      ci.toConstantVal.levelParams.length = arity.val ∧ ci.toConstantVal.levelParams.Nodup ∧
      ci.toConstantVal.type = encode ci.toConstantVal.levelParams (readExpr d traces ty) ∧
      Core.exprLpb (readExpr d traces ty) ≤ arity.val
  viewDefn : ∀ {lvl slot arity ty value}, Request events 243 [block, first, lvl, slot, arity, ty, value] →
    ∃ (cv : ConLeche.ConstantVal) (hint : ConLeche.ReducibilityHint),
      view.find? (indexNames.constant (d.slot slot)) =
        some (.defnInfo cv (encode cv.levelParams (readExpr d traces value)) hint) ∧
      cv.levelParams.length = arity.val ∧ cv.type = encode cv.levelParams (readExpr d traces ty) ∧
      Core.exprLpb (readExpr d traces value) ≤ arity.val
  natSlot : ∀ {slot}, Request events 248 [block, first, 0, slot] →
    ∃ ty rank, source.natAddress (d.slot slot) = true ∧ source.constType (d.slot slot) 0 ty rank ∧
      NatSlots source
  stringSlot : ∀ {slot}, Request events 248 [block, first, 1, slot] →
    ∃ ty rank, source.stringAddress (d.slot slot) = some .stringType ∧
      source.constType (d.slot slot) 0 ty rank ∧ StringSlots source
  bounded : Judgment.LiteralTyping.ReadsNatBounded d traces events

section Bundle

variable {source : Environment} {large : Bool} {S : StageBundle}

theorem comparison_reads (leaves : LeafReads events d traces block first b source S.view)
    (normal : Normalization events d traces block first b large S) :
    Compare.Reads events d traces block first b (comparisonBundle source large S) where
  viewDefn sent _ := leaves.viewDefn sent
  rigid sent := normal.rigid sent
  headReduction sent := normal.headReduction sent
  nonProof sent := normal.nonProof sent

/-- The premises of the inference family. Its `NpCmpAt` premise is the meaning
derived from the comparison providers. -/
theorem inference_reads (set : Compare.Setting key params pvs heights traces events d) (checks : Checks key)
    (leaves : LeafReads events d traces block first b source S.view)
    (normal : Normalization events d traces block first b large S) :
    Infer.Reads events d traces block first b (inferenceBundle source large S) := by
  have same := withLevels_eq set.readLevel set.readLevels
  have compared := Compare.comparisons_of_setting set checks.compare (comparison_reads leaves normal)
  constructor
  all_goals simp only [Substitution.readTerm, same]
  · exact fun sent => normal.headNormal sent
  · exact fun sent => compared.compareAt sent
  · exact fun sent le => leaves.viewAny sent le
  · exact fun sent => leaves.natSlot sent
  · exact fun sent => leaves.stringSlot sent
  · exact leaves.bounded
  · exact fun sent => Close.npAbs1_of_request set.store checks.abs _ sent
  · exact fun sent => Close.npClose_of_request set.store false checks.close checks.inference.get
      checks.range _ sent

/-- The inference judgments at every height. -/
theorem inference_at (set : Compare.Setting key params pvs heights traces events d) (checks : Checks key)
    (leaves : LeafReads events d traces block first b source S.view)
    (normal : Normalization events d traces block first b large S) (h : F) :
    Infer.AtHeight events (inferenceBundle source large S) d traces block first b h :=
  Infer.readsAtHeight ((withLevels_eq set.readLevel set.readLevels).symm ▸ set.store) checks.inference
    checks.infer (inference_reads set checks leaves normal)

/-- The typing premise of the stream comparison, derived at every bound. -/
theorem inferBelow (set : Compare.Setting key params pvs heights traces events d) (checks : Checks key)
    (leaves : LeafReads events d traces block first b source S.view)
    (normal : Normalization events d traces block first b large S) (height : Nat) :
    Compare.InferBelow events (comparisonBundle source large S) d traces block first b height := by
  intro h depth e ty _ sent
  have typed := (inference_at set checks leaves normal h).infer sent
  simp only [Infer.InferMeaning, Infer.readE, withLevels_eq set.readLevel set.readLevels] at typed
  exact typed

/-- All judgments of one stage bundle, from the leaves of its view and the four
normalization relations. -/
theorem typed_of_reads (set : Compare.Setting key params pvs heights traces events d) (checks : Checks key)
    (leaves : LeafReads events d traces block first b source S.view)
    (normal : Normalization events d traces block first b large S) :
    Typed events d traces block first b source large S := by
  have same := withLevels_eq set.readLevel set.readLevels
  have compared := Compare.comparisons_of_setting set checks.compare (comparison_reads leaves normal)
  have typed := inference_at set checks leaves normal
  have below := inferBelow set checks leaves normal
  exact {
    infer := fun {h _ _ _} sent => by
      have here := (typed h).infer sent
      simp only [Infer.InferMeaning, Infer.readE, same] at here
      exact here
    spine := fun {h _ _ _ _} sent => by
      have here := (typed h).spine sent
      simp only [Infer.SpineMeaning, Infer.readE, Infer.readA, same] at here
      exact here
    lams := fun {h _ _ _ _ _ _} sent => by
      have here := (typed h).lams sent
      simp only [Infer.LamsMeaning, Infer.readE, Infer.readA, same] at here
      exact here
    compare := fun sent => compared.compareAt sent
    derivation := fun sent => compared.cmp sent
    telescope := fun sent => compared.tele sent
    scalar := fun sent => compared.scalar sent
    shape := fun sent => compared.shape sent
    stream := fun sent => compared.stream (below _) sent
    lambdas := fun sent => compared.lam (below _) sent }

end Bundle

/-! ### The bundles of a certificate -/

variable {before : Context} {groups : List SourceGroup} {src : Sources before groups}
  {p : PublicBlock} {w : RelaxedWitness} {roles : Roles}

/-- The View providers supply the leaves of the bundle at every index. Only the
last view reads the scope of the generated types. -/
theorem leafReads_of_view (set : Compare.Setting key params pvs heights traces events d)
    (checks : Checks key) (facts : ViewFacts key params pvs traces events d block first src p w)
    (scope : BlockScope before p) (generated : 3 ≤ (Compare.stageCode b).val → GeneratedScope p w) :
    LeafReads events d traces block first b before.1 (bundleAt roles src p w b.val).view := by
  rw [bundleAt_view]
  exact {
    viewAny := fun sent le => viewAny_at set.store checks.view facts scope generated sent le
    viewDefn := fun sent => viewDefn_at set.store checks.view checks.values set.readLevels facts _ sent
    natSlot := fun sent => natSlot_at set.store checks.view facts sent
    stringSlot := fun sent => stringSlot_at set.store checks.view facts sent
    bounded := facts.literals.bounded }

/-- All judgments of the bundle at index `b` of a certificate. -/
theorem typed_of_view (set : Compare.Setting key params pvs heights traces events d) (checks : Checks key)
    (facts : ViewFacts key params pvs traces events d block first src p w) (scope : BlockScope before p)
    (generated : 3 ≤ (Compare.stageCode b).val → GeneratedScope p w)
    (normal : Normalization events d traces block first b p.original.large (bundleAt roles src p w b.val)) :
    Typed events d traces block first b before.1 p.original.large (bundleAt roles src p w b.val) :=
  typed_of_reads set checks (leafReads_of_view set checks facts scope generated) normal

end VLean.K.Nested.Typing
