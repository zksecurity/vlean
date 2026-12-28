import Proof.K.Nested.Compare.Stream
import Proof.K.Expressions.Closure

/-! The comparison buses of the nested public certificate
(`docs/nested-public/contract.md` §1.9), interpreted on the unit requests of a
checked production K batch.

| bus | meaning |
| --- | --- |
| 263 `NpCmp` | `CompareDerivation` |
| 264 `NpTele` | `TelescopeComparison` |
| 265 `NpScalar` | `ScalarCompare` |
| 266 `NpLS` | `LevelShape` |
| 267 `NpCmpAt` | `CompareAt` |
| 268 `NpStream` | `StreamCompareAt` |
| 269 `NpLamTele` | `LambdaTeleAt` |

`Reads` holds what the `view` and `infer` families supply without reading a
comparison. The typing of the innermost bodies of a `λ` telescope is the
premise `InferBelow` at the height of the request. Substitution, arrays and
level comparison come from their own checked providers. -/

set_option autoImplicit false
namespace VLean.K.Nested.Compare
open Swirl Expressions
open Core.Families.Nested.PublicCheck
open Shift (readTerm)

/-- The bundle at the certificate's level representation, for a block with
(`large`) or without a motive parameter. -/
def certificateBundle (source : Core.Environment) (stage : Core.Families.Context)
    (params : List ConLeche.Name) (view : ConLeche.Env) (large : Bool) : Bundle where
  source := source
  stage := stage
  params := params
  view := view
  levelParam i := if large && i == 0 then motiveName else indexNames.levelParam (i - large.toNat)
  distinct := bundleNames_injective large

/-- The inventories of the helper providers, as one test on a key. -/
def checkHelpers (key : OracleCircuit) : Bool :=
  Levels.checkAir key && Nested.Levels.checkClNeq key && Substitution.checkSubst1 key &&
    Substitution.checkByCases key && Substitution.checkComb key && Substitution.checkSimp key &&
    Leq.checkClLeq key && Substitution.checkLeqTop key && Substitution.checkEquiv key &&
    Arrays.checkGet key && Judgment.Stuck.checkConcat key && Shift.checkList key &&
    ArrayOps.checkTake key && ArrayOps.checkReverse key

theorem helperChecks_of_test {key : OracleCircuit} (test : checkHelpers key = true) :
    HelperChecks key := by
  simp only [checkHelpers, Bool.and_eq_true, and_assoc] at test
  obtain ⟨air, neq, subst1, byCases, comb, simp, leq, top, equiv, get, concat, list, take, reverse⟩ := test
  exact ⟨⟨air, neq, subst1, byCases, comb, simp, leq, top, equiv⟩, get, concat, list, take, reverse⟩

/-- The unit lookups of the seven buses at one key and bundle. The last two
relations need the typing of requests at smaller heights. -/
structure Comparisons (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first b : F) (B : Bundle) : Prop where
  shape : ∀ {x y}, UnitRequest events 266 [x, y] →
    LevelShape (readTerm B.names d traces x) (readTerm B.names d traces y)
  scalar : ∀ {h x y}, UnitRequest events 265 [block, first, b, h, x, y] → ScalarMeaning B d traces x y
  cmp : ∀ {h fuel depth x y}, UnitRequest events 263 [block, first, b, h, fuel, depth, x, y] →
    CmpMeaning B d traces fuel depth x y
  tele : ∀ {h fuel depth fvs a x a' y},
    UnitRequest events 264 [block, first, b, h, fuel, depth, fvs, a, x, a', y] →
    TeleMeaning B d traces fuel depth fvs a x a' y
  compareAt : ∀ {depth x y}, UnitRequest events 267 [block, first, b, depth, x, y] →
    AtMeaning B d traces depth x y
  lam : ∀ {h n depth fvs t₁ x t₂ y}, InferBelow events B d traces block first b h.val →
    UnitRequest events 269 [block, first, b, h, n, depth, fvs, t₁, x, t₂, y] →
    LamMeaning B d traces n depth fvs t₁ x t₂ y
  stream : ∀ {h depth x y}, InferBelow events B d traces block first b h.val →
    UnitRequest events 268 [block, first, b, h, depth, x, y] → StreamMeaning B d traces depth x y

theorem comparisons_of_setting {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {d : Decoders} {B : Bundle} (set : Setting key params pvs heights traces events d)
    (checked : checkInventory key = true) {block first b : F}
    (reads : Reads events d traces block first b B) :
    Comparisons events d traces block first b B where
  shape := npLS_of_request set (by
    simp only [checkInventory, buses, List.all_cons, List.all_nil, Bool.and_eq_true] at checked
    exact checked.2.2.2.1) B.distinct
  scalar := npScalar_of_request set checked reads
  cmp := npCmp_of_request set checked reads
  tele := npTele_of_request set checked reads
  compareAt := npCmpAt_of_request set checked reads
  lam := npLamTele_of_request set checked reads
  stream := npStream_of_request set checked reads

/-- The comparison lookups of a checked production batch. The level and
level-array readers are those of the checked stores; slots and literal
payloads are read by any decoder. -/
theorem comparisons_of_checked_batch {key : OracleCircuit} {params : Array F}
    {p : Equiv.Perm EndToEnd.Block} {seen : Finset EndToEnd.Block}
    {witness : EndToEnd.Witness} {imports exports : EndToEnd.Digest}
    {events : List Event} {trace : Trace}
    (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true)
    (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (helpers : checkHelpers key = true)
    (checked : checkInventory key = true) (decoder : Decoders) {B : Bundle} {block first b : F}
    (reads : Reads events (Arrays.withLevels decoder witness.traces) witness.traces block first b B) :
    Comparisons events (Arrays.withLevels decoder witness.traces) witness.traces block first b B :=
  have checks := helperChecks_of_test helpers
  have records := batch.expressionBatch keyChecks stores
  comparisons_of_setting ⟨⟨records, expressions, arrays,
    Arrays.agrees records checks.levels.air arrays decoder⟩, checks, rfl, rfl⟩ checked reads

end VLean.K.Nested.Compare
