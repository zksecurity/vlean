import Proof.K.Nested.Infer.Rows
import Proof.K.Nested.ArrayOps

set_option autoImplicit false
namespace VLean.K.Nested.Infer
open Swirl Expressions CoreSoundness
open Core.Families.Nested.PublicCheck
open Shift (readTerm readTerms)

structure HelperChecks (key : OracleCircuit) : Prop where
  levels : Levels.checkAir key = true
  get : Arrays.checkGet key = true
  concat : Judgment.Stuck.checkConcat key = true
  one : Shift.checkOne key = true
  list : Shift.checkList key = true
  take : ArrayOps.checkTake key = true
  reverse : ArrayOps.checkReverse key = true
  levelConcat : Nested.Levels.checkLConcat key = true
  levelSubst : Substitution.checkSubst key = true
  levelArray : Substitution.checkSubstArray key = true
  levelExpr : Substitution.checkExpr key = true

noncomputable abbrev readE (B : Bundle) (d : Decoders) (traces : List (Option Trace)) :=
  readTerm B.names (Arrays.withLevels d traces) traces

noncomputable abbrev readA (B : Bundle) (d : Decoders) (traces : List (Option Trace)) :=
  readTerms B.names (Arrays.withLevels d traces) traces

abbrev InferMeaning (B : Bundle) (d : Decoders) (traces : List (Option Trace))
    (depth e ty : F) : Prop :=
  InferAt B.source B.stage B.params B.view depth.val (readE B d traces e) (readE B d traces ty)

abbrev LamsMeaning (B : Bundle) (d : Decoders) (traces : List (Option Trace))
    (depth vs e ds j ty : F) : Prop :=
  InferLams B.source B.stage B.params B.view depth.val (readA B d traces vs) (readE B d traces e)
    ((readA B d traces ds).drop j.val) (readE B d traces ty)

abbrev SpineMeaning (B : Bundle) (d : Decoders) (traces : List (Option Trace))
    (depth ty args j : F) : Prop :=
  SpineAt B.source B.stage B.params B.view depth.val (readE B d traces ty)
    ((readA B d traces args).drop j.val)

def InferBelow (ev : List Event) (B : Bundle) (d : Decoders) (traces : List (Option Trace))
    (block first bundle height : F) : Prop :=
  ∀ {h depth e ty}, h.val < height.val → Unit ev 253 [block, first, bundle, h, depth, e, ty] →
    InferMeaning B d traces depth e ty

def LamsBelow (ev : List Event) (B : Bundle) (d : Decoders) (traces : List (Option Trace))
    (block first bundle height : F) : Prop :=
  ∀ {h depth vs e ds j ty}, h.val < height.val →
    Unit ev 419 [block, first, bundle, h, depth, vs, e, ds, j, ty] →
    LamsMeaning B d traces depth vs e ds j ty

def SpineBelow (ev : List Event) (B : Bundle) (d : Decoders) (traces : List (Option Trace))
    (block first bundle height : F) : Prop :=
  ∀ {h depth ty args j}, h.val < height.val → Unit ev 254 [block, first, bundle, h, depth, ty, args, j] →
    SpineMeaning B d traces depth ty args j

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {B : Bundle}

theorem instOne (store : Judgment.Application.Store key params pvs heights traces events
    (Arrays.withLevels d traces)) (checks : HelperChecks key) {e x out : F}
    (request : Unit events 165 [e, x, 0, out]) :
    readE B d traces out = (readE B d traces e).instantiate1 (readE B d traces x) :=
  Shift.npInst1_of_request store checks.one B.names request

theorem instList (store : Judgment.Application.Store key params pvs heights traces events
    (Arrays.withLevels d traces)) (checks : HelperChecks key) {e xs out : F}
    (request : Unit events 166 [e, xs, 0, out]) :
    readE B d traces out = (readE B d traces e).instantiateList (readA B d traces xs) :=
  ArrayOps.npInstL_of_request store checks.list checks.get checks.take checks.reverse checks.concat
    B.names request

theorem stage_sub (b ps : F) (code : ps = psCode b) :
    b + ps * (-1) = stageCode b := by
  rw [stageCode, ← code]
  grind

/-- A head-normal request made by a checked bundle row. -/
theorem head_at {block first b ps h e nf : F} (reads : Reads events d traces block first b B)
    (code : ps = psCode b)
    (request : Unit events 257 [block, first, b + ps * (-1), ps, h, e, nf]) :
    HeadNormalAt B.stage B.params (readE B d traces e) (readE B d traces nf) := by
  rw [stage_sub b ps code, code] at request
  exact reads.head request

end VLean.K.Nested.Infer
