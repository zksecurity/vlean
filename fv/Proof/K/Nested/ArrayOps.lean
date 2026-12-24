import Proof.K.Nested.ArrayOps.Take
import Proof.K.Nested.ArrayOps.Reverse
import Proof.K.Nested.Shift

/-! List instantiation with its auxiliary array reads derived from the checked batch. -/

set_option autoImplicit false
namespace VLean.K.Nested.ArrayOps
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Stuck (checkConcat)
open CoreSoundness (Names)
open Shift (readTerm readTerms)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

theorem npInstL_of_request (store : Store key params pvs heights traces events d)
    (checked : Shift.checkList key = true) (get : Arrays.checkGet key = true)
    (take : checkTake key = true) (reverse : checkReverse key = true)
    (concat : checkConcat key = true) (names : Names) {e vs depth out : F}
    (sent : ((166, [e, vs, depth, out]), (1 : F)) ∈ events) :
    readTerm names d traces out =
      (readTerm names d traces e).instantiateList (readTerms names d traces vs) depth.val :=
  Shift.npInstL_of_request store checked get (takeReads store take concat)
    (reverseReads store reverse concat) names sent

end VLean.K.Nested.ArrayOps
