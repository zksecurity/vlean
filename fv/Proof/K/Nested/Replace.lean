import Proof.K.Nested.Replace.Applications
import Proof.K.Nested.Replace.Const

/-! Checked-batch entry points for the remaining `docs/nested-public/apps.md`
families. The replacement proofs consume the structural meaning of zero
IndMember reads on bus 46. The prefix, expression and universe-array
lookups are interpreted by their checked providers. -/

set_option autoImplicit false
namespace VLean.K.Nested.Replace
open Swirl Expressions CoreSoundness
open Shift (readTerm readTerms)

def checkInventory (key : OracleCircuit) : Bool :=
  checkPh key && checkApps key && checkConst key

variable {key : OracleCircuit} {params : Array F} {events : List Event} {d : Decoders}
  {p : Equiv.Perm EndToEnd.Block} {seen : Finset EndToEnd.Block}
  {witness : EndToEnd.Witness} {imports exports : EndToEnd.Digest} {trace : Trace}

/-- Decode the exact successful or all-zero failed K48 payload. -/
theorem npPhApp_of_checked_batch (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true)
    (expressions : Expressions.checkInventory key = true) (arrays : Arrays.checkInventory key = true)
    (checked : checkPh key = true) (agrees : d.Agrees witness.traces events)
    (names : Names) {e b n ok slot us : F} (sent : ((178, [e, b, n, ok, slot, us]), (1 : F)) ∈ events) :
    PhResult names d ok slot us ((readTerm names d witness.traces e).phApp? b.val n.val) :=
  npPhApp_of_request ⟨batch.expressionBatch keyChecks stores, expressions, arrays, agrees⟩ checked names sent

/-- Interpret the K67 replacement on the checked batch's decoded term,
constants, universe array and holes. -/
theorem npRepConst_of_checked_batch (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true)
    (expressions : Expressions.checkInventory key = true) (arrays : Arrays.checkInventory key = true)
    (agrees : d.Agrees witness.traces events)
    (checked : checkConst key = true) (get : Arrays.checkGet key = true)
    (take : ArrayOps.checkTake key = true) (concat : Judgment.Stuck.checkConcat key = true)
    (members : MemberReads events d witness.traces)
    (levelStore : K.Levels.checkAir key = true)
    (clNeq : Levels.checkClNeq key = true) (lConcat : Levels.checkLConcat key = true)
    (neq : Levels.checkNpLvNeqA key = true) (decoder : d.readLevels = Arrays.readLevels witness.traces)
    (names : Names) (constantNames : Function.Injective names.constant)
    (levelNames : Function.Injective names.levelParam)
    {e xs us holes out : F} (sent : ((180, [e, xs, us, holes, out]), (1 : F)) ∈ events) :
    readTerm names d witness.traces out = ConLeche.targetAbs (readNames names d witness.traces xs)
      (readLevels names d us) (readTerms names d witness.traces holes) (readTerm names d witness.traces e) :=
  npRepConst_of_request ⟨batch.expressionBatch keyChecks stores, expressions, arrays, agrees⟩
    checked get take concat members levelStore clNeq lConcat neq decoder names constantNames levelNames sent

/-- Interpret the canonical K49/K50 replacement on the checked batch's
decoded term and substitution data. -/
theorem npRepApps_of_checked_batch (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true)
    (expressions : Expressions.checkInventory key = true) (arrays : Arrays.checkInventory key = true)
    (agrees : d.Agrees witness.traces events)
    (checked : checkApps key = true) (ph : checkPh key = true)
    (get : Arrays.checkGet key = true) (take : ArrayOps.checkTake key = true)
    (concat : Judgment.Stuck.checkConcat key = true) (members : MemberReads events d witness.traces)
    (levelStore : K.Levels.checkAir key = true)
    (clNeq : Levels.checkClNeq key = true) (lConcat : Levels.checkLConcat key = true)
    (neq : Levels.checkNpLvNeqA key = true)
    (readLevel : d.readLevel = K.Levels.read witness.traces)
    (decoder : d.readLevels = Arrays.readLevels witness.traces)
    (names : Names) (constantNames : Function.Injective names.constant)
    (levelNames : Function.Injective names.levelParam)
    {e xs us b n out : F} (sent : ((179, [e, xs, us, b, n, out]), (1 : F)) ∈ events) :
    readTerm names d witness.traces out = (readTerm names d witness.traces e).replaceApps
      (ConLeche.nestCanonSub (readNames names d witness.traces xs) (readLevels names d us) n.val)
      b.val n.val :=
  npRepApps_of_request ⟨batch.expressionBatch keyChecks stores, expressions, arrays, agrees⟩
    checked ph get take concat members levelStore clNeq lConcat neq readLevel decoder
    names constantNames levelNames sent

end VLean.K.Nested.Replace
