import Proof.K.Nested.Tele.Drop
import Proof.K.Nested.Tele.Strip
import Proof.K.Nested.Tele.Instantiate
import Proof.K.Nested.Tele.Sequences
import Proof.K.Nested.ArrayOps

/-! The telescope buses of the nested public certificate, interpreted on
unit requests of a checked production K batch. The telescope functions
use the translated expression-store and array-store readings of NpInst1. -/

set_option autoImplicit false
namespace VLean.K.Nested.Tele
open Swirl Expressions
open CoreSoundness (Names)
open Shift (readTerm readTerms)

structure Reads (names : Names) (d : Decoders) (traces : List (Option Trace))
    (events : List Event) : Prop where
  take : Shift.TakeReads events (Arrays.readArray d traces)
  dropL : ∀ {xs n ys : F}, ((198, [xs, n, ys]), (1 : F)) ∈ events →
    Arrays.readArray d traces ys = (Arrays.readArray d traces xs).drop n.val
  strip : ∀ {e n ds body : F}, ((199, [e, n, ds, body]), (1 : F)) ∈ events →
    ConLeche.Expr.stripPis n.val (readTerm names d traces e) =
      some (readTerms names d traces ds, readTerm names d traces body)
  stripL : ∀ {e n ds body : F}, ((200, [e, n, ds, body]), (1 : F)) ∈ events →
    ConLeche.Expr.stripLams n.val (readTerm names d traces e) =
      some (readTerms names d traces ds, readTerm names d traces body)
  piAll : ∀ {e n ds res : F}, ((201, [e, n, ds, res]), (1 : F)) ∈ events →
    (readTerm names d traces e).piBinders =
      (readTerms names d traces ds, readTerm names d traces res) ∧
    n.val = (readTerms names d traces ds).length
  openPis : ∀ {e n i fvs body : F}, ((202, [e, n, i, fvs, body]), (1 : F)) ∈ events →
    ConLeche.openPisAtFvars n.val (readTerm names d traces e) i.val =
      some (readTerms names d traces fvs, readTerm names d traces body)
  instPis : ∀ {xs e out : F}, ((203, [xs, e, out]), (1 : F)) ∈ events →
    ConLeche.instPisWith (readTerms names d traces xs) (readTerm names d traces e) =
      some (readTerm names d traces out)
  piDomsWith : ∀ {xs e ds rest : F}, ((204, [xs, e, ds, rest]), (1 : F)) ∈ events →
    ConLeche.targetPiDomsWith (readTerms names d traces xs) (readTerm names d traces e) =
      some (readTerms names d traces ds) ∧
    ConLeche.instPisWith (readTerms names d traces xs) (readTerm names d traces e) =
      some (readTerm names d traces rest)
  bvarSeq : ∀ {xs top : F}, ((205, [xs, top]), (1 : F)) ∈ events →
    (readTerms names d traces xs).length ≤ top.val ∧
    readTerms names d traces xs = ((List.range (readTerms names d traces xs).length).map
      fun i => ConLeche.Expr.bvar (top.val - 1 - i))
  fvarSeq : ∀ {xs base : F}, ((206, [xs, base]), (1 : F)) ∈ events →
    readTerms names d traces xs = ((List.range (readTerms names d traces xs).length).map
      fun i => ConLeche.Expr.fvar (base.val + i) (.sort .zero))

theorem reads_of_checked_batch {key : OracleCircuit} {params : Array F}
    {p : Equiv.Perm EndToEnd.Block} {seen : Finset EndToEnd.Block}
    {witness : EndToEnd.Witness} {imports exports : EndToEnd.Digest}
    {events : List Event} {trace : Trace} {d : Decoders}
    (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true)
    (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true)
    (inventory : checkInventory key = true)
    (concat : Judgment.Stuck.checkConcat key = true) (inst : Shift.checkOne key = true)
    (levels : Levels.checkAir key = true) (readLevel : d.readLevel = Levels.read witness.traces)
    (agrees : d.Agrees witness.traces events) (names : Names) :
    Reads names d witness.traces events := by
  let store : Judgment.Application.Store key params witness.publicValues witness.heights
      witness.traces events d := ⟨batch.expressionBatch keyChecks stores, expressions, arrays, agrees⟩
  simp only [checkInventory, Bool.and_eq_true, and_assoc] at inventory
  obtain ⟨take, drop, strip, stripL, piAll, openPis, instPis, piDoms, bvarSeq, fvarSeq⟩ := inventory
  exact {
    take := ArrayOps.takeReads store take concat
    dropL := npDropL_of_request store drop concat
    strip := npStrip_of_request store strip concat names
    stripL := npStripL_of_request store stripL concat names
    piAll := npPiAll_of_request store piAll concat names
    openPis := npOpen_of_request store openPis concat inst names
    instPis := npInstPis_of_request store instPis concat inst names
    piDomsWith := npPiDomsWith_of_request store piDoms concat inst names
    bvarSeq := npBvarSeq_of_request store bvarSeq names
    fvarSeq := npFvarSeq_of_request store fvarSeq levels readLevel names
  }

end VLean.K.Nested.Tele
