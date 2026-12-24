import Proof.K.Nested.LiteralHash.Canonical
import Proof.K.Nested.Occur.NeqRows
import Proof.K.Judgment.Batch
import Proof.K.Expressions.Closure

/-! Literal ExprHash requests in the checked production decoder factor
through the decoded literal and the shared compression log. -/

set_option autoImplicit false
namespace VLean.K.Nested.LiteralHash
open Swirl J0 Expressions
open CoreSoundness (Names term)
open Shift (readTerm)
open ExportCore (rowDigest)
open J0.Encoding (logOf)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}

theorem opens_of_request (batch : Expressions.Batch key params pvs heights traces events)
    (expressions : Expressions.checkInventory key = true)
    (hashRows : ClosedExpr.checkInventory key = true)
    (commits : ClosedExpr.checkCommitInventory key = true)
    (literals : Literals.checkInventory key = true)
    (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (slot : Digest → Nat) (names : Names)
    {e : F} {words : Digest} {l : ConLeche.Literal}
    (sent : ClosedExpr.UnitRequest events e words)
    (value : readTerm names (Judgment.decoder key params events slot traces) traces e = .lit l) :
    Opens log l words := by
  let d := Judgment.decoder key params events slot traces
  obtain ⟨kind, a, trace, pv, j, out, provider⟩ :=
    ClosedExpr.provider_of_request batch hashRows sent
  by_cases literal : kind = .literal
  · subst kind
    obtain ⟨st, pos, found, commit, tag⟩ :=
      provider.literal_store batch hashRows commits expressions
    let r := frameAt trace pv j
    let sr := frameAt st #[] pos
    have active : Literals.Active key params events .header a r out :=
      ⟨provider.airAt, provider.accepted, provider.included, provider.live⟩
    have ⟨kindEq, countEq⟩ := Literals.store_kind_count found
    have digestEq : rowDigest r 217 = words := by
      rw [Literals.rowDigest_cols]
      exact provider.digestEq.symm
    obtain ⟨xs, terminal, packed⟩ := packed_terminal active batch literals expressions compress
    change Literals.Terminal log (cell r.cur 2).val (cell r.cur 3) (rowDigest r 217) xs at terminal
    change PackedOpening log (if (cell r.cur 2).val = 9 then 24 else 25) (cell r.cur 3)
      (rowDigest r 217) xs at packed
    change cell r.cur 2 = cell sr.cur 9 at kindEq
    change cell r.cur 3 = cell sr.cur 10 at countEq
    rw [kindEq, countEq, digestEq] at terminal packed
    have auth := Literals.literalAuthentication batch literals expressions commits
      compress good d (Judgment.references log slot) provider found commit
    change term names id (readExpr d traces e) = .lit l at value
    rw [batch.read_at d found] at value
    let commitment : EndToEnd.Digest := Vector.ofFn fun i => cell sr.cur (102 + i.val)
    rcases tag with nat | str
    · have code : (cell sr.cur 9).val = 9 := congrArg Fin.val nat
      rw [code] at terminal packed
      have opened : Literals.Opening log 24 (cell sr.cur 10) words xs := terminal.opening
      have meaning := (auth.1 nat).2
      change Literals.natReference log words =
        Core.Arithmetic.decode (d.readNat e (cell sr.cur 10) commitment).val.digits at meaning
      rw [opened.natReference_eq good] at meaning
      simp only [construct, nat, show (9 : F).val = 9 from rfl, Core.Primitive.Literal.expr,
        term] at value
      change ConLeche.Expr.lit (.natVal
        (Core.Arithmetic.decode (d.readNat e (cell sr.cur 10) commitment).val.digits)) = .lit l at value
      rw [← meaning] at value
      have eq := ConLeche.Expr.lit.inj value
      rw [← eq]
      exact .nat terminal (by simpa only [ite_true] using packed)
    · have code : (cell sr.cur 9).val = 10 := congrArg Fin.val str
      rw [code] at terminal packed
      have opened : Literals.Opening log 25 (cell sr.cur 10) words xs := terminal.opening
      have meaning := (auth.2 str).2
      change Literals.stringReference log words = (d.readString e (cell sr.cur 10) commitment).val at meaning
      rw [opened.stringReference_eq good] at meaning
      simp only [construct, str, show (10 : F).val = 10 from rfl, term] at value
      change ConLeche.Expr.lit (.strVal (d.readString e (cell sr.cur 10) commitment).val) = .lit l at value
      rw [← meaning] at value
      have eq := ConLeche.Expr.lit.inj value
      rw [← eq]
      exact .string terminal (by simpa only [ite_eq_right (by decide : (10 : Nat) ≠ 9)] using packed)
  · obtain ⟨arity, st, pos, found⟩ := batch.lookupExpr (provider.expr hashRows)
    have tag := congrArg List.head? (fields_eq found)
    change some (cell (frameAt trace pv j).cur 2) = some (cell (frameAt st #[] pos).cur 9) at tag
    have code := (Option.some.inj tag).symm.trans (provider.code hashRows literal)
    change term names id (readExpr d traces e) = .lit l at value
    rw [batch.read_at d found] at value
    cases kind <;> simp [ClosedExpr.Kind.code, construct, code, term] at value literal

/-- All unit requests for one decoded literal return the same digest, even
when their local expression indices differ. Batches that share the log
also share this digest function. -/
theorem reads_of_batch (batch : Expressions.Batch key params pvs heights traces events)
    (expressions : Expressions.checkInventory key = true)
    (hashRows : ClosedExpr.checkInventory key = true)
    (commits : ClosedExpr.checkCommitInventory key = true)
    (literals : Literals.checkInventory key = true)
    (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (functional : Functional log) (slot : Digest → Nat) (names : Names) :
    Occur.LiteralHashReads events (readTerm names (Judgment.decoder key params events slot traces) traces)
      (digest log) :=
  fun sent value => Opens.digest_eq functional
    (opens_of_request batch expressions hashRows commits literals compress good slot names sent value)

/-- The production witness uses the same permutation log for request
authentication and digest agreement. -/
theorem reads_of_checked_batch {p : Equiv.Perm EndToEnd.Block} {seen : Finset EndToEnd.Block}
    {w : EndToEnd.Witness} {imports exports : EndToEnd.Digest} {trace : Trace}
    (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen w imports exports events trace)
    (stores : Stores.checkInventory key = true) (expressions : Expressions.checkInventory key = true)
    (hashRows : ClosedExpr.checkInventory key = true)
    (commits : ClosedExpr.checkCommitInventory key = true) (literals : Literals.checkInventory key = true)
    (good : ¬Bad (logOf p seen)) (slot : Digest → Nat) (names : Names) :
    Occur.LiteralHashReads events (readTerm names (Judgment.decoder key params events slot w.traces) w.traces)
      (digest (logOf p seen)) :=
  reads_of_batch (batch.expressionBatch keyChecks stores) expressions hashRows commits literals
    batch.logged good (functional_logOf p seen) slot names

end VLean.K.Nested.LiteralHash
