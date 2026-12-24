import Proof.K.Literals.Chain

/-! Batch-local literal constructors and their agreement with log-only reads. -/

set_option autoImplicit false
namespace VLean.K.Literals
open Swirl J0 Expressions
open ExportCore (rowDigest)

def source (key : OracleCircuit) (params : Array F) (events : List Event) (kind : Nat)
    (id count : F) (commit : Digest) (xs : List F) : Prop :=
  ∃ a r out, Active key params events .header a r out ∧ cell r.cur 1 = id ∧
    (cell r.cur 2).val = kind ∧ cell r.cur 3 = count ∧ rowDigest r 217 = commit ∧
    Terminal (localLog events) kind count commit xs

noncomputable def decoders (key : OracleCircuit) (params : Array F) (events : List Event)
    (base : Decoders) : Decoders :=
  { base with readNat := readNat (source key params events 9),
              readString := readString (source key params events 10) }

theorem commit_toList (r : Frame) :
    (Vector.ofFn (fun (i : Fin 8) => cell r.cur (102 + i.val))).toList =
      L.cols r.cur 102 8 := by
  apply List.ext_getElem (by simp [L.cols])
  intro i hi hj
  simp [L.cols]

theorem literalAuthentication {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
    (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (exprChecked : Expressions.checkInventory key = true)
    (commitChecked : ClosedExpr.checkCommitInventory key = true)
    (compress : UnitCompressLogged log events) (good : ¬Bad log)
    (base : Decoders) (refs : References) :
    ClosedExpr.LiteralAuthentication key params pvs traces events log
      (decoders key params events base) (references log refs) := by
  intro a trace pv j out id digest st pos provider found
  dsimp only
  intro digestEq
  let r := frameAt trace pv j
  let sr := frameAt st #[] pos
  let commit : EndToEnd.Digest := Vector.ofFn fun i => cell sr.cur (102 + i.val)
  have active : Active key params events .header a r out :=
    ⟨provider.airAt, provider.accepted, provider.included, provider.live⟩
  have idEq : cell r.cur 1 = id := provider.idEq.symm
  have read := found
  rw [← idEq] at read
  obtain ⟨tag, count⟩ := store_kind_count found
  have digestAt : rowDigest r 217 = digest := by
    rw [rowDigest_cols, active.commit_eq batch checked exprChecked commitChecked read, digestEq]
  have commitEq : commit.toList = digest := (commit_toList sr).trans digestEq.symm
  obtain ⟨rest, terminal⟩ :=
    active.terminal batch checked exprChecked (localLog_logged events)
  let xs := (Site.header.digits r ++ rest.flatten).take (cell r.cur 3).val
  change Terminal (localLog events) (cell r.cur 2).val (cell r.cur 3) (rowDigest r 217) xs at terminal
  rw [count, digestAt] at terminal
  have src (kind : Nat) (tagEq : (cell r.cur 2).val = kind)
      (term : Terminal (localLog events) kind (cell sr.cur 10) digest xs) :
      source key params events kind id (cell sr.cur 10) commit.toList xs :=
    ⟨a, r, out, active, idEq, tagEq, count, digestAt.trans commitEq.symm, commitEq.symm ▸ term⟩
  constructor
  · intro nat
    have code : (cell r.cur 2).val = 9 := congrArg Fin.val (tag.trans nat)
    rw [code] at terminal
    obtain ⟨ys, ⟨_, _, _, _, _, _, _, _, payload⟩, readEq⟩ := readNat_spec
      ⟨xs, src 9 code terminal, terminal.opening.length, terminal.canonical⟩
    rw [commitEq] at payload
    have opening : Opening log 24 (cell sr.cur 10) digest ys := payload.opening.in_log compress
    change _ ∧ natReference log digest =
      Core.Arithmetic.decode (readNat (source key params events 9) id (cell sr.cur 10) commit).val.digits
    rw [readEq]
    exact ⟨opening.tagged, opening.natReference_eq good⟩
  · intro str
    have code : (cell r.cur 2).val = 10 := congrArg Fin.val (tag.trans str)
    rw [code] at terminal
    obtain ⟨ys, ⟨_, _, _, _, _, _, _, _, payload⟩, readEq⟩ := readString_spec
      ⟨xs, src 10 code terminal, terminal.opening.length⟩
    rw [commitEq] at payload
    have opening : Opening log 25 (cell sr.cur 10) digest ys := payload.opening.in_log compress
    change _ ∧ stringReference log digest =
      (readString (source key params events 10) id (cell sr.cur 10) commit).val
    rw [readEq]
    exact ⟨opening.tagged, opening.stringReference_eq good⟩

end VLean.K.Literals
