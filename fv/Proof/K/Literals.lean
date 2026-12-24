import Proof.K.Literals.Lookup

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

theorem source_unique {key : OracleCircuit} {params : Array F} {events : List Event} {log : Log}
    {kind : Nat} {id count : F} {commit : Digest} {xs ys : List F}
    (compress : UnitCompressLogged log events) (good : ¬Bad log)
    (hx : source key params events kind id count commit xs)
    (hy : source key params events kind id count commit ys) : xs = ys := by
  obtain ⟨_, _, _, _, _, _, _, _, tx⟩ := hx
  obtain ⟨_, _, _, _, _, _, _, _, ty⟩ := hy
  exact ((tx.opening.in_log compress).payload_eq good).symm.trans
    ((ty.opening.in_log compress).payload_eq good)

theorem readNat_of_source {key : OracleCircuit} {params : Array F} {events : List Event} {log : Log}
    {id count : F} {commit : EndToEnd.Digest} {xs : List F}
    (compress : UnitCompressLogged log events) (good : ¬Bad log)
    (h : source key params events 9 id count commit.toList xs) :
    (readNat (source key params events 9) id count commit).val.digits = natDigits xs := by
  have witness := h
  obtain ⟨_, _, _, _, _, _, _, _, terminal⟩ := witness
  obtain ⟨ys, choice, eq⟩ := readNat_spec ⟨xs, h, terminal.opening.length, terminal.canonical⟩
  rw [eq, source_unique compress good choice h]

theorem readString_of_source {key : OracleCircuit} {params : Array F} {events : List Event} {log : Log}
    {id count : F} {commit : EndToEnd.Digest} {xs : List F}
    (compress : UnitCompressLogged log events) (good : ¬Bad log)
    (h : source key params events 10 id count commit.toList xs) :
    (readString (source key params events 10) id count commit).val = stringValue xs := by
  have witness := h
  obtain ⟨_, _, _, _, _, _, _, _, terminal⟩ := witness
  obtain ⟨ys, choice, eq⟩ := readString_spec ⟨xs, h, terminal.opening.length⟩
  rw [eq, source_unique compress good choice h]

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
    have opening : Opening log 24 (cell sr.cur 10) digest xs := terminal.opening.in_log compress
    change _ ∧ natReference log digest =
      Core.Arithmetic.decode (readNat (source key params events 9) id (cell sr.cur 10) commit).val.digits
    rw [readNat_of_source compress good (src 9 code terminal)]
    exact ⟨opening.tagged, opening.natReference_eq good⟩
  · intro str
    have code : (cell r.cur 2).val = 10 := congrArg Fin.val (tag.trans str)
    rw [code] at terminal
    have opening : Opening log 25 (cell sr.cur 10) digest xs := terminal.opening.in_log compress
    change _ ∧ stringReference log digest =
      (readString (source key params events 10) id (cell sr.cur 10) commit).val
    rw [readString_of_source compress good (src 10 code terminal)]
    exact ⟨opening.tagged, opening.stringReference_eq good⟩


section
variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}

private theorem source_of_digit {trace : Trace} {j : Nat} {fields : List F}
    {natural : Bool} {id pos value : F}
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (exprChecked : Expressions.checkInventory key = true)
    (commitChecked : ClosedExpr.checkCommitInventory key = true)
    (found : Stores.ReadAt traces (.expr 1) trace j id fields)
    (request : (((if natural then 95 else 115), [id, pos, value]), (1 : F)) ∈ events) :
    let r := frameAt trace #[] j
    let kind := if natural then 9 else 10
    ∃ xs, source key params events kind id (cell r.cur 10) (L.cols r.cur 102 8) xs ∧
      xs[pos.val]? = some value ∧ ValidDigit kind (cell r.cur 10).val pos.val value := by
  obtain ⟨dt, dj, df, a, r, out, xs, matched, head, idEq, tag, count, commit, opened, digit⟩ :=
    terminal_of_digit_request batch checked exprChecked commitChecked request
  obtain ⟨_, rfl, rfl, _⟩ := found.unique batch.stores batch.evaluation batch.bounds rfl matched
  have tagEq : (cell r.cur 2).val = if natural then 9 else 10 := by cases natural <;> simp [tag]
  have hi := List.getElem?_eq_some_iff.mp digit
  obtain ⟨within, eq⟩ := hi
  refine ⟨xs, ⟨a, r, out, head, idEq, tagEq, count, commit, opened⟩, digit, ?_⟩
  rw [← eq]
  exact opened.digit _ within

/-- All actual NatDigit requests agree with the batch-local constructor
read, including requests whose matching provider is a separate chunk. -/
theorem natDigit_agrees {trace : Trace} {j : Nat} {fields : List F} {id pos value : F}
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (exprChecked : Expressions.checkInventory key = true)
    (commitChecked : ClosedExpr.checkCommitInventory key = true)
    (compress : UnitCompressLogged log events) (good : ¬Bad log)
    (base : Decoders) (found : Stores.ReadAt traces (.expr 1) trace j id fields)
    (request : ((95, [id, pos, value]), (1 : F)) ∈ events) :
    let r := frameAt trace #[] j
    let commit : EndToEnd.Digest := Vector.ofFn fun i => cell r.cur (102 + i.val)
    Core.Arithmetic.digit ((decoders key params events base).readNat id
      (cell r.cur 10) commit).val.digits pos.val = value.val := by
  let r := frameAt trace #[] j
  let commit : EndToEnd.Digest := Vector.ofFn fun i => cell r.cur (102 + i.val)
  obtain ⟨xs, src, digit, valid⟩ :=
    source_of_digit (natural := true) batch checked exprChecked commitChecked found request
  have sourceAt : source key params events 9 id (cell r.cur 10) commit.toList xs := by
    rw [commit_toList]
    exact src
  change Core.Arithmetic.digit (readNat (source key params events 9) id
    (cell r.cur 10) commit).val.digits pos.val = value.val
  rw [readNat_of_source compress good sourceAt]
  simp only [Core.Arithmetic.digit, natDigits, List.getElem?_map, digit, Option.map_some,
    Option.getD_some]
  exact Nat.mod_eq_of_lt ((valid.1 rfl).1)

/-- All actual StringScalar requests agree with the batch-local constructor
read at the requested character index. -/
theorem stringScalar_agrees {trace : Trace} {j : Nat} {fields : List F} {id pos value : F}
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (exprChecked : Expressions.checkInventory key = true)
    (commitChecked : ClosedExpr.checkCommitInventory key = true)
    (compress : UnitCompressLogged log events) (good : ¬Bad log)
    (base : Decoders) (found : Stores.ReadAt traces (.expr 1) trace j id fields)
    (request : ((115, [id, pos, value]), (1 : F)) ∈ events) :
    let r := frameAt trace #[] j
    let commit : EndToEnd.Digest := Vector.ofFn fun i => cell r.cur (102 + i.val)
    ((decoders key params events base).readString id
      (cell r.cur 10) commit).val.toList[pos.val]? = some (Char.ofNat value.val) := by
  let r := frameAt trace #[] j
  let commit : EndToEnd.Digest := Vector.ofFn fun i => cell r.cur (102 + i.val)
  obtain ⟨xs, src, digit, _⟩ :=
    source_of_digit (natural := false) batch checked exprChecked commitChecked found request
  have sourceAt : source key params events 10 id (cell r.cur 10) commit.toList xs := by
    rw [commit_toList]
    exact src
  change (readString (source key params events 10) id
    (cell r.cur 10) commit).val.toList[pos.val]? = _
  rw [readString_of_source compress good sourceAt]
  simp only [stringValue, String.toList_ofList, List.getElem?_map, digit, Option.map_some]

end

end VLean.K.Literals
