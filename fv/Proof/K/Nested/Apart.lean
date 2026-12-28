import Proof.K.Nested.Apart.Params
import Proof.K.Nested.Apart.Witness
import Proof.K.Nested.LiteralHash
import Proof.K.Nested.View.Stage

/-! Interpretation of the `apart` family of the nested public certificate
(`docs/nested-public/contract.md` §1.12) on a checked production batch. A unit
request on any of its ten buses denotes the corresponding judgment of
`Spec/Rules/Families/NestedPublicApartness.lean` or
`NestedPublicSelection.lean`. Lookups in families which are not interpreted
here are the fields of `Reads`. -/

set_option autoImplicit false
namespace VLean.K.Nested.Apart
open Swirl Expressions CoreSoundness
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Infer (Bundle Unit readE readA)
open J0 (Digest Bad)
open J0.Encoding (logOf)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {B : Bundle} {H : Header} {digest : ConLeche.Literal → List F}
  {block first : F}

/-- The meanings of the ten apartness buses at one certificate key. -/
structure Meaning (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first : F) (B : Bundle) (H : Header) : Prop where
  key : ∀ {i us ds : F}, Unit events 324 [block, first, i, us, ds] →
    ∃ M, H.classes[i.val]? = some M ∧
      KeyApartAt B.source B.stage B.params B.view H.shape H.formerTys M
        ((Arrays.readLevels traces us).map (level B.names)) (readA B d traces ds)
  params : ∀ {h depth xs ys j : F}, Unit events 325 [block, first, h, depth, xs, ys, j] →
    ParamsApartAt B.source B.stage B.params B.view H.absM H.pfvs depth.val
      ((readA B d traces xs).drop j.val) ((readA B d traces ys).drop j.val)
  param : ∀ {h depth a b : F}, Unit events 326 [block, first, h, depth, a, b] →
    ParamApartAt B.source B.stage B.params B.view H.absM H.pfvs depth.val
      (readE B d traces a) (readE B d traces b)
  terms : ∀ {h depth x y : F}, Unit events 327 [block, first, h, depth, x, y] →
    ApartAt B.source B.stage B.params B.view depth.val (readE B d traces x) (readE B d traces y)
  args : ∀ {h depth xs ys j : F}, Unit events 328 [block, first, h, depth, xs, ys, j] →
    ApartArgsAt B.source B.stage B.params B.view depth.val
      ((readA B d traces xs).drop j.val) ((readA B d traces ys).drop j.val)
  pair : ∀ {depth x y : F}, Unit events 329 [block, first, depth, x, y] →
    ApartPairAt B.source B.stage B.params B.view depth.val (readE B d traces x) (readE B d traces y)
  heads : ∀ {depth x y : F}, Unit events 330 [block, first, depth, x, y] →
    ApartHeadsAt B.source B.stage B.params B.view depth.val (readE B d traces x) (readE B d traces y)
  headData : ∀ {depth x : F}, Unit events 331 [block, first, depth, x] →
    ApartHeadData B.source B.stage B.params B.view depth.val (readE B d traces x)
  direct : ∀ {x y : F}, Unit events 332 [x, y] →
    DirectApart (readE B d traces x) (readE B d traces y)
  inert : ∀ {x : F}, Unit events 333 [block, first, x] → ApartInert B.stage (readE B d traces x)

theorem meaning_of_inventory
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkInventory key = true)
    (reads : Reads events d traces block first B H) (ident : Identity events d traces B digest) :
    Meaning events d traces block first B H := by
  have rows := inventory
  simp only [checkInventory, Bool.and_eq_true] at rows
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, pair⟩, heads⟩, data⟩, direct⟩, inert⟩ := rows
  exact {
    key := npKeyApart_of_request store checks inventory reads ident
    params := npParamsApart_of_request store checks inventory reads ident
    param := npParamApart_of_request store checks inventory reads ident
    terms := npApart_of_request store checks inventory reads ident
    args := npApartArgs_of_request store checks inventory reads ident
    pair := npApartPair_of_request store checks pair inert reads ident
    heads := npApartHeads_of_request store checks heads inert direct data reads ident
    headData := npHeadData_of_request store checks data reads
    direct := npDirect_of_request store checks direct ident.slots
    inert := npApartInert_of_request store inert reads }

/-- The stage lookup of `Reads` follows from the View family when the bundle
stage is the constructor stage of the public block. -/
theorem stage_of_view
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checked : View.checkInventory key = true)
    {before : Core.Families.Context} {p : Core.Families.Nested.PublicBlock}
    {roles : Core.Families.Roles}
    (history : View.Prefix key params pvs traces events (Arrays.withLevels d traces) before first.val)
    (source : View.SourceObservations before (Arrays.withLevels d traces) events)
    (members : View.MemberReads events (Arrays.withLevels d traces) traces block first p)
    (layout : View.StageLayout before p) (stage : B.stage = View.stageContext before p roles 2)
    {slot : F} (sent : Unit events 246 [block, first, 2, slot, 1]) :
    ∃ arity template provider, B.stage.1.constType (d.slot slot) arity template provider ∧
      B.stage.2.isInd (d.slot slot) = true := by
  obtain ⟨_, ⟨_, head⟩ | ⟨off, _⟩⟩ :=
    View.stage_of_request (roles := roles) store checked history source members layout sent
  · obtain ⟨arity, template, provider, typed, ind⟩ := head
    rw [stage]
    exact ⟨arity, template, provider, typed, ind⟩
  · exact absurd off (by decide)

/-- A literal reading does not depend on the numbering of slots. -/
private theorem literal_numbered (names : Names) (d : Decoders) {e : F} {l : ConLeche.Literal}
    (value : Shift.readTerm names (numbered d) traces e = .lit l) :
    Shift.readTerm names d traces e = .lit l := by
  rw [Shift.readTerm, readExpr] at value ⊢
  cases found : rowAt traces e with
  | none => rw [found] at value; exact value
  | some a =>
    rw [found] at value
    simp only [construct] at value ⊢
    split at value <;> first | exact value | simp [term] at value

/-- All ten meanings on a checked production batch. Slots are numbered by
their identifiers in the batch. The digest comparison of distinct literals
uses the permutation log of the batch. -/
theorem meaning_of_checked_batch {p : Equiv.Perm EndToEnd.Block} {seen : Finset EndToEnd.Block}
    {w : EndToEnd.Witness} {imports exports : EndToEnd.Digest} {trace : Trace}
    (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen w imports exports events trace)
    (stores : Stores.checkInventory key = true) (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (hashRows : ClosedExpr.checkInventory key = true)
    (commits : ClosedExpr.checkCommitInventory key = true) (literals : Literals.checkInventory key = true)
    (checks : HelperChecks key) (inventory : checkInventory key = true)
    (good : ¬Bad (logOf p seen)) (slot : Digest → Nat)
    (reads : Reads events (numbered (Judgment.decoder key params events slot w.traces)) w.traces
      block first B H) :
    Meaning events (numbered (Judgment.decoder key params events slot w.traces)) w.traces
      block first B H :=
  let exprBatch := batch.expressionBatch keyChecks stores
  meaning_of_inventory
    ⟨exprBatch, expressions, arrays, Arrays.agrees exprBatch checks.infer.levels arrays _⟩
    checks inventory reads
    ⟨fun _ _ same => Fin.ext same, fun sent value =>
      LiteralHash.reads_of_checked_batch keyChecks batch stores expressions hashRows commits literals
        good slot B.names sent (literal_numbered B.names _ value)⟩

end VLean.K.Nested.Apart
