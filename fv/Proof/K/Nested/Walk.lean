import Proof.K.Nested.LiteralHash
import Proof.K.Nested.Membership
import Proof.K.Nested.Walk.Frames
import Proof.K.Nested.Walk.Witness

/-! Interpretation of the `walk` family of the nested public certificate
(`docs/nested-public/walk.md`) on a checked production batch, for its first 49
rules, NpWalkField to NpCrest. A unit request on NpWalkField, NpWalkTele,
NpWalkCtors or NpWalkFrame denotes a node of `WalkAt` of
`Spec/Rules/Families/NestedPublicPositiveWalk.lean`, con-leche's positivity
derivation. The four buses share one induction on the natural value of the
request height. The other fifteen buses denote its side conditions.

Lookups in families which are not interpreted here are the fields of
`Outside`. The rules do not check that the three stack arrays are parallel and
hold applied constants, nor that a hole array has no `bvar 0`. These are
premises on the arguments of a request (`Stack`, `.bvar 0 ∉ holes`). `Stack`
holds at the empty stack, and the frame rule establishes both for the
constructor list which it requests. -/

set_option autoImplicit false
namespace VLean.K.Nested.Walk
open Swirl Expressions CoreSoundness
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open LevelNorm (Member Split on eq need natural)
open Infer (Bundle Unit readE readA)
open Select (name readL)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {B : Bundle} {m : Member} {r : Frame} {block first : F} {ctx : ConLeche.NestCtx}
  {table : ConLeche.Name → ConLeche.ConstantVal × Nat} {P : ConLeche.NestCtorNf → Prop}

local notation "v" => cell r.cur

open Apart (Identity)
open J0 (Digest Bad)
open J0.Encoding (logOf)

variable {digest : ConLeche.Literal → List F}

/-- The four meanings of the recursive buses at one height. -/
structure AtHeight (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first : F) (B : Bundle) (ctx : ConLeche.NestCtx)
    (table : ConLeche.Name → ConLeche.ConstantVal × Nat) (P : ConLeche.NestCtorNf → Prop)
    (h : F) : Prop where
  field : ∀ {n act pK pH pB dep kb e code nf : F},
    Unit events 270 [block, first, h, n, act, pK, pH, pB, dep, kb, e, code, nf] →
    FieldMeaning B d traces ctx P n act pK pH pB dep kb e code nf
  tele : ∀ {n act pK pH pB base nF j cur ks nds res : F},
    Unit events 271 [block, first, h, n, act, pK, pH, pB, base, nF, j, cur, ks, nds, res] →
    TeleMeaning B d traces ctx P n act pK pH pB base nF j cur ks nds res
  ctors : ∀ {n act pK pH pB hi us ds names holes cs i : F},
    Unit events 272 [block, first, h, n, act, pK, pH, pB, hi, us, ds, names, holes, cs, i] →
    CtorsMeaning B d traces ctx table P n act pK pH pB hi us ds names holes cs i
  frame : ∀ {n act pK pH pB us ds gN gT : F},
    Unit events 273 [block, first, h, n, act, pK, pH, pB, us, ds, gN, gT] →
    FrameMeaning B d traces ctx P n act pK pH pB us ds gN gT

theorem walkAtHeight
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (walks : WalkChecks key) (field : checkField key = true)
    (tele : checkTele key = true) (ctors : checkCtors key = true) (frame : checkFrame key = true)
    (look : Lookups events d traces B) (out : Outside events d traces block first B ctx table P)
    {h : F} : AtHeight events d traces block first B ctx table P h := by
  induction rank : h.val using Nat.strong_induction_on generalizing h with
  | ind _ ih =>
    have below : Below events d traces block first B ctx table P h := {
      field := fun lt sent => (ih _ (rank ▸ lt) rfl).field sent
      tele := fun lt sent => (ih _ (rank ▸ lt) rfl).tele sent
      ctors := fun lt sent => (ih _ (rank ▸ lt) rfl).ctors sent
      frame := fun lt sent => (ih _ (rank ▸ lt) rfl).frame sent }
    exact {
      field := fun sent => npWalkField_of_request store field walks look out sent below
      tele := fun sent => npWalkTele_of_request store checks tele look sent below
      ctors := fun sent => npWalkCtors_of_request store checks ctors walks look out sent below
      frame := fun sent => npWalkFrame_of_request store checks frame walks look out sent below }

/-- The meanings of the nineteen buses of `Walk.Inventory` at one certificate
key. -/
structure Meaning (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first : F) (B : Bundle) (ctx : ConLeche.NestCtx)
    (table : ConLeche.Name → ConLeche.ConstantVal × Nat) (P : ConLeche.NestCtorNf → Prop) :
    Prop where
  walk : ∀ h : F, AtHeight events d traces block first B ctx table P h
  notIn : ∀ {act kt j : F}, Unit events 274 [block, first, act, kt, j] →
    ∀ x ∈ (readA B d traces act).drop j.val, readE B d traces kt ≠ x
  progScoped : ∀ {pK depth j : F}, Unit events 275 [block, first, pK, depth, j] →
    ∀ x ∈ (readA B d traces pK).drop j.val, ∀ a ∈ x.getAppArgs, ConLeche.Expr.WScoped depth.val a
  grpCheck : ∀ {hi us ds gN gT j : F}, Unit events 276 [block, first, hi, us, ds, gN, gT, j] →
    ((readNames B d traces gN).drop j.val).Nodup ∧
      ∀ q, j.val ≤ q → q < (readNames B d traces gN).length →
        MemberAt B ctx hi.val (readNames B d traces gN) (readA B d traces gT) (readL B traces us)
          (readA B d traces ds) q
  grpNews : ∀ {hi us ds gN gT j keys holes bases : F},
    Unit events 277 [block, first, hi, us, ds, gN, gT, j, keys, holes, bases] →
    readA B d traces keys = ((readNames B d traces gN).drop j.val).map (fun n =>
        ConLeche.Expr.mkAppN (.const n (readL B traces us)) (readA B d traces ds)) ∧
      readA B d traces bases = ((readNames B d traces gN).drop j.val).map fun _ => .bvar hi.val
  u4 : ∀ {hi ks nds cur i : F}, Unit events 278 [block, first, hi, ks, nds, cur, i] →
    ∀ q, i.val ≤ q → Unused (readKinds B d traces ks)
      (ConLeche.closeTelescope (readA B d traces nds) hi.val (readE B d traces cur)) q
  site : ∀ {fuel depth e : F}, Unit events 279 [block, first, fuel, depth, e] →
    literalSite ctx fuel.val depth.val (readE B d traces e) = true
  sites : ∀ {fvs fuel i : F}, Unit events 280 [block, first, fvs, fuel, i] →
    ∀ q, i.val ≤ q → ∀ field, (readA B d traces fvs)[q]? = some field →
      literalSite ctx fuel.val (ctx.hiAt 0 + q) field.fvarTypeD = true
  instLit : ∀ {hi i us ds nI cty : F},
    Unit events 281 [block, first, hi, i, us, ds, nI, cty] →
    InstLit ctx hi.val ⟨name d i, readL B traces us, readA B d traces ds⟩ nI.val
      (readE B d traces cty)
  instBind : ∀ {hi bs i : F}, Unit events 282 [block, first, hi, bs, i] →
    ∀ b ∈ (readA B d traces bs).drop i.val, b.nestOcc ctx.names ctx.nP hi.val = false
  keyAt : ∀ {depth i us ds : F}, Unit events 283 [block, first, depth, i, us, ds] →
    KeyAt B.source B.stage B.params B.view ctx depth.val (name d i) (readL B traces us)
      (readA B d traces ds)
  groupCtors : ∀ {nPc names i acc : F}, Unit events 287 [block, first, nPc, names, i, acc] →
    ConLeche.groupCtors ctx nPc.val ((readNames B d traces names).drop i.val) =
      some (readCtors table B d traces acc)
  mates : ∀ {i all j acc : F}, Unit events 288 [block, first, i, all, j, acc] →
    (readNames B d traces all).eraseDups =
      List.eraseDupsBy.loop (· == ·) ((readNames B d traces all).drop j.val)
        (readNames B d traces acc)
  crest : ∀ {names us ds holes cty crest : F},
    Unit events 289 [block, first, names, us, ds, holes, cty, crest] →
    .bvar 0 ∉ readA B d traces holes →
    ConLeche.nestCrest (readNames B d traces names) (readL B traces us) (readA B d traces ds)
      (readA B d traces holes) (readE B d traces cty) = some (readE B d traces crest)
  fvbAll : ∀ {xs depth j res : F}, Unit events 305 [xs, depth, j, res] →
    res = Occur.bit (((readA B d traces xs).drop j.val).all fun x => decide (x.fvarB ≤ depth.val))
  filterNe : ∀ {xs i j out : F}, Unit events 306 [xs, i, j, out] →
    ((readNames B d traces xs).drop j.val).filter (· != name d i) = readNames B d traces out

theorem meaning_of_inventory
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkInventory key = true)
    (out : Outside events d traces block first B ctx table P)
    (ident : Identity events d traces B digest) :
    Meaning events d traces block first B ctx table P := by
  simp only [checkInventory, Bool.and_eq_true] at inventory
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨field, tele⟩, ctors⟩, frame⟩, notIn⟩, progScoped⟩, grpCheck⟩, grpNews⟩, u4⟩,
    site⟩, sites⟩, instLit⟩, instBind⟩, keyAt⟩, groupCtors⟩, mates⟩, crest⟩, fvbAll⟩, filterNe⟩ :=
    inventory
  have look := lookups_of_checks store checks ident
  have walks : WalkChecks key := ⟨notIn, progScoped, grpCheck, grpNews, u4, instLit, instBind,
    keyAt, groupCtors, mates, crest, fvbAll, filterNe⟩
  exact {
    walk := fun _ => walkAtHeight store checks walks field tele ctors frame look out
    notIn := npNotIn_of_request store notIn look
    progScoped := npProgScoped_of_request store progScoped look
    grpCheck := npGrpCheck_of_request store checks grpCheck instLit instBind keyAt look out
    grpNews := npGrpNews_of_request store checks grpNews look
    u4 := npU4_of_request store u4 look
    site := npSite_of_request store site look out
    sites := npSites_of_request store sites site look out
    instLit := npInstLit_of_request store instLit instBind look out
    instBind := npInstBind_of_request store instBind look out
    keyAt := npKeyAt_of_request store checks keyAt look out
    groupCtors := npGroupCtors_of_request store groupCtors look out
    mates := npFrameMates_of_request store checks mates look
    crest := npCrest_of_request store crest look
    fvbAll := npFvbAll_of_request store fvbAll look
    filterNe := npFilterNe_of_request store checks filterNe look }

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

/-- All nineteen meanings on a checked production batch. Slots are numbered by
their identifiers in the batch. The digest comparison of distinct literals
uses the permutation log of the batch. -/
theorem meaning_of_checked_batch {p : Equiv.Perm EndToEnd.Block} {seen : Finset EndToEnd.Block}
    {w : EndToEnd.Witness} {imports exports : EndToEnd.Digest} {trace : Trace}
    (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen w imports exports events trace)
    (stores : Stores.checkInventory key = true) (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (hashRows : ClosedExpr.checkInventory key = true)
    (commits : ClosedExpr.checkCommitInventory key = true)
    (literals : Literals.checkInventory key = true) (checks : HelperChecks key)
    (inventory : checkInventory key = true) (good : ¬Bad (logOf p seen)) (slot : Digest → Nat)
    (d : Decoders) (decoder : d = numbered (Judgment.decoder key params events slot w.traces))
    (out : Outside events d w.traces block first B ctx table P) :
    Meaning events d w.traces block first B ctx table P := by
  subst decoder
  have exprBatch := batch.expressionBatch keyChecks stores
  exact meaning_of_inventory
    ⟨exprBatch, expressions, arrays, Arrays.agrees exprBatch checks.apart.infer.levels arrays _⟩
    checks inventory out
    ⟨fun _ _ same => Fin.ext same, fun sent value =>
      LiteralHash.reads_of_checked_batch keyChecks batch stores expressions hashRows commits literals
        good slot B.names sent (literal_numbered B.names _ value)⟩

/-! ## Requests at the empty stack -/

/-- The walk of the block's own constructors, in the form of `RootCertAt`. -/
theorem Meaning.ctors_root (meaning : Meaning events d traces block first B ctx table P)
    {h n nil hi us ds names holes cs : F} (empty : readA B d traces nil = [])
    (present : .bvar 0 ∉ readA B d traces holes)
    (sent : Unit events 272 [block, first, h, n, nil, nil, nil, nil, hi, us, ds, names, holes, cs,
      0]) :
    WalkAt B.source B.stage B.params B.view P ctx n.val (.ctors [] [] hi.val (readL B traces us)
      (readA B d traces ds) (readNames B d traces names) (readA B d traces holes)
      (readCtors table B d traces cs)) := by
  have walk := (meaning.walk h).ctors sent (nil_stack empty).1 present
  rwa [(nil_stack empty).2, readAct, empty] at walk

/-- The walk of one constructor's fields, in the form of `RootTeleAt`. -/
theorem Meaning.tele_root (meaning : Meaning events d traces block first B ctx table P)
    {h n nil base nF j cur ks nds res : F} (empty : readA B d traces nil = [])
    (sent : Unit events 271 [block, first, h, n, nil, nil, nil, nil, base, nF, j, cur, ks, nds,
      res]) :
    WalkAt B.source B.stage B.params B.view P ctx n.val (.tele [] [] base.val nF.val j.val
      (readE B d traces cur) (readKinds B d traces ks) (readA B d traces nds)
      (readE B d traces res)) := by
  have walk := (meaning.walk h).tele sent (nil_stack empty).1
  rwa [(nil_stack empty).2, readAct, empty] at walk

/-- The frame of a seed, in the form of `SeedCertAt`. -/
theorem Meaning.frame_root (meaning : Meaning events d traces block first B ctx table P)
    {h n nil us ds gN gT : F} (empty : readA B d traces nil = [])
    (sent : Unit events 273 [block, first, h, n, nil, nil, nil, nil, us, ds, gN, gT]) :
    WalkAt B.source B.stage B.params B.view P ctx n.val (.frame [] [] (readL B traces us)
      (readA B d traces ds) (readGroup B d traces gN gT)) := by
  have walk := (meaning.walk h).frame sent (nil_stack empty).1
  rwa [(nil_stack empty).2, readAct, empty] at walk

end VLean.K.Nested.Walk
