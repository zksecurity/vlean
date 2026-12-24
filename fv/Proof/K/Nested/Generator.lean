import Proof.K.Nested.Generator.Block
import Proof.K.Nested.Generator.Gen
import Proof.K.Nested.Generator.Witness
import Proof.K.Derivation

/-! Interpretation of the generator providers in the nested public certificate.

`Interprets` lists, for each of the 22 buses, the con-leche equation which a
unit request at one certificate key gives. The main clauses are

* bus 365: `classGenRecTy` returns the requested recursor type;
* bus 368: `classGenRule` returns the requested rule;
* bus 371: `pubGenWithData` of the block, its parameters, the source view and
  the class reading over the recorded walked data is the recorded input.

They are proved from the rows of a checked K batch. The entries read outside
the family enter as `Reads`: the block's entries follow from the header rows
(`Block`), and `ClassReads` states the class tables, the class majors (bus 349),
the motive positions (bus 351) and the source view (buses 241 and 242).
`Witness` shows that these premises hold together on a nonempty certificate. -/

set_option autoImplicit false
namespace VLean.K.Nested.Generator
open Swirl Expressions Core
open Core.Families.Nested.PublicCheck
open CoreSoundness
open Judgment.Application (Store)

/-- The meaning of a unit request on each generator bus at one key. -/
structure Interprets (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first : F) (C : Cert) : Prop where
  minorScan : ∀ {i ctor s hits at_ : F}, Unit events 352 [block, first, i, ctor, s, hits, at_] →
    ScanAt C d i ctor s hits at_
  minorSlot : ∀ {i ctor s : F}, Unit events 353 [block, first, i, ctor, s] →
    ∃ ihs, C.read.slots[s.val]? = some (.minor i.val (nameOf d ctor) ihs) ∧
      ConLeche.classMinorSlot (m := Except ConLeche.CheckError) C.read i.val (nameOf d ctor) =
        .ok (s.val, ihs)
  ihScan : ∀ {s i l hits t : F}, Unit events 354 [block, first, s, i, l, hits, t] →
    IhScanAt C s i l hits t
  fieldsOf : ∀ {i j s fvs l : F}, Unit events 355 [block, first, i, j, s, fvs, l] →
    ∀ {x : ConLeche.ClassCtor}, C.ctor i.val j.val = some x →
    ∀ {n : Nat} {ctor' : ConLeche.Name} {ihs : List (Nat × Nat)},
      C.read.slots[s.val]? = some (.minor n ctor' ihs) → ∀ ctor : ConLeche.Name,
      ConLeche.classFieldsOf (m := Except ConLeche.CheckError) C.shape ctor ihs l.val
        ((readA C d traces fvs).drop l.val) = .ok (x.kinds.drop l.val)
  /-- The class majors are part of the meaning of bus 371 and a premise of
  buses 356, 370 and 373, whose rows do not request them. -/
  ctorGen : pubMajors (ConLeche.mkFEnv C.view) C.shape C.params C.read = some C.classes →
    ∀ {i j : F}, Unit events 356 [block, first, i, j] → CtorOk C i.val j.val
  formerTy : ∀ {i : F}, Unit events 357 [block, first, i] →
    ∃ M ty, C.classes[i.val]? = some M ∧ C.formerTys[i.val]? = some ty ∧
      pubFormerTy (ConLeche.mkFEnv C.view) C.shape M = some ty
  majorAt : ∀ {i depth ifs maj : F}, Unit events 358 [block, first, i, depth, ifs, maj] →
    C.gen.major i.val depth.val = some (readA C d traces ifs, readE C d traces maj)
  motiveTy : ∀ {i depth out : F}, Unit events 359 [block, first, i, depth, out] →
    C.gen.motiveTy i.val depth.val = some (readE C d traces out)
  ihParts : ∀ {t tele w depth xs idx : F}, Unit events 360 [block, first, t, tele, w, depth, xs, idx] →
    C.gen.ihParts t.val tele.val (readE C d traces w) depth.val =
      some (readA C d traces xs, readA C d traces idx)
  minorTy : ∀ {i j depth out : F}, Unit events 361 [block, first, i, j, depth, out] →
    ∃ x, C.ctor i.val j.val = some x ∧ C.gen.minorTy i.val x depth.val = some (readE C d traces out)
  minorIhs : ∀ {i j depth fvs ws n acc : F},
    Unit events 362 [block, first, i, j, depth, fvs, ws, n, acc] →
    ∀ {x : ConLeche.ClassCtor}, C.ctor i.val j.val = some x →
      Generator.minorIhs C.gen x depth.val (readA C d traces fvs) (readA C d traces ws) n.val =
        some (readA C d traces acc)
  preOk : ∀ {s : F}, Unit events 363 [block, first, s] → SlotOk C s.val
  preFind : ∀ {i ctor j x : F}, Unit events 364 [block, first, i, ctor, j, x] → FindAt C d i ctor j x
  genRecTy : ∀ {i out : F}, Unit events 365 [block, first, i, out] →
    ConLeche.classGenRecTy C.gen i.val = some (readE C d traces out)
  recOfScan : ∀ {t r : F}, Unit events 366 [block, first, t, r] → RecScanAt C t r
  recOf : ∀ {t slot : F}, Unit events 367 [block, first, t, slot] →
    ConLeche.classRecOf C.read.recCls C.recs t.val = some (nameOf d slot)
  genRule : ∀ {i j us out : F}, Unit events 368 [block, first, i, j, us, out] →
    ∃ x, C.ctor i.val j.val = some x ∧
      ConLeche.classGenRule C.gen (ConLeche.classRecOf C.read.recCls C.recs) (readU C traces us)
        i.val x = some (readE C d traces out)
  ruleIhs : ∀ {i j us fvs ws pvars n acc : F},
    Unit events 369 [block, first, i, j, us, fvs, ws, pvars, n, acc] →
    ∀ {x : ConLeche.ClassCtor}, C.ctor i.val j.val = some x →
      Generator.ruleIhs C.gen (ConLeche.classRecOf C.read.recCls C.recs) (readU C traces us) x
          (readA C d traces fvs) (readA C d traces ws) (readA C d traces pvars) n.val =
        some (readA C d traces acc)
  genStep : pubMajors (ConLeche.mkFEnv C.view) C.shape C.params C.read = some C.classes →
    ∀ {i : F}, Unit events 370 [block, first, i] →
      ∀ i', i.val ≤ i' → i' < C.classes.length → ClassOk C i'
  gen : Unit events 371 [block, first] →
    pubGenWithData (ConLeche.mkFEnv C.view) C.shape C.params C.read C.walked = some C.gen
  visited : Unit events 371 [block, first] → ∀ i, Visits events block first C i 0
  ctorRequests : ∀ {i j : F}, Unit events 356 [block, first, i, j] →
    ∃ slot nf tyD tyN s, Unit events 234 [block, first, i, j, slot, nf, tyD, tyN, s] ∧
      Unit events 353 [block, first, i, slot, s]
  preAll : ∀ {n : F}, Unit events 372 [block, first, n] → ∀ s < n.val, SlotOk C s
  ctorGenAll : pubMajors (ConLeche.mkFEnv C.view) C.shape C.params C.read = some C.classes →
    ∀ {i j : F}, Unit events 373 [block, first, i, j] → CtorsFrom C i.val j.val

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {block first : F} {C : Cert}

theorem interprets_of_setting (S : Setting key params pvs heights traces events d block first C) :
    Interprets events d traces block first C where
  minorScan := npMinorScan_of_request S
  minorSlot := npMinorSlot_of_request S
  ihScan := npIhScan_of_request S
  fieldsOf sent _ at_ _ _ _ slot := npFieldsOf_of_request S sent at_ slot
  ctorGen majors _ _ := npCtorGen_of_request S majors
  formerTy := npFormerTy_of_request S
  majorAt sent := (npMajorAt_of_request S sent).2
  motiveTy := npMotiveTy_of_request S
  ihParts := npIhParts_of_request S
  minorTy := npMinorTy_of_request S
  minorIhs sent _ := npMinorIhs_of_request S sent
  preOk := npPreOk_of_request S
  preFind := npPreFind_of_request S
  genRecTy := npGenRecTy_of_request S
  recOfScan := npRecOfScan_of_request S
  recOf := npRecOf_of_request S
  genRule := npGenRule_of_request S
  ruleIhs sent _ := npRuleIhs_of_request S sent
  genStep majors _ := npGenStep_of_request S majors
  gen := npGen_of_request S
  visited sent := (generated_and_visited S sent).2
  ctorRequests := ctor_requests S
  preAll := npPreAll_of_request S
  ctorGenAll majors _ _ := npCtorGenAll_of_request S majors

/-- The setting of a store whose helper providers are checked. -/
theorem setting_of_store (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checked : checkInventory key = true) (levels : Levels.checkAir key = true)
    (helpers : HelperChecks key) (slots : Function.Injective d.slot)
    (reads : Reads events d traces block first C) :
    Setting key params pvs heights traces events d block first C :=
  ⟨store, checked, levels, fun {_ _} _ eq => slots eq, helpers_of_store store helpers slots rfl, reads⟩

section Batch
variable {perm : Equiv.Perm EndToEnd.Block} {seen : Finset EndToEnd.Block}
  {witness : EndToEnd.Witness} {imports exports : EndToEnd.Digest} {trace : Trace}

/-- The layout checks of the production key which the interpretations use. -/
structure Checks (key : OracleCircuit) : Prop where
  stores : Stores.checkInventory key = true
  expressions : Expressions.checkInventory key = true
  arrays : Arrays.checkInventory key = true
  levels : Levels.checkAir key = true
  generator : checkInventory key = true
  helpers : HelperChecks key

theorem store_of_checked_batch (keyChecks : KeyChecks key) (checks : Checks key)
    (batch : CheckedBatch key params perm seen witness imports exports events trace) (d : Decoders) :
    Store key params witness.publicValues witness.heights witness.traces events
      (Arrays.withLevels d witness.traces) :=
  let exprBatch := batch.expressionBatch keyChecks checks.stores
  ⟨exprBatch, checks.expressions, checks.arrays,
    Arrays.agrees exprBatch checks.levels checks.arrays d⟩

/-- All 22 interpretations on a checked production batch, with every level and
array read from its stores. -/
theorem interprets_of_checked_batch (keyChecks : KeyChecks key) (checks : Checks key)
    (batch : CheckedBatch key params perm seen witness imports exports events trace)
    (slots : Function.Injective d.slot) (reads : Reads events d witness.traces block first C) :
    Interprets events d witness.traces block first C :=
  interprets_of_setting (setting_of_store (store_of_checked_batch keyChecks checks batch d)
    checks.generator checks.levels checks.helpers slots reads)

/-- The interpretations at the key of a header row. The block's entries are
those of the recovered tables, so only the class tables, the bus 349 and 351
facts and the source view remain as premises about lookups. -/
theorem interprets_of_header (keyChecks : KeyChecks key) (checks : Checks key)
    (batch : CheckedBatch key params perm seen witness imports exports events trace)
    (slots : Function.Injective d.slot)
    (header : Header.checkInventory key = true) (get : Arrays.checkGet key = true)
    {j : Nat} {r : Frame} {T : Header.Tables}
    (row : Header.Row key params witness.publicValues witness.traces events Header.hdr j r)
    (tables : Header.Recovers key params witness.publicValues witness.traces events r T)
    {names : Nat → ConLeche.Name} {isK : Nat → Bool} {sort : ConLeche.Level}
    (same : Matches d witness.traces r T names isK sort C)
    (reads : ClassReads events d witness.traces (cell r.cur 56) (cell r.cur 80) C) :
    Interprets events d witness.traces (cell r.cur 56) (cell r.cur 80) C :=
  let store := store_of_checked_batch keyChecks checks batch d
  interprets_of_checked_batch keyChecks checks batch slots
    ⟨blockReads_of_header store header get
      (helpers_of_store store checks.helpers slots (N := C.names) rfl) row tables same, reads⟩

end Batch
end VLean.K.Nested.Generator
