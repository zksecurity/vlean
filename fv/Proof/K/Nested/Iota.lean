import Proof.K.Nested.Iota.Block
import Proof.K.Derivation

/-! Interpretation of the `iota` providers in the nested public certificate.

The unit requests on the ten buses 385 to 394 of one certificate key state the
parts of con-leche's rule equations, and a unit `NpIotaAll` request at the end
of the recursors gives the certificate's `iota` clause. The entries of the
key are read through the header tables and the view family. `Inputs` lists
the premises on them; none of them states a rule equation. -/

set_option autoImplicit false
namespace VLean.K.Nested.Iota
open Swirl Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open CoreSoundness (Names)
open Compare (Setting UnitRequest)
open Shift (readTerm readTerms)
open Header (Row Recovers)
open Admission.Reserved (History annotations)

/-- The layouts of the shared providers used by the family, beyond those of
`Compare.checkHelpers`. -/
def checkHelpers (key : OracleCircuit) : Bool :=
  Close.checkMap key && Judgment.Stuck.checkConcat key && Arrays.checkGet key && Shift.checkOne key &&
    Lift.checkLift key && Lift.checkInstLift key && Close.checkDrop key && Close.checkAbs key &&
    Close.checkPre key && Lift.checkRange key && Apps.checkRep key && Apps.checkErase key &&
    Levels.checkAir key && Nested.Levels.checkLConcat key && Substitution.checkSubst key &&
    Substitution.checkSubstArray key && Substitution.checkExpr key && Spine.checkInventory key &&
    Tele.checkStrip key && Tele.checkPiAll key && Tele.checkBvarSeq key && Tele.checkDrop key &&
    Substitution.checkEquivList key && Substitution.checkLvlEq key && checkLevelParams key

theorem helperChecks_of_test {key : OracleCircuit} (test : checkHelpers key = true) : HelperChecks key := by
  simp only [checkHelpers, Bool.and_eq_true, and_assoc] at test
  obtain ⟨map, concat, get, inst1, lift, instLift, drop, abs, pre, range, repF, erase, levels, levelConcat,
    lsubst, lsubstArray, linst, spine, strip, piAll, bvarSeq, dropL, equivList, lvlEq, levelParams⟩ := test
  exact ⟨⟨map, concat, get, inst1, lift, instLift, drop, abs, pre, range, repF, erase, levels, levelConcat,
    lsubst, lsubstArray, linst⟩, spine, strip, piAll, bvarSeq, dropL, equivList, lvlEq, levelParams⟩

/-- The conclusions of the ten buses at one certificate key. -/
structure Reads (events : List Event) (d : Decoders) (traces : List (Option Trace)) (names : Names)
    (b first : F) (sh : ConLeche.BlockShape) (find : ConLeche.Name → Option ConLeche.ConstantInfo)
    (annotations : Nat → Option Nat) : Prop where
  fire : ∀ {r nested lvls pins : F}, UnitRequest events 385 [b, first, r, nested, lvls, pins] →
    FireMeaning names d traces sh r nested lvls pins
  frame : ∀ {r pre doms body u : F}, UnitRequest events 386 [b, first, r, pre, doms, body, u] →
    FrameMeaning names d traces sh r pre doms body u
  minors : ∀ {r mot q acc : F}, UnitRequest events 387 [b, first, r, mot, q, acc] →
    MinorsMeaning names d traces sh r mot q acc
  partsOf : ∀ {r i fd idx us ps : F}, UnitRequest events 388 [b, first, r, i, fd, idx, us, ps] →
    PartsOfMeaning names d traces sh r i fd idx us ps
  partsAt : ∀ {r i fd idx us ps : F}, UnitRequest events 389 [b, first, r, i, fd, idx, us, ps] →
    PartsAtMeaning names d traces sh find r i fd idx us ps
  lvlEqL : ∀ {as bs j : F}, UnitRequest events 390 [b, first, as, bs, j] →
    FromAt (fun x y => x.lvlEq y = true) (readTerms names d traces as) (readTerms names d traces bs) j.val
  annEq : ∀ {h s t : F}, UnitRequest events 391 [b, first, h, s, t] →
    AnnotationEqAt annotations (readTerm names d traces s) (readTerm names d traces t)
  annL : ∀ {as bs j : F}, UnitRequest events 392 [b, first, as, bs, j] →
    FromAt (AnnotationEqAt annotations) (readTerms names d traces as) (readTerms names d traces bs) j.val
  rule : ∀ {r i : F}, UnitRequest events 393 [b, first, r, i] → RuleMeaning sh find annotations r.val i.val
  all : ∀ {r i : F}, UnitRequest events 394 [b, first, r, i] → BeforeMeaning sh find annotations r.val i.val

theorem reads_of_setting {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {d : Decoders}
    {large : Bool} {b first : F} {sh : ConLeche.BlockShape} {pre : Nat}
    {find : ConLeche.Name → Option ConLeche.ConstantInfo} {roles : Nat → Option Nat}
    (set : Setting key params pvs heights traces events d)
    (checked : checkInventory key = true) (helpers : HelperChecks key)
    (block : BlockReads events d traces (Tables.blockNames large) b first sh pre large.toNat find roles) :
    Reads events d traces (Tables.blockNames large) b first sh find roles :=
  have named := named_block large
  have look := lookups_of_setting set helpers named
  have own := blockNames_own large
  { fire := npFire_of_request set checked look block
    frame := npIotaFrame_of_request set checked look block
    minors := npMinors_of_request set checked look block
    partsOf := npPartsOf_of_request set checked look block
    partsAt := npPartsAt_of_request set checked look named own block
    lvlEqL := npLvlEqL_of_request set checked look
    annEq := npAnnEq_of_request set checked look named block
    annL := npAnnL_of_request set checked look named block
    rule := npIota_of_request set checked look named own block
    all := npIotaAll_of_request set checked look named own block }

variable {key : OracleCircuit} {params : Array F} {events : List Event} {d : Decoders}
  {perm : Equiv.Perm EndToEnd.Block} {seen : Finset EndToEnd.Block}
  {witness : EndToEnd.Witness} {imports exports : EndToEnd.Digest} {trace : Trace}
  {before : Context} {groups : List SourceGroup} {src : Sources before groups} {w : RelaxedWitness}
  {roots : J0.Digest → SourceGroup} {ctors : Nat → List Constant} {names : History}
  {j : Nat} {r : Frame} {T : Header.Tables}

/-- All ten interpretations on a checked production batch, at the key of a
header row and for the public block of its tables. -/
theorem reads_of_checked_batch
    (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params perm seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true) (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (shared : Compare.checkHelpers key = true)
    (helpers : checkHelpers key = true) (header : Header.checkInventory key = true)
    (checked : checkInventory key = true)
    (row : Row key params witness.publicValues witness.traces events Header.hdr j r)
    (tables : Recovers key params witness.publicValues witness.traces events r T)
    (labels : Nat → ConLeche.Name) (isK : Nat → Bool)
    (gtys : w.gtys = T.recs.map fun x => encode
      (recursorFormals (T.publicBlock (Arrays.withLevels d witness.traces) witness.traces r labels isK).original)
      (readExpr (Arrays.withLevels d witness.traces) witness.traces x.gty))
    (inputs : Inputs key params witness.publicValues witness.traces events (Arrays.withLevels d witness.traces)
      (cell r.cur 56) (cell r.cur 80) src
      (T.publicBlock (Arrays.withLevels d witness.traces) witness.traces r labels isK) w roots ctors names)
    (s : ConLeche.Level) (projections : List ConLeche.ProjTable) :
    Reads events (Arrays.withLevels d witness.traces) witness.traces
      (Tables.blockNames
        (T.publicBlock (Arrays.withLevels d witness.traces) witness.traces r labels isK).original.large)
      (cell r.cur 56) (cell r.cur 80)
      (shape (T.publicBlock (Arrays.withLevels d witness.traces) witness.traces r labels isK) s)
      (installed src (T.publicBlock (Arrays.withLevels d witness.traces) witness.traces r labels isK) s
        projections).find? (annotations names) :=
  have checks := Compare.helperChecks_of_test shared
  have records := batch.expressionBatch keyChecks stores
  have set : Setting key params witness.publicValues witness.heights witness.traces events
      (Arrays.withLevels d witness.traces) :=
    ⟨⟨records, expressions, arrays, Arrays.agrees records checks.levels.air arrays d⟩, checks, rfl, rfl⟩
  reads_of_setting set checked (helperChecks_of_test helpers)
    (blockReads_of_header set.store header checks.get rfl row tables labels isK gtys inputs s projections)

/-- The certificate's `iota` clause, from a unit `NpIotaAll` request at the
number of recursors which the header row states. -/
theorem certificateIota_of_checked_batch
    (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params perm seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true) (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (shared : Compare.checkHelpers key = true)
    (helpers : checkHelpers key = true) (header : Header.checkInventory key = true)
    (checked : checkInventory key = true)
    (row : Row key params witness.publicValues witness.traces events Header.hdr j r)
    (tables : Recovers key params witness.publicValues witness.traces events r T)
    (labels : Nat → ConLeche.Name) (isK : Nat → Bool) {p : PublicBlock}
    (public_ : p = T.publicBlock (Arrays.withLevels d witness.traces) witness.traces r labels isK)
    (gtys : w.gtys = T.recs.map fun x => encode (recursorFormals p.original)
      (readExpr (Arrays.withLevels d witness.traces) witness.traces x.gty))
    (inputs : Inputs key params witness.publicValues witness.traces events (Arrays.withLevels d witness.traces)
      (cell r.cur 56) (cell r.cur 80) src p w roots ctors names)
    (sent : UnitRequest events 394 [cell r.cur 56, cell r.cur 80, cell r.cur 124, 0]) :
    ∀ rc ∈ (shape p w.sort).recs, ∀ (i : Nat) rl, rc.rules[i]? = some rl →
      RulePartsAt (annotations names)
        ((src.environment.pushDelta (ConLeche.blockConstants (shape p w.sort)) w.tables).find?)
        rc.cvR rc.mI rc.rP i { rl with fire := ConLeche.recFire (shape p w.sort) rc } := by
  subst public_
  have reads := reads_of_checked_batch keyChecks batch stores expressions arrays shared helpers header checked
    row tables labels isK gtys inputs w.sort w.tables
  have checks := Compare.helperChecks_of_test shared
  have records := batch.expressionBatch keyChecks stores
  have entries := Header.publicBlock_recursors labels isK
    ⟨records, expressions, arrays, Arrays.agrees records checks.levels.air arrays d⟩ header checks.get rfl
    row tables
  have count : (shape (T.publicBlock (Arrays.withLevels d witness.traces) witness.traces r labels isK)
      w.sort).recs.length = (cell r.cur 124).val := by
    rw [← tables.recs_length]
    simpa [shape] using congrArg List.length entries
  refine iota_of_before ?_
  rw [count]
  exact reads.all sent

private theorem readExpr_empty (d : Decoders) (id : F) : readExpr d [] id = .bvar 0 := by
  rw [readExpr]
  have none : rowAt [] id = none := by
    unfold rowAt
    rw [dite_eq_right]
    rintro ⟨a, trace, j, arity, fields, found, _⟩
    have := found.traceAt
    simp at this
  rw [none]

/-- The clauses of `BlockReads` hold together on one request of each of their
buses, for a block with one recursor and one rule. -/
theorem blockReads_satisfiable (d : Decoders) :
    ∃ (events : List Event) (sh : ConLeche.BlockShape) (find : ConLeche.Name → Option ConLeche.ConstantInfo)
      (roles : Nat → Option Nat),
      BlockReads events d [] (Tables.blockNames false) 2 3 sh 2 0 find roles ∧
      (∀ bus ∈ [222, 228, 229, 245, 247], ∃ message, UnitRequest events bus message) ∧
      ∃ rc ∈ sh.recs, rc.rules ≠ [] := by
  let rl : ConLeche.RecRule := ⟨indexNames.constant (d.slot 5), 0, .plain, .bvar 0⟩
  let rc : ConLeche.RecShape :=
    { cvR := ⟨indexNames.constant (d.slot 6), [], .bvar 0⟩, rP := 2, mI := 2, tgt := 0, rules := [rl], isK := false }
  let sh : ConLeche.BlockShape :=
    { members := [], recs := [rc], nP := 0, elim := .anonymous, resSort := .zero, large := false, isProp := false }
  refine ⟨[((222, [2,3,0,0,0,0,0,1,0,0,0,0,1,0,2,0,0,0]), 1), ((228, [2,3,0,6,0,0,1,4,0,4]), 1),
      ((229, [2,3,0,0,5,0,4,4]), 1), ((245, [2,3,5,0,4,0,0]), 1), ((247, [2,3,7,1]), 1)], sh,
    fun _ => some (.ctorInfo ⟨indexNames.constant (d.slot 5), [], .bvar 0⟩ 0 0 .anonymous), fun _ => some 1,
    ?_, ?_, rc, by simp [sh], by simp [rc]⟩
  · constructor
    · intro q nu np l nm nr na ns nc nmin nrt nt rp sort isProp rec sent
      simp [UnitRequest] at sent
      obtain ⟨-, -, -, rfl, rfl, -, -, -, -, -, -, -, rfl, -⟩ := sent
      exact ⟨rfl, rfl, rfl⟩
    · intro i slot ni tgt nr type cls gty sent
      simp [UnitRequest] at sent
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := sent
      refine ⟨rc, rfl, rfl, rfl, rfl, rfl, ?_⟩
      rw [readTerm, readExpr_empty]
      rfl
    · intro i n ctor nf rhs gen sent
      simp [UnitRequest] at sent
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := sent
      exact ⟨rc, rl, rfl, rfl, rfl, rfl⟩
    · intro slot arity type np nf sent
      simp [UnitRequest] at sent
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := sent
      exact ⟨_, _, rfl, rfl, by rw [readExpr_empty]; rfl, by rw [readExpr_empty]; exact Nat.le_refl _⟩
    · intro slot arity sent
      simp [UnitRequest] at sent
      obtain ⟨rfl, rfl⟩ := sent
      rfl
  · intro bus mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, .head _⟩
    · exact ⟨_, .tail _ (.head _)⟩
    · exact ⟨_, .tail _ (.tail _ (.head _))⟩
    · exact ⟨_, .tail _ (.tail _ (.tail _ (.head _)))⟩
    · exact ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.head _))))⟩

end VLean.K.Nested.Iota
