import Proof.K.Imports.Air
import Proof.L.Batch
import Proof.EndToEnd.KernelChild
import Proof.Swirl.Tables

/-! Binding of the K imports table from its counted fold and public digest. -/

set_option autoImplicit false
namespace VLean.K
open Swirl J0

/-- Each unit compression request in the evaluated event list has a transcript entry. -/
def UnitCompressLogged (log : Log) (events : List Event) : Prop :=
  ∀ (a b raw : Digest), a.length = 8 → b.length = 8 → raw.length = 8 →
    ((2, a ++ b ++ raw), (1 : F)) ∈ events →
    (⟨a, b, List.zipWith (· + ·) raw a⟩ : Call) ∈ log

private abbrev col (r : Frame) (i : Nat) := cell r.cur i
private abbrev limbs (r : Frame) (i : Nat) := L.cols r.cur i 8

private theorem eqCols {a b : Array F} {start source : Nat}
    (h : ∀ i < 8, cell a (start + i) = cell b (source + i)) :
    L.cols a start 8 = L.cols b source 8 := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simpa only [L.cols, List.getElem_map, List.getElem_range', Nat.one_mul] using
    h i (by simpa using hi)

private theorem rowBit {params : Array F} {r : Frame} {out : List Event}
    (h : row importsAir params r = some out) {i : Nat}
    (mem : .mul (.cur i) (.add importsNegOne (.cur i)) ∈ importsAir.zeros) :
    col r i = 0 ∨ col r i = 1 := by
  apply babyBear_bit
  have z := L.row_zero h mem
  change col r i * ((-1 : F) + col r i) = 0 at z
  simpa [add_comm, sub_eq_add_neg] using z

private theorem rowHeader {params : Array F} {r : Frame} {out events : List Event} {log : Log}
    (h : row importsAir params r = some out) (sub : ∀ e ∈ out, e ∈ events)
    (logged : UnitCompressLogged log events) (first : r.first = true) :
    (⟨zero, L.importsHeader (col r 34), limbs r 10⟩ : Call) ∈ log := by
  have flag : col r 37 = 1 := by
    have z := L.row_zero h (e := .mul .first (.sub (.cur 37) (.lit 1))) (by decide)
    simp only [total, first, ite_true, one_mul] at z
    grind
  have prev : limbs r 10 = limbs r 38 := by
    apply eqCols
    intro i hi
    have mem : .mul (.cur 37) (.sub (.cur (10 + i)) (.cur (38 + i))) ∈ importsAir.zeros :=
      (by decide +kernel : ∀ j < 8,
        .mul (.cur 37) (.sub (.cur (10 + j)) (.cur (38 + j))) ∈ importsAir.zeros) i hi
    have z := L.row_zero h mem
    simp only [total, flag, one_mul] at z
    grind
  have event := sub _ (L.row_emit h (i := importsStart) (by decide))
  have request : ((2, zero ++ L.importsHeader (col r 34) ++ limbs r 38), (1 : F)) ∈ events := by
    simpa only [emit, importsStart, List.map_append, List.map_replicate, List.map_cons,
      List.map_nil, (L.emit_cols _ _ _).1, total, zero, L.importsHeader, flag,
      List.cons_append, List.nil_append, List.append_assoc] using event
  have call := logged _ _ _ (by decide) (by simp [L.importsHeader]) (by simp) request
  have zipZero (xs : Digest) :
      List.zipWith (· + ·) xs (List.replicate xs.length (0 : F)) = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.replicate_succ, ih]
  have restore : List.zipWith (· + ·) (limbs r 38) zero = limbs r 38 := by
    simpa only [zero, L.cols_length] using zipZero (limbs r 38)
  rwa [restore, ← prev] at call

private theorem rowStep {params : Array F} {r : Frame} {out events : List Event} {log : Log}
    (h : row importsAir params r = some out) (sub : ∀ e ∈ out, e ∈ events)
    (logged : UnitCompressLogged log events) (live : col r 0 = 1) :
    (⟨limbs r 10, limbs r 2, limbs r 18⟩ : Call) ∈ log := by
  have acc : limbs r 18 = limbs r 26 := by
    apply eqCols
    intro i hi
    have mem : .mul (.cur 0) (.sub (.cur (18 + i)) (.cur (26 + i))) ∈ importsAir.zeros :=
      (by decide +kernel : ∀ j < 8,
        .mul (.cur 0) (.sub (.cur (18 + j)) (.cur (26 + j))) ∈ importsAir.zeros) i hi
    have z := L.row_zero h mem
    simp only [total, live, one_mul] at z
    grind
  let raw : Digest := (List.range 8).map (fun i =>
    col r (26 + i) + col r (10 + i) * (-1))
  have rawLen : raw.length = 8 := by simp [raw]
  have event := sub _ (L.row_emit h (i := importsStep) (by decide))
  have request : ((2, limbs r 10 ++ limbs r 2 ++ raw), (1 : F)) ∈ events := by
    simp only [emit, importsStep, List.map_append, (L.emit_cols _ _ _).1,
      List.map_map, Function.comp_def, total, live,
      show total params r importsNegOne = -1 from rfl] at event
    exact event
  have call := logged _ _ _ (by simp) (by simp) rawLen request
  have feed : List.zipWith (· + ·) raw (limbs r 10) = limbs r 26 := by
    apply List.ext_getElem (by simp [rawLen])
    intro i hi hj
    have bound : i < 8 := by simpa using hj
    simp only [List.getElem_zipWith, raw, L.cols, List.getElem_map, List.getElem_range,
      List.getElem_range', Nat.one_mul]
    grind
  rwa [feed, ← acc] at call

private theorem rowPad {params : Array F} {r : Frame} {out : List Event}
    (h : row importsAir params r = some out) (pad : col r 0 = 0) :
    limbs r 18 = limbs r 10 := by
  apply eqCols
  intro i hi
  have mem : .mul (.add (.lit 1) (.mul (.cur 0) importsNegOne))
      (.sub (.cur (18 + i)) (.cur (10 + i))) ∈ importsAir.zeros :=
    (by decide +kernel : ∀ j < 8,
        .mul (.add (.lit 1) (.mul (.cur 0) importsNegOne)) (.sub (.cur (18 + j)) (.cur (10 + j))) ∈ importsAir.zeros) i hi
  have z := L.row_zero h mem
  simp only [total, pad, zero_mul, add_zero, one_mul] at z
  grind

private theorem rowTransition {params : Array F} {r : Frame} {out : List Event}
    (h : row importsAir params r = some out) (last : r.last = false) :
    L.cols r.next 10 8 = limbs r 18 ∧ col r 34 = cell r.next 34 + col r 0 := by
  constructor
  · apply eqCols
    intro i hi
    have mem : .mul .transition (.sub (.next (10 + i)) (.cur (18 + i))) ∈ importsAir.zeros :=
      (by decide +kernel : ∀ j < 8,
        .mul .transition (.sub (.next (10 + j)) (.cur (18 + j))) ∈ importsAir.zeros) i hi
    have z := L.row_zero h mem
    simp only [total, last, Bool.false_eq_true, ite_false, one_mul] at z
    grind
  · have z := L.row_zero h (e := .mul .transition
      (.sub (.next 34) (.add (.cur 34) (.mul (.cur 0) importsNegOne)))) (by decide)
    simp only [total, last, Bool.false_eq_true, ite_false, one_mul,
      show total params r importsNegOne = -1 from rfl] at z
    grind

private theorem rowLast {params : Array F} {r : Frame} {out : List Event}
    (h : row importsAir params r = some out) (last : r.last = true) :
    limbs r 18 = L.cols r.pv 0 8 ∧ col r 34 = col r 0 := by
  constructor
  · apply eqCols
    intro i hi
    have mem : .mul .last (.sub (.cur (18 + i)) (.pv i)) ∈ importsAir.zeros :=
      (by decide +kernel : ∀ j < 8,
        .mul .last (.sub (.cur (18 + j)) (.pv j)) ∈ importsAir.zeros) i hi
    have z := L.row_zero h mem
    simp only [total, last, ite_true, one_mul] at z
    grind
  · have z := L.row_zero h (e := .mul .last (.sub (.cur 34) (.cur 0))) (by decide)
    simp only [total, last, ite_true, one_mul] at z
    grind

private theorem rowRequest {params : Array F} {r : Frame} {out : List Event}
    (h : row importsAir params r = some out) (live : col r 0 = 1) :
    Sent out 119 (col r 34 :: limbs r 2) ∨ Sent out 42 (col r 1 :: limbs r 2) := by
  rcases rowBit h (i := 47) (by decide) with noJudgment | judgment
  · right
    have event := L.row_emit h (i := importsVerifiedRequest) (by decide)
    simpa only [Sent, emit, importsVerifiedRequest, importsDeclaration, List.map_cons,
      (L.emit_cols _ _ _).1, total, live, noJudgment, zero_mul, add_zero] using event
  · left
    have event := L.row_emit h (i := importsJudgmentRequest) (by decide)
    simpa only [Sent, emit, importsJudgmentRequest, List.map_cons, (L.emit_cols _ _ _).1,
      total, judgment] using event

private def traceRow (rows : Trace) (i : Nat) : Array F :=
  (rows[i]?).getD #[]

private def activeFrom (rows : Trace) (start count : Nat) : List Nat :=
  (List.range' start count).filter (fun i => cell (traceRow rows i) 0 == 1)

/-- The active imports rows, in trace order, with inoperative rows skipped. -/
def importRowIndices (rows : Trace) : List Nat :=
  activeFrom rows 0 rows.size

/-- The core of a row in the K imports AIR. -/
def importRowCore (rows : Trace) (i : Nat) : Digest :=
  L.cols (traceRow rows i) 2 8

def importRowCores (rows : Trace) : List Digest :=
  (importRowIndices rows).map (importRowCore rows)

/-- Both lookup messages carry the row's core. JudgmentImport is keyed by the
remaining count, and VerifiedImport is keyed by the declaration's slot. -/
def ImportRowRequest (events : List Event) (rows : Trace) (i : Nat) : Prop :=
  Sent events 119 (cell (traceRow rows i) 34 :: importRowCore rows i) ∨
    Sent events 42 (cell (traceRow rows i) 1 :: importRowCore rows i)

structure ImportsEnumeration (log : Log) (imports : EndToEnd.Digest)
    (rows : Trace) (events : List Event) : Prop where
  fold : L.Imports log (importRowCores rows) imports.toList
  request : ∀ i ∈ importRowIndices rows, ImportRowRequest events rows i

theorem ImportsEnumeration.exact_cores {log : Log} {imports : EndToEnd.Digest}
    {rows : Trace} {events : List Event} {cores : List Digest}
    (h : ImportsEnumeration log imports rows events) (good : ¬ Bad log) :
    L.Imports log cores imports.toList ↔ cores = importRowCores rows :=
  ⟨fun fold => L.Imports.unique good fold h.fold, fun eq => eq.symm ▸ h.fold⟩

theorem ImportsEnumeration.requests_of_imports {log : Log} {imports : EndToEnd.Digest}
    {rows : Trace} {events : List Event} {cores : List Digest}
    (h : ImportsEnumeration log imports rows events) (good : ¬ Bad log)
    (fold : L.Imports log cores imports.toList) :
    ∀ core ∈ cores, ∃ i ∈ importRowIndices rows,
      importRowCore rows i = core ∧ ImportRowRequest events rows i := by
  rw [h.exact_cores good |>.mp fold]
  intro core mem
  obtain ⟨i, hi, eq⟩ := List.mem_map.mp mem
  exact ⟨i, hi, eq, h.request i hi⟩

private theorem ofNat_succ (n : Nat) : ofNat (n + 1) = ofNat n + 1 := by
  apply Fin.ext
  simp only [ofNat, Fin.val_add, Fin.val_ofNat, Fin.val_one, Nat.mod_add_mod]

private theorem traceImports {params : Array F} {imports : EndToEnd.Digest}
    {rows : Trace} {es events : List Event} {log : Log} {s : AirShape} {height : Option Nat}
    (nonempty : 0 < rows.size)
    (table : TableFacts importsAir s params imports.toArray height (some rows) es)
    (included : ∀ e ∈ es, e ∈ events) (logged : UnitCompressLogged log events) :
    ImportsEnumeration log imports rows events := by
  obtain ⟨outs, eqEvents, checks⟩ := table.rows
  let r (i : Nat) := frameAt rows imports.toArray i
  have check (i : Nat) (hi : i < rows.size) : row importsAir params (r i) = some (outs i) :=
    checks i hi
  have sub (i : Nat) (hi : i < rows.size) (e : Event) (he : e ∈ outs i) : e ∈ events := by
    apply included
    rw [eqEvents, List.mem_flatMap]
    exact ⟨i, List.mem_range.mpr hi, he⟩
  let state (i : Nat) : Digest :=
    if i < rows.size then limbs (r i) 10 else imports.toList
  let remaining (i : Nat) : F :=
    if i < rows.size then col (r i) 34 else 0
  have advance (i : Nat) (hi : i < rows.size) :
      limbs (r i) 18 = state (i + 1) ∧ remaining i = remaining (i + 1) + col (r i) 0 := by
    by_cases next : i + 1 < rows.size
    · have hlast : (r i).last = false := by
        simp only [r, frameAt_last, beq_eq_false_iff_ne]
        omega
      have hnext : (r i).next = (r (i + 1)).cur := by
        simp only [r, frameAt, Nat.mod_eq_of_lt next]
      obtain ⟨acc, rem⟩ := rowTransition (check i hi) hlast
      rw [hnext] at acc rem
      simpa only [state, remaining, next, hi, ite_true] using And.intro acc.symm rem
    · have hlast : (r i).last = true := by
        simp only [r, frameAt_last, beq_iff_eq]
        omega
      obtain ⟨acc, rem⟩ := rowLast (check i hi) hlast
      have pv : L.cols (r i).pv 0 8 = imports.toList := by
        change L.cols imports.toArray 0 8 = _
        have ha : imports.toList.toArray = imports.toArray := by cases imports; simp
        simpa [ha] using L.cols_append [] imports.toList 0 8 rfl (by simp) []
      simp only [state, remaining, next, hi, ite_false, ite_true, zero_add]
      exact ⟨acc.trans pv, rem⟩
  have suffix (n i : Nat) (endAt : i + n = rows.size) :
      Absorb log (state i) ((activeFrom rows i n).map (importRowCore rows)) imports.toList ∧
      remaining i = ofNat (activeFrom rows i n).length := by
    induction n generalizing i with
    | zero =>
      have hi : ¬ i < rows.size := by omega
      simp only [activeFrom, List.range'_zero, List.filter_nil, List.map_nil, List.length_nil,
        state, remaining, hi, ite_false]
      exact ⟨.done, rfl⟩
    | succ n ih =>
      have hi : i < rows.size := by omega
      obtain ⟨fold, count⟩ := ih (i + 1) (by omega)
      obtain ⟨acc, rem⟩ := advance i hi
      have g : col (r i) 0 = 0 ∨ col (r i) 0 = 1 :=
        rowBit (check i hi) (i := 0) (by decide)
      change cell (traceRow rows i) 0 = 0 ∨ cell (traceRow rows i) 0 = 1 at g
      rcases g with pad | live
      · have preserve := rowPad (check i hi) pad
        have start : state i = state (i + 1) :=
          (ite_eq_left hi).trans (preserve.symm.trans acc)
        have skip : activeFrom rows i (n + 1) = activeFrom rows (i + 1) n := by
          simp [activeFrom, List.range'_succ, pad]
        rw [skip, start]
        change remaining i = remaining (i + 1) + cell (traceRow rows i) 0 at rem
        exact ⟨fold, by simpa only [pad, add_zero, count] using rem⟩
      · have call := rowStep (check i hi) (sub i hi) logged live
        change (⟨limbs (r i) 10, importRowCore rows i, limbs (r i) 18⟩ : Call) ∈ log at call
        rw [acc] at call
        have start : state i = limbs (r i) 10 := ite_eq_left hi
        have take : activeFrom rows i (n + 1) = i :: activeFrom rows (i + 1) n := by
          simp [activeFrom, List.range'_succ, live]
        rw [take, start]
        change remaining i = remaining (i + 1) + cell (traceRow rows i) 0 at rem
        exact ⟨.step call fold, by simpa only [List.length_cons, ofNat_succ, live, count] using rem⟩
  obtain ⟨fold, count⟩ := suffix rows.size 0 (Nat.zero_add _)
  have header := rowHeader (check 0 nonempty) (sub 0 nonempty) logged rfl
  change remaining 0 = ofNat (importRowIndices rows).length at count
  simp only [remaining, nonempty, ite_true] at count
  rw [count] at header
  simp only [state, nonempty, ite_true] at fold
  refine ⟨.step ?_ fold, ?_⟩
  · simpa only [importRowCores, List.length_map, ofNat] using header
  · intro i hi
    have mem := List.mem_filter.mp (show i ∈ activeFrom rows 0 rows.size from hi)
    have bound : i < rows.size := by
      have := List.mem_range'.mp mem.1
      omega
    have live : cell (traceRow rows i) 0 = 1 := beq_iff_eq.mp mem.2
    exact (rowRequest (check i bound) live).imp (sub i bound _) (sub i bound _)

/-- AIR 2 of the checked K evaluation enumerates the counted fold ending in
the imports public digest. Each active row issues a unit lookup for its core. -/
theorem imports_of_evaluate {key : OracleCircuit} {params : Array F}
    {imports exports : EndToEnd.Digest} {heights : List (Option Nat)}
    {traces : List (Option Trace)} {events : List Event} {log : Log}
    (shape : key.circuit.shapes = Generated.shapes)
    (airMatches : importsAirMatches key = true)
    (checked : evaluate key.circuit params (EndToEnd.kernelPVs imports exports)
      heights traces = some events)
    (logged : UnitCompressLogged log events) :
    ∃ rows, traces[2]? = some (some rows) ∧ ImportsEnumeration log imports rows events := by
  have air := importsAir_of_matches airMatches
  have bound : 2 < traces.length := by
    have len := (evaluate_guard checked).2
    have h := (List.getElem?_eq_some_iff.mp air).1
    omega
  obtain ⟨outputs, hf, hs⟩ := evaluate_table_facts _ _ _ _ _ _ checked
  have entry : (key.circuit.airs.zip traces)[2]? = some (importsAir, traces[2]) := by
    simp [List.zip_eq_zipWith, List.getElem?_zipWith, air, List.getElem?_eq_getElem bound]
  obtain ⟨out, s, pv, ht, outAt, shapeAt, pvAt, _, facts⟩ := hs _ _ _ entry
  change key.circuit.shapes[2]? = some s at shapeAt
  have sEq : s = ⟨true, 49, [], 8, true⟩ := by
    rw [shape] at shapeAt
    exact (Option.some.inj shapeAt).symm
  have pvEq : pv = imports.toArray := (Option.some.inj pvAt).symm
  subst pv
  obtain ⟨k, hk⟩ := facts.height_of_required (by simp [sEq])
  obtain ⟨rows, hrows, size, _⟩ := facts.present k hk
  rw [hrows] at facts
  refine ⟨rows, (List.getElem?_eq_getElem bound).trans (congrArg some hrows),
    traceImports (by rw [size]; exact Nat.two_pow_pos _) facts ?_ logged⟩
  intro e he
  rw [← hf]
  exact List.mem_flatten.mpr ⟨out, List.mem_of_getElem? outAt, he⟩

/-- Extract the imports from a successful K rows check. The transcript
hypothesis is stated on the evaluator's actual local events, in trace order. -/
theorem imports_of_checked {p : Equiv.Perm EndToEnd.Block} {seen : Finset EndToEnd.Block}
    {key : OracleCircuit} {params : Array F} {w : EndToEnd.Witness} {inputs : List Event}
    {imports exports : EndToEnd.Digest} {log : Log}
    (shape : key.circuit.shapes = Generated.shapes) (airMatches : importsAirMatches key = true)
    (checked : EndToEnd.RowsChecked p seen key params w inputs)
    (pv : w.publicValues = EndToEnd.kernelPVs imports exports)
    (logged : ∀ events, evaluate key.circuit params w.publicValues w.heights w.traces =
      some events → UnitCompressLogged log events) :
    ∃ events rows, evaluate key.circuit params w.publicValues w.heights w.traces = some events ∧
      w.traces[2]? = some (some rows) ∧ ImportsEnumeration log imports rows events := by
  obtain ⟨events, evaluated, _⟩ := checked.sat
  have calls := logged events evaluated
  obtain ⟨rows, rowAt, facts⟩ := imports_of_evaluate shape airMatches (pv ▸ evaluated) calls
  exact ⟨events, rows, evaluated, rowAt, facts⟩

#print axioms importsAir_of_matches
#print axioms ImportsEnumeration.exact_cores
#print axioms ImportsEnumeration.requests_of_imports
#print axioms imports_of_evaluate
#print axioms imports_of_checked

end VLean.K
