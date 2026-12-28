import Proof.K.Nested.Gates.Requests
import Proof.K.Nested.Recursor.Common
import Proof.K.Nested.Compare.LevelNames

/-! The certificate clauses of the scalar header row.

The header row checks the member and auxiliary counts, the length of the
parameter array, the propositional flag and, for a large block, that its
sort is never zero. These give the clauses `originals`, `nested`,
`parameters`, `nestedClass` and `largeAllowed`. The `NpRecFlag` request of
the constructor gate gives `recursiveFlag` from the meaning of this record. -/

set_option autoImplicit false
noncomputable section
namespace VLean.K.Nested.Gates
open Swirl Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open CoreSoundness (Names level)
open LevelNorm (Member need natural on eq)
open Judgment.Normal (Active)
open Judgment.Application (Store)
open Shift (readTerms)
open Substitution (levelResultCode)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {j : Nat} {r : Frame} {T : Header.Tables}

/-- A header row carries the constraints of `headerRow`. -/
theorem headerRow_active (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (row : Header.Row key params pvs traces events Header.hdr j r) :
    Active params events headerRow r := by
  obtain ⟨a, at_⟩ := row.place
  simp only [checkInventory, Bool.and_eq_true, at_.1, Option.any_some] at checked
  have content := checked.2
  simp only [Header.contains, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at content
  obtain ⟨⟨⟨_, zeros⟩, reads⟩, splits⟩ := content
  obtain ⟨out, accepted, included⟩ := at_.checked batch.evaluation
  exact ⟨row.active.live, fun mem => (row_total accepted).1 _ (zeros _ mem),
    fun mem => included _ (L.row_emit accepted (reads _ mem)),
    fun mem gate => (Range.split_of_row batch.bounds accepted included (splits _ mem) gate).2⟩

/-! ## Readings of the witness and of `NpRecFlag` -/

/-- The witness columns of the header row: the parameter array (column 139)
and the sort (column 195). -/
structure WitnessReads (d : Decoders) (traces : List (Option Trace)) (r : Frame) (w : RelaxedWitness) : Prop where
  params : ∃ names, w.params = readTerms names d traces (cell r.cur 139)
  sort : ∃ names : Names, Function.Injective names.levelParam ∧
    w.sort = level names (Levels.read traces (cell r.cur 195))

/-- A field of the constructor has a former of the block in a domain. -/
def Mentions (b : Block) (x : Constructor) : Bool := piDomainsMention (b.members.map (·.former.index)) x.type

/-- The meaning of `NpRecFlag(t, j, flag)`: some constructor from `(t, j)` on
mentions a former in a domain (`docs/nested-public/contract.md`, group C9). -/
def FlagReads (events : List Event) (b f : F) (p : PublicBlock) : Prop :=
  ∀ {t n flag}, Sent events 406 [b, f, t, n, flag] →
    (flag != 0) = ((p.original.members[t.val]?.any fun m => (m.ctors.drop n.val).any (Mentions p.original)) ||
      (p.original.members.drop (t.val + 1)).any fun m => m.ctors.any (Mentions p.original))

/-! ## The clauses -/

private theorem never_zero (names : Names) (u : Level) : (level names u).isNeverZero = Core.positive u := by
  induction u <;> simp_all [level, Core.positive, ConLeche.Level.isNeverZero]

/-- The clauses of the relaxed certificate that the header row decides. -/
structure ScalarClauses (p : PublicBlock) (w : RelaxedWitness) : Prop where
  originals : p.original.members ≠ []
  nested : p.auxiliary ≠ []
  recursiveFlag : p.original.recursive = syntacticRecursive p.original
  parameters : w.params.length = (shape p w.sort).nP
  nestedClass : (shape p w.sort).recs.any (fun rc => !(rc.tgt < (shape p w.sort).k)) = true
  largeAllowed : (shape p w.sort).large = false ∨ ConLeche.blockLargeElimAllowed (shape p w.sort) true = true

/-- A large block has a sort that is never zero. -/
theorem sort_never_zero (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (air : Levels.checkAir key = true)
    (never : Substitution.checkNever key = true)
    (row : Header.Row key params pvs traces events Header.hdr j r) (large : cell r.cur 102 = 1) :
    Core.positive (Levels.read traces (cell r.cur 195)) = true := by
  have live := headerRow_active batch checked row
  have sent := live.send (it := neverRead) (by decide)
  have on_ : cell r.cur 0 = 1 := live.live
  have sent : Sent events 216 [cell r.cur 195, 1] := by
    simpa only [emit, neverRead, total, on_, large, List.map_cons, List.map_nil, Fin.mul_one] using sent
  have read := Substitution.clNever_of_request batch air never sent
  rw [show (Substitution.namedLevel (Levels.read traces (cell r.cur 195))).isNeverZero = _ from never_zero _ _]
    at read
  cases value : Core.positive (Levels.read traces (cell r.cur 195)) with
  | true => rfl
  | false =>
    rw [value] at read
    exact absurd read (by decide)

/-- The flag `isprop` of the header is the propositional flag of the shape. -/
theorem isProp_of_header (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (levels : Compare.LevelChecks key)
    (row : Header.Row key params pvs traces events Header.hdr j r) {w : RelaxedWitness}
    (reads : WitnessReads d traces r w) (p : PublicBlock) :
    (shape p w.sort).isProp = true ↔ cell r.cur 96 = 1 := by
  have live := headerRow_active batch checked row
  obtain ⟨names, inj, sort⟩ := reads.sort
  have record_ := live.record (bus := 4) (start := 209) (width := 7) (by decide)
  have zero : Levels.read traces (cell r.cur 209) = .zero :=
    (LevelNorm.shape_of_record batch levels.air record_).zero_of_tag (live.poly (e := c 210) (by decide))
  have code := Substitution.clEq_of_request batch levels.air levels.neq levels.top levels.equiv
    (Substitution.clSimp_of_request batch levels.air levels.comb levels.simp)
    (Leq.readsClLeq batch levels.air levels.neq levels.subst1 levels.byCases levels.comb levels.simp levels.leq)
    (live.request (bus := 214) (message := [c 195, c 209, c 77]) (by decide))
  simp only [total] at code
  have test := live.test (value := k (-2) +ₑ c 77) (bit := 220) (inverse := 221) (by decide)
  have flag : cell r.cur 96 = cell r.cur 220 := live.column (rhs := c 220) (by decide)
  have same : (level names (Levels.read traces (cell r.cur 195))).isEquiv (level names .zero) =
      (Substitution.namedLevel (Levels.read traces (cell r.cur 195))).isEquiv
        (Substitution.namedLevel (Levels.read traces (cell r.cur 209))) := by
    rw [zero]
    exact Compare.isEquiv_level inj (n' := Substitution.positionalNames fun _ => .anonymous)
      (fun _ _ h => (ConLeche.Name.num.inj h).2) _ _
  have value : (shape p w.sort).isProp = (((level names (Levels.read traces (cell r.cur 195))).isEquiv
      (level names .zero)) == some true) := by
    simp only [shape, sort]
    rfl
  rw [value, same, beq_iff_eq, flag, test]
  have shift : total params r (k (-2) +ₑ c 77) = 0 ↔ cell r.cur 77 = 2 := by
    simp only [total]
    constructor <;> intro h <;> grind
  constructor
  · intro yes
    rw [ite_eq_left (shift.mpr ?_)]
    rw [yes] at code
    exact code.symm
  · intro yes
    by_cases two : total params r (k (-2) +ₑ c 77) = 0
    · exact Substitution.code_eq_two (code.trans (shift.mp two))
    · rw [ite_eq_right two] at yes
      exact absurd yes (by decide)

/-- **The scalar gate.** -/
theorem scalarClauses_of_released (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (header : Header.checkInventory key = true)
    (get : Arrays.checkGet key = true) (reader : d.readLevels = Arrays.readLevels traces)
    (air : Levels.checkAir key = true) (never : Substitution.checkNever key = true)
    (row : Header.Row key params pvs traces events Header.hdr j r)
    (tables : Header.Recovers key params pvs traces events r T) (gates : Released events r)
    (names : Nat → ConLeche.Name) (isK : Nat → Bool) {w : RelaxedWitness} (reads : WitnessReads d traces r w)
    (flags : FlagReads events (cell r.cur 56) (cell r.cur 80) (T.publicBlock d traces r names isK)) :
    ScalarClauses (T.publicBlock d traces r names isK) w := by
  have facts := Header.header_facts store row
  have members : (T.publicBlock d traces r names isK).original.members.length = (cell r.cur 99).val := by
    have sizes : T.members.length ≤ T.recs.length := by
      rw [tables.members_length, tables.recs_length, facts.numRecs]
      omega
    simp only [Header.Tables.publicBlock, List.length_zipWith]
    rw [Nat.min_eq_left sizes, tables.members_length]
  have recursors := Header.publicBlock_recursors names isK store header get reader row tables
  have live := headerRow_active store.batch checked row
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro nil
    rw [nil] at members
    exact absurd members.symm (Nat.ne_of_gt facts.members_pos)
  · intro nil
    have := congrArg List.length nil
    simp only [Header.Tables.publicBlock, List.length_map, List.length_drop, tables.members_length,
      tables.recs_length, facts.numRecs, List.length_nil] at this
    have := facts.aux_pos
    omega
  · have flag := flags gates.flag
    change (cell r.cur 186 != 0) = _
    rw [flag]
    generalize (T.publicBlock d traces r names isK).original = b
    unfold syntacticRecursive
    change _ = b.members.any fun m => m.ctors.any (Mentions b)
    generalize Mentions b = q
    cases b.members <;> simp
  · obtain ⟨names', eq⟩ := reads.params
    have view := Arrays.view (b := .expr) (id := cell r.cur 139) (len := cell r.cur 143)
      store.batch store.arrays (live.record (bus := 5) (start := 139) (width := 7) (by decide))
    have length : cell r.cur 143 = cell r.cur 121 := live.column (rhs := c 121) (by decide)
    have size := view.length
    rw [length] at size
    rw [eq]
    simpa [readTerms, Arrays.readArray, shape, Header.Tables.publicBlock] using size
  · have lt : (cell r.cur 99).val < (T.publicBlock d traces r names isK).recursors.length := by
      rw [recursors, List.length_map, tables.recs_length, facts.numRecs]
      have := facts.aux_pos
      omega
    have at_ := Recursor.shape_recs (T.publicBlock d traces r names isK) w.sort (cell r.cur 99).val
    rw [List.getElem?_eq_getElem lt, Option.map_some] at at_
    refine List.any_eq_true.mpr ⟨_, List.mem_of_getElem? at_, ?_⟩
    simp [Recursor.recordAt, Recursor.shape_k, members]
  · rcases facts.large with zero | one
    · left
      have : cell r.cur 102 = 0 := Fin.ext zero
      simp [shape, Header.Tables.publicBlock, this]
    · right
      obtain ⟨names', _, sort⟩ := reads.sort
      have positive := sort_never_zero store.batch checked air never row (Fin.ext one)
      have : (shape (T.publicBlock d traces r names isK) w.sort).resSort.isNeverZero = true := by
        change w.sort.isNeverZero = true
        rw [sort, never_zero, positive]
      simp only [ConLeche.blockLargeElimAllowed, this, Bool.true_or]

end VLean.K.Nested.Gates
