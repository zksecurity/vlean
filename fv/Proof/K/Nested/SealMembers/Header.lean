import Proof.K.Nested.SealMembers.Reads
import Proof.K.Nested.Header
import Proof.K.Nested.Classes.Reads

/-! The entry readings of the member and constructor checks, derived from the
header rows of the same batch.

`np-header-hdr` requests the two parameter lists `[param 0, …]` and
`[param L, …]` on bus 48 (`LevelParams`) and compares the result sort with
zero on bus 214 (`ClEq`). These requests are listed here, next to those of
`Header.hdr`. The two rules of bus 48 are read in full. With the instantiated
types of the member and constructor rows (bus 174) they give every field of
`EntryReads` for the public block of the recovered tables. -/

set_option autoImplicit false
namespace VLean.K.Nested.SealMembers
open Swirl Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request record tagTests)
open LevelNorm (on eq need natural)
open CoreSoundness (Names term level)
open Shift (readTerm readTerms)
open Typing (levelNames Request)
open Header (Row Recovers Tables)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-! ### LevelParams -/

/-- `lparams-nil`: the array 15 is empty, `start` 12. -/
def levelParamsNil : LevelNorm.Member :=
  member 220 2 98 48 [c 15, c 12] [on 2 (c 16)] [levelArray 2 15] (naturals 2 [12])

/-- `lparams-snoc`: the array 28 extends 12 by the level 21, `start` 18. -/
def levelParamsSnoc : LevelNorm.Member :=
  member 220 3 99 48 [c 28, c 18]
    [eq 3 29 (k 1), eq 3 30 (c 12), eq 3 31 (c 21), eq 3 22 (k 1), eq 3 23 ((k (-1) +ₑ c 18) +ₑ c 32)]
    [levelArray 3 12, levelRecord 3 21, levelArray 3 28, need 3 48 [c 12, c 18]] (naturals 3 [18])

def levelParamsMembers : List LevelNorm.Member := [levelParamsNil, levelParamsSnoc]

def checkLevelParams (key : OracleCircuit) : Bool :=
  Judgment.Normal.checkBus key 48 levelParamsMembers

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

private theorem array_view {m : LevelNorm.Member} {r : Frame} (live : Active params events m r)
    (batch : Batch key params pvs heights traces events) (arrays : Arrays.checkInventory key = true)
    {start : Nat} (mem : levelArray m.selector start ∈ m.reads) :
    Arrays.View .level traces (cell r.cur start) (cell r.cur (start + 1))
      (cell r.cur (start + 2)) (cell r.cur (start + 3)) (cell r.cur (start + 4)) :=
  Arrays.view (b := .level) batch arrays (live.record (bus := 6) (start := start) (width := 6) mem)

/-- `LevelParams(us, start)`: `us` lists consecutive parameters from `start`. -/
theorem levelParams_of_request (batch : Batch key params pvs heights traces events)
    (arrays : Arrays.checkInventory key = true) (levels : Levels.checkAir key = true)
    (checked : checkLevelParams key = true) {us start : F} (sent : Request events 48 [us, start]) :
    Arrays.readLevels traces us = universes (Arrays.readLevels traces us).length start.val := by
  induction size : (Arrays.readLevels traces us).length using Nat.strong_induction_on generalizing us with
  | ind _ ih =>
    obtain ⟨m, among, row, live, message⟩ := provider_of_request batch checked (by decide) sent
    simp only [levelParamsMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _] = _ at message
      simp only [total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
      subst size
    · rw [Nested.Levels.readLevels_nil (array_view live batch arrays (start := 15) (by decide))
        (live.poly (e := c 16) (by decide))]
      rfl
    · have view := array_view live batch arrays (start := 28) (by decide)
      have snoc := (Nested.Levels.readLevels_snoc view (live.column (rhs := k 1) (by decide))).2
      rw [show cell row.cur (28 + 2) = cell row.cur 12 from live.column (rhs := c 12) (by decide),
        show cell row.cur (28 + 3) = cell row.cur 21 from live.column (rhs := c 21) (by decide)] at snoc
      have length : (Arrays.readLevels traces (cell row.cur 28)).length = (cell row.cur 32).val := by
        simpa [Arrays.readLevels] using view.length
      have bound : (cell row.cur 32).val < 2 ^ 28 := view.bound
      have startBound := live.natBound (col := 18) (by decide)
      have grown : (Arrays.readLevels traces (cell row.cur 28)).length =
          (Arrays.readLevels traces (cell row.cur 12)).length + 1 := by simp [snoc]
      have prior := ih _ (by rw [grown]; exact Nat.lt_succ_self _)
        (live.request (bus := 48) (message := [c 12, c 18]) (by decide)) rfl
      have entry := (LevelMax.record batch levels
        (live.record (bus := 4) (start := 21) (width := 7) (by decide))).shape.isParam
          (live.column (rhs := k 1) (by decide))
      have index : (cell row.cur 23).val =
          (cell row.cur 18).val + (Arrays.readLevels traces (cell row.cur 12)).length := by
        have field : cell row.cur 23 = -1 + cell row.cur 18 + cell row.cur 32 :=
          live.column (rhs := (k (-1) +ₑ c 18) +ₑ c 32) (by decide)
        have back : cell row.cur 23 + 1 = cell row.cur 18 + cell row.cur 32 := by rw [field]; grind
        have sum := congrArg Fin.val back
        rw [Recursor.val_add_small startBound bound, ← length, grown, Fin.val_add] at sum
        change ((cell row.cur 23).val + 1) % 2013265921 = _ at sum
        have := (cell row.cur 23).isLt
        omega
      simp only [total] at prior
      rw [grown, snoc]
      conv_lhs => rw [prior, entry, index]
      simp [universes, List.range_succ]

/-! ### The header row -/

/-- `Header.hdr` with the requests that fix the parameter lists and the flag
`isProp`: `idLv` 90, `shLv` 189, the sort 195 and the level zero 209. -/
def hdrLevels : LevelNorm.Member :=
  { Header.hdr with
    zeros := [eq 0 94 (c 136), eq 0 193 (c 136), on 0 (c 210), eq 0 96 (c 220)] ++
      tagTests 0 (k (-2) +ₑ c 77) 220 221
    reads := [levelArray 0 90, levelArray 0 189, levelRecord 0 209, need 0 48 [c 90, k 0],
      need 0 48 [c 189, c 102], need 0 214 [c 195, c 209, c 77]] }

/-- The inventories read here beyond those of the typing family. -/
structure HeaderChecks (key : OracleCircuit) : Prop where
  header : Header.checkInventory key = true
  levels : ((key.circuit.airs[242]?).any (Header.contains hdrLevels)) = true
  params : checkLevelParams key = true

variable {r : Frame} {j : Nat} {T : Tables}

theorem hdrLevels_active (batch : Batch key params pvs heights traces events)
    (checked : ((key.circuit.airs[242]?).any (Header.contains hdrLevels)) = true)
    (h : Row key params pvs traces events Header.hdr j r) : Active params events hdrLevels r := by
  obtain ⟨a, at_⟩ := h.place
  rw [at_.1, Option.any_some] at checked
  simp only [Header.contains, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at checked
  obtain ⟨⟨⟨_, zeros⟩, reads⟩, splits⟩ := checked
  obtain ⟨out, accepted, included⟩ := at_.checked batch.evaluation
  exact ⟨h.active.live, fun mem => (row_total accepted).1 _ (zeros _ mem),
    fun mem => included _ (L.row_emit accepted (reads _ mem)),
    fun mem gate => (Range.split_of_row batch.bounds accepted included (splits _ mem) gate).2⟩

/-- The parameter lists of the header. -/
theorem header_levels (batch : Batch key params pvs heights traces events)
    (arrays : Arrays.checkInventory key = true) (levels : Levels.checkAir key = true)
    (checks : HeaderChecks key) (h : Row key params pvs traces events Header.hdr j r) :
    Arrays.readLevels traces (cell r.cur 90) = universes (cell r.cur 136).val 0 ∧
      Arrays.readLevels traces (cell r.cur 189) = universes (cell r.cur 136).val (cell r.cur 102).val := by
  have live := hdrLevels_active batch checks.levels h
  have size {start : Nat} (mem : levelArray 0 start ∈ hdrLevels.reads)
      (count : cell r.cur (start + 4) = cell r.cur 136) :
      (Arrays.readLevels traces (cell r.cur start)).length = (cell r.cur 136).val := by
    simpa [Arrays.readLevels, count] using (array_view live batch arrays (start := start) mem).length
  have plain := levelParams_of_request batch arrays levels checks.params
    (live.request (bus := 48) (message := [c 90, k 0]) (by decide))
  have shifted := levelParams_of_request batch arrays levels checks.params
    (live.request (bus := 48) (message := [c 189, c 102]) (by decide))
  simp only [total] at plain shifted
  rw [size (by decide) (live.column (rhs := c 136) (by decide))] at plain shifted
  exact ⟨plain, shifted⟩

/-- The flag of the header tells whether the result sort is zero. -/
theorem header_isProp (batch : Batch key params pvs heights traces events)
    (levels : Compare.LevelChecks key) (checks : HeaderChecks key) (large : Bool)
    (h : Row key params pvs traces events Header.hdr j r) :
    cell r.cur 96 = Occur.bit (ConLeche.Level.isEquiv
      (level (levelNames large) (Levels.read traces (cell r.cur 195))) .zero == some true) := by
  have live := hdrLevels_active batch checks.levels h
  have code := Substitution.clEq_of_request batch levels.air levels.neq levels.top levels.equiv
    (Substitution.clSimp_of_request batch levels.air levels.comb levels.simp)
    (Leq.readsClLeq batch levels.air levels.neq levels.subst1 levels.byCases levels.comb levels.simp
      levels.leq) (live.request (bus := 214) (message := [c 195, c 209, c 77]) (by decide))
  have zero := (LevelMax.record batch levels.air
    (live.record (bus := 4) (start := 209) (width := 7) (by decide))).shape.isZero
      (live.poly (e := c 210) (by decide))
  have test := live.test (value := k (-2) +ₑ c 77) (bit := 220) (inverse := 221) (by decide)
  simp only [total] at code
  rw [Compare.isEquiv_level (n' := levelNames large) (fun _ _ h => (ConLeche.Name.num.inj h).2)
    (Compare.bundleNames_injective large), zero] at code
  rw [show cell r.cur 96 = cell r.cur 220 from live.column (rhs := c 220) (by decide), test]
  change ConLeche.Level.isEquiv _ .zero |> Substitution.levelResultCode |> (· = cell r.cur 77) at code
  by_cases two : total params r (k (-2) +ₑ c 77) = 0
  · rw [ite_eq_left two, Substitution.code_eq_two (code.trans (LevelMax.eq_of_shift two))]
    rfl
  · rw [ite_eq_right two]
    generalize ConLeche.Level.isEquiv _ .zero = result at code ⊢
    rcases result with _ | _ | _
    · rfl
    · rfl
    · exact (two (by simp only [total]; rw [← code]; decide)).elim

/-! ### The entries -/

/-- **The entry readings from the header rows.** At the public block of the
recovered tables, a witness with the sort and the parameters of the header has
every reading of `EntryReads`. -/
theorem entryReads_of_header (set : Compare.Setting key params pvs heights traces events d)
    (typing : Typing.Checks key) (checks : HeaderChecks key)
    (h : Row key params pvs traces events Header.hdr j r)
    (tables : Recovers key params pvs traces events r T) (names : Nat → ConLeche.Name) (isK : Nat → Bool)
    {w : RelaxedWitness}
    (sort : w.sort = level (levelNames (T.publicBlock d traces r names isK).original.large)
      (d.readLevel (cell r.cur 195)))
    (parameters : w.params = readTerms (levelNames (T.publicBlock d traces r names isK).original.large)
      d traces (cell r.cur 139)) :
    EntryReads events d traces (cell r.cur 56) (cell r.cur 80) (T.publicBlock d traces r names isK) w := by
  have store := set.store
  have batch := store.batch
  have get := typing.inference.get
  have facts := Header.header_facts store h
  have large : (T.publicBlock d traces r names isK).original.large.toNat = (cell r.cur 102).val := by
    rcases facts.large with z | one
    · have : cell r.cur 102 = 0 := Fin.ext z
      simp [Header.Tables.publicBlock, this]
    · have : cell r.cur 102 = 1 := Fin.ext one
      simp only [Header.Tables.publicBlock, this]
      decide
  have size : T.members.length ≤ T.recs.length := by
    rw [tables.members_length, tables.recs_length, facts.numRecs]
    omega
  have membersLength : (T.publicBlock d traces r names isK).original.members.length = (cell r.cur 99).val := by
    simp only [Header.Tables.publicBlock, List.length_zipWith, ← tables.members_length]
    exact Nat.min_eq_left size
  obtain ⟨plain, shifted⟩ := header_levels batch store.arrays typing.inference.levels checks h
  -- The shifted types are instantiations at `shLv`.
  have instantiated {ty tyR : F} (sent : Request events 174 [ty, cell r.cur 189, tyR]) :
      readExpr d traces tyR = Substitution.substExpr (Substitution.positionalLookup
        (universes (cell r.cur 136).val (T.publicBlock d traces r names isK).original.large.toNat))
        (readExpr d traces ty) := by
    have same := Typing.withLevels_eq set.readLevel set.readLevels
    have read := Substitution.npLInst_of_request (d := d) (same.symm ▸ store) typing.inference.levels
      get typing.inference.levelConcat typing.inference.levelSubst typing.inference.levelArray
      typing.inference.levelExpr sent
    change readExpr (Arrays.withLevels d traces) traces tyR =
      Substitution.substExpr _ (readExpr (Arrays.withLevels d traces) traces ty) at read
    rw [same, shifted, ← large] at read
    exact read
  constructor
  · intro q nu np l nm nr na ns nc nmin nrt nt rp sort' isProp rec sent
    have read := Header.header_read batch checks.header h sent rfl
    simp only [Header.hdr, Header.member, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at read
    obtain ⟨-, -, -, -, -, -, rfl, -, -, -, -, -, -, -, rfl, rfl, rfl, rfl⟩ := read
    refine ⟨membersLength, Header.publicBlock_recPrefix names isK store checks.header get set.readLevels h tables,
      sort, ?_, rfl⟩
    rw [header_isProp batch typing.comparison.levels checks _ h, ← set.readLevel, ← sort]
    rfl
  · intro ps holes tHoles phs chs idLv shLv recLv elim names' recs apps sent
    have read := Header.header_arrays_read batch checks.header h sent rfl
    simp only [Header.hdrArrays, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at read
    obtain ⟨-, -, rfl, -, -, -, -, rfl, rfl, -⟩ := read
    rw [set.readLevels, large]
    exact ⟨parameters, plain, shifted⟩
  · apply Classes.BlockArray.slots
    apply List.ext_getElem?
    intro t
    rcases Nat.lt_or_ge t T.members.length with inside | outside
    · have at_ := List.getElem?_eq_getElem inside
      have entry := List.getElem?_eq_getElem (Nat.lt_of_lt_of_le inside size)
      rw [(Header.member_facts store checks.header get set.readLevels h tables at_).former]
      simp [Header.Tables.publicBlock, List.getElem?_zipWith, at_, entry, Header.memberOf, Header.constantOf]
    · rw [List.getElem?_eq_none (by rw [facts.block_length, ← tables.members_length]; exact outside),
        List.getElem?_eq_none (by rw [List.length_map, membersLength, ← tables.members_length]; exact outside)]
  · intro t slot ni nc ty tyR sent
    obtain ⟨x, at_, _, _, _, rfl, rfl⟩ := tables.member_read batch checks.header h sent
    exact instantiated (Header.member_facts store checks.header get set.readLevels h tables at_).instantiated
  · intro t n slot nf ty tyR sent
    obtain ⟨x, y, at_, ctorAt, _, _, rfl, rfl⟩ := tables.ctor_read batch checks.header h sent
    exact instantiated (Header.ctor_facts batch checks.header h tables at_ ctorAt).instantiated
  · intro t slot ni tgt nr ty cls gty m sent hit
    obtain ⟨x, at_, _, _, _, _, rfl, _⟩ := tables.rec_read batch checks.header h sent
    simp only [Header.Tables.publicBlock, List.getElem?_zipWith, at_] at hit
    cases memberAt : T.members[t.val]? with
    | none => simp [memberAt] at hit
    | some x' =>
      simp only [memberAt, Option.some.injEq] at hit
      subst hit
      rfl

end VLean.K.Nested.SealMembers
