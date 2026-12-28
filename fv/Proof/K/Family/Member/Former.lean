import Proof.K.Family.Member.Rows

/-! The former of a member of a staged block. The row opens the type at the
block's parameters, reduces the rest to a sort and compares the sort's level
with the level of the block. All judgments have rank at most `ready`, so they
are read in the context that has only the types of the block. -/

set_option autoImplicit false
namespace VLean.K.Family.Member
open Swirl Core Core.Families
open Expressions hiding childDifference
open LevelNorm (on eq need natural)
open Judgment.Normal (Active childDifference previous)
open Judgment.Stuck (array_nil)
open Tele (gated gatedSplit gatedEq no optional gated_request gated_eq optional_of_live no_eq_one)
open CoreSoundness.Locality (Kept)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {annotations : Nat → Option Nat} {Γ : Context}
  {b : Block} {m : Families.Member}

/-- The chosen syntax of the member, with the constructors `ctors`. The
domains of the row's telescope are split after the block's parameters. -/
noncomputable def layout (d : Decoders) (traces : List (Option Trace)) (r : Frame)
    (ctors : List MutualConstructorLayout) : MutualMemberLayout where
  shifted := readExpr d traces (cell r.cur 354)
  indices := Arrays.readArray d traces (cell r.cur 110)
  paramDomains := (Arrays.readArray d traces (cell r.cur 69)).take
    (Arrays.readArray d traces (cell r.cur 219)).length
  indexDomains := (Arrays.readArray d traces (cell r.cur 69)).drop
    (Arrays.readArray d traces (cell r.cur 219)).length
  terminal := readExpr d traces (cell r.cur 363)
  result := d.readLevel (cell r.cur 318)
  motiveDepth := (cell r.cur 168).val
  motiveType := readExpr d traces (cell r.cur 193)
  majorDepth := (cell r.cur 129).val
  ctors := ctors

/-- The number of leading binders that member `i` shares with the block:
the first member opens the parameters itself. -/
def sharedCount (i count : Nat) : Nat := if i = 0 then 0 else count

variable (sup : Support key params pvs heights traces events d) (live : Active params events member r)
include sup live

/-- The first member opens its telescope without shared parameters, and every
later one with the parameters of the block. -/
theorem shared_read : Arrays.readArray d traces (cell r.cur 341) =
    if (cell r.cur 89).val = 0 then [] else Arrays.readArray d traces (cell r.cur 219) := by
  have test := live.test (value := c 89) (bit := 390) (inverse := 391) (by decide)
  have same : cell r.cur 390 = cell r.cur 392 := live.column (rhs := c 392) (by decide)
  split
  · next zero =>
    have eq : cell r.cur 89 = 0 := Fin.ext zero
    replace test := test.trans (ite_eq_left eq)
    have empty := live.zero (e := (c 0 *ₑ c 392) *ₑ c 342) (by decide)
    have one : cell r.cur 0 = 1 := live.live
    simp only [total, one, ← same, test, Fin.one_mul] at empty
    exact array_nil live sup.tele.store (start := 341) (by decide) empty
  · next positive =>
    have ne : cell r.cur 89 ≠ 0 := fun eq => positive (congrArg Fin.val eq)
    replace test := test.trans (ite_eq_right ne)
    have params := gated_eq live (gate := no 392) (left := c 341) (right := c 219) (by decide)
      (no_eq_one (same.symm.trans test))
    exact congrArg _ params

theorem shared_length : (Arrays.readArray d traces (cell r.cur 341)).length =
    sharedCount (cell r.cur 89).val (Arrays.readArray d traces (cell r.cur 219)).length := by
  rw [shared_read sup live, sharedCount]
  split <;> rfl

/-- The opened telescope of the former, split after the parameters. -/
theorem former_opened
    (below : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 257).val)
    (known : ∀ A ∈ (Arrays.readArray d traces (cell r.cur 69)).drop
      (sharedCount (cell r.cur 89).val (Arrays.readArray d traces (cell r.cur 219)).length),
      Kept (Tele.Known params traces events d annotations) A) :
    Tele.Opened annotations Γ false (Arrays.readArray d traces (cell r.cur 22))
      (Arrays.readArray d traces (cell r.cur 341))
      ((Arrays.readArray d traces (cell r.cur 219)).length + 1)
      (Arrays.readArray d traces (cell r.cur 219)).length (readExpr d traces (cell r.cur 354))
      (Arrays.readArray d traces (cell r.cur 219)) (Arrays.readArray d traces (cell r.cur 110))
      ((Arrays.readArray d traces (cell r.cur 69)).take
        (Arrays.readArray d traces (cell r.cur 219)).length)
      ((Arrays.readArray d traces (cell r.cur 69)).drop
        (Arrays.readArray d traces (cell r.cur 219)).length) (readExpr d traces (cell r.cur 363)) := by
  obtain ⟨length, bound⟩ := live.arrayLength sup.tele.store (start := 219) (by decide)
  have telescope := Tele.telescope_of_request sup.tele sup.telescope (annotations := annotations)
    (live.request (bus := 76)
      (message := [c 354, c 22, c 341, k 0, k 1 +ₑ c 223, c 79, c 69, c 363, c 393]) (by decide))
    (below.mono (telescope_ready sup live))
    (fun A mem => known A (by rwa [← shared_length sup live]))
  simp only [total] at telescope
  have start : ((1 : F) + cell r.cur 223).val =
      (Arrays.readArray d traces (cell r.cur 219)).length + 1 := by
    rw [length]
    exact valAddOne bound
  rw [start, variables_read sup live] at telescope
  have split := telescope.split (count := (Arrays.readArray d traces (cell r.cur 219)).length)
    (by rw [shared_length sup live, sharedCount]; split <;> simp) (by simp)
  rw [List.take_left, List.drop_left] at split
  exact split

/-- The rest of the former's type is the result sort, up to a reduction of
rank at most `ready`. -/
theorem result_sort
    (below : Point.Below key params pvs traces events (d.reading traces) Γ
      ((cell r.cur 257).val + 1)) :
    Reduces Γ (readExpr d traces (cell r.cur 363)) (.sort (d.readLevel (cell r.cur 318))) := by
  have sort := sort_read sup live (start := 325) (by decide) (live.column (rhs := k 2) (by decide))
  have level : cell r.cur 327 = cell r.cur 318 := live.column (rhs := c 318) (by decide)
  simp only [Nat.reduceAdd, level] at sort
  rw [← sort]
  rcases optional_of_live live (difference := c 325 *ₑ k (-1) +ₑ c 363) (bit := 396) (gate := 398)
    (by decide) with ⟨zero, _⟩ | ⟨_, enabled⟩
  · have same : cell r.cur 363 = cell r.cur 325 := by simp only [total] at zero; grind
    exact .inl (congrArg _ same)
  · obtain ⟨bound, provider⟩ := sup.tele.routing.ranked (bus := 20)
      (pre := [cell r.cur 363, cell r.cur 325]) (by decide)
      (gated_request live (gate := 398) (bus := 20) (message := [c 363, c 325, c 399]) (by decide)
        enabled)
    have le : (cell r.cur 399).val ≤ (cell r.cur 257).val := le28 bound
      (live.bound (s := ⟨c 0, c 257 +ₑ c 399 *ₑ k (-1), 404, 405⟩) (by decide) live.live)
      (by simp only [total]; grind)
    exact .inr (below.red (Nat.lt_succ_of_le le) provider)

/-- The level of the former's sort is the block's, or has the same normal form. -/
theorem same_level : BlockLevel (d.readLevel (cell r.cur 318)) (d.readLevel (cell r.cur 117)) := by
  rcases optional_of_live live (difference := c 117 *ₑ k (-1) +ₑ c 318) (bit := 387) (gate := 389)
    (by decide) with ⟨zero, _⟩ | ⟨_, enabled⟩
  · have same : cell r.cur 318 = cell r.cur 117 := by simp only [total] at zero; grind
    exact .inl (congrArg _ same)
  · exact .inr ⟨_, sup.norm (gated_request live (gate := 389) (bus := 142) (message := [c 318, c 209])
      (by decide) enabled), sup.norm (gated_request live (gate := 389) (bus := 142)
      (message := [c 117, c 209]) (by decide) enabled)⟩

/-- The former premises of the family rule, in every context that interprets
the judgments of rank at most `ready`. -/
theorem former_opening (block : ReadsBlockData d traces r b) (own : ReadsMemberData d traces r b m)
    (ctors : List MutualConstructorLayout)
    (below : Point.Below key params pvs traces events (d.reading traces) Γ
      ((cell r.cur 257).val + 1))
    (known : ∀ A ∈ (Arrays.readArray d traces (cell r.cur 69)).drop
      (sharedCount (cell r.cur 89).val (Arrays.readArray d traces (cell r.cur 219)).length),
      Kept (Tele.Known params traces events d annotations) A) :
    MutualFormerOpening annotations Γ b (cell r.cur 89).val m
      (Arrays.readArray d traces (cell r.cur 219)) (d.readLevel (cell r.cur 117))
      (layout d traces r ctors) := by
  have opened := former_opened sup live (below.mono (Nat.le_succ _)) known
  exact {
    paramCount := block.numParams.symm
    indexCount := own.numIndices.symm
    paramDomainCount := opened.paramDomainCount
    shift := by
      have h := sup.shift (live.request (bus := 12) (message := [c 32, c 348, c 354]) (by decide))
      simp only [total, universes_read sup live block] at h
      rw [own.formerType]
      exact h
    telescope := by
      have h := opened.opens
      rw [shared_length sup live] at h
      exact h
    sharedIndependent := fun later => opened.independent
      (by rw [shared_length sup live, sharedCount, ite_eq_right later]) block.members.heads
    indexDomainSorts := opened.sorts rfl
    resultSort := result_sort sup live below
    sameLevel := same_level sup live }

omit sup live in
/-- The first member's former has the shape of the single-member rules. -/
theorem indexed_opening {paramList : List VLean.Expr} {blockLevel : Level} {ml : MutualMemberLayout}
    (h : MutualFormerOpening annotations Γ b 0 m paramList blockLevel ml) :
    IndexedFormerOpening annotations Γ b m paramList ml.indices ml.paramDomains ml.indexDomains
      ml.shifted ml.terminal ml.result blockLevel :=
  ⟨h.paramCount, h.indexCount, h.paramDomainCount, h.shift, h.telescope, h.indexDomainSorts,
    h.resultSort, h.sameLevel⟩

end VLean.K.Family.Member
