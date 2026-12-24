import Proof.K.Nested.Normal.Head

/-! Unit requests of NpInert, NpRigid and NpHN.

A row fixes the shape of the stored term: a constructor of its record, or
its spine with a free-variable or a constant head whose slot the stage
table classifies. The preimage guard of the row bounds the universe
indices of the stored term, which gives the raw term of the bundle. -/

set_option autoImplicit false
namespace VLean.K.Nested.Normal
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request const_read add_val)
open CoreSoundness (Names term)
open LevelNorm (Member on eq need natural)
open Shift (readTerm)
open Occur (bit kind_of_live)
open scoped Occur
open VLean.Core.Families.Nested.PublicCheck

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

theorem bit_val (b : Bool) : (bit b).val = b.toNat := by cases b <;> rfl

/-- The preimage guard of an active row: with the header of the block, the
range read bounds the stored universe indices by the block's own range at
`ps = 0` and by the recursors' range at `ps = 1`. -/
theorem guard_of_live {m : Member} {r : Frame} (live : Active params events m r)
    {block first p e lo nu : Nat} {large : Bool}
    (zeros : ∀ z ∈ guardZeros m.selector p lo, z ∈ m.zeros)
    (hdr : header m.selector block first p ∈ m.reads)
    (lp : guardRead m.selector e p lo ∈ m.reads)
    (bound : natural m.selector (p+33) ∈ m.splits)
    (headers : HeaderReads events (cell r.cur block) (cell r.cur first) nu large)
    (ranges : RangeReads d traces events) :
    Guarded nu large (cell r.cur (p+36)) (readExpr d traces (cell r.cur e)) := by
  have sent := live.request (bus := 222) hdr
  simp only [List.map_cons, List.map_nil, total] at sent
  obtain ⟨count, elim⟩ := headers sent
  have range := ranges (live.request (bus := 190) lp)
  simp only [total] at range
  have high : (cell r.cur (p+6) + cell r.cur (p+33)).val = nu + large.toNat := by
    rw [add_val (by rw [elim, bit_val]; cases large <;> decide) (live.natBound bound), elim,
      bit_val, count]
    omega
  rw [high] at range
  have isBit := live.poly (e := c (p+36) *ₑ (k (-1) +ₑ c (p+36)))
    (zeros _ (by simp [guardZeros]))
  have low := live.poly (e := (k 1 +ₑ c (p+36) *ₑ k (-1)) *ₑ c (p+6) -ₑ c lo)
    (zeros _ (by simp [guardZeros]))
  simp only [total] at isBit low
  rcases (babyBear_mul_eq_zero _ _).mp isBit with zero | one
  · have eq : cell r.cur lo = bit large := by rw [zero, elim] at low; grind
    exact ⟨_, Or.inl ⟨zero, by rw [eq, bit_val]⟩, range⟩
  · have ps : cell r.cur (p+36) = 1 := by grind
    have eq : cell r.cur lo = 0 := by rw [ps] at low; grind
    exact ⟨_, Or.inr ⟨by rw [ps]; decide, by rw [eq]; rfl⟩, range⟩

section Rows
variable {block first : F} {nu : Nat} {large : Bool} {stage : Nat → Core.Families.Context}
  {names : Names}

/-- A unit NpInert request: the reading of the stored term is the encoding
of a raw term that is inert at the stage. -/
theorem npInert_of_request (store : Store key params pvs heights traces events d)
    (checked : checkInert key = true) (spines : Spine.ReadsSpine d traces events)
    (ranges : RangeReads d traces events) (headers : HeaderReads events block first nu large)
    (stages : StageReads d events block first stage) (rep : Represents names nu large)
    {s ps e : F} (sent : ((256, [block, first, s, ps, e]), (1 : F)) ∈ events) :
    RawInert (stage s.val) (formalsAt nu large ps) (readTerm names d traces e) := by
  obtain ⟨m, among, r, live, message⟩ :=
    provider_of_request store.batch checked (by decide : 256 ≠ 2) sent
  simp only [inertMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [shapeRow, inertPi, fvarRow, constRow, guarded, List.map_cons, List.map_nil, total,
      List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := message
  · refine rawInert_of_guard rep (guard_of_live live (block := 56) (first := 72) (p := 75)
      (e := 63) (lo := 133) (by decide) (by decide) (by decide) (by decide) headers ranges) ?_
    read_node 2 at 63 with store, live as src
    rw [src]
    exact .sort _
  · refine rawInert_of_guard rep (guard_of_live live (block := 56) (first := 72) (p := 75)
      (e := 63) (lo := 133) (by decide) (by decide) (by decide) (by decide) headers ranges) ?_
    read_node 5 at 63 with store, live as src
    rw [src]
    exact .lam _ _
  · refine rawInert_of_guard rep (guard_of_live live (block := 22) (first := 38) (p := 41)
      (e := 29) (lo := 99) (by decide) (by decide) (by decide) (by decide) headers ranges) ?_
    read_node 6 at 29 with store, live as src
    rw [src]
    exact .pi _ _
  · refine rawInert_of_guard rep (guard_of_live live (block := 63) (first := 79) (p := 91)
      (e := 70) (lo := 149) (by decide) (by decide) (by decide) (by decide) headers ranges) ?_
    have spine := live.spine spines (e := 70) (head := 82) (args := 56) (by decide)
    read_node 1 at 82 with store, live as head
    rw [head] at spine
    exact .fvar _ _ _ _ spine
  · refine rawInert_of_guard rep (guard_of_live live (block := 63) (first := 103) (p := 115)
      (e := 94) (lo := 179) (by decide) (by decide) (by decide) (by decide) headers ranges) ?_
    have spine := live.spine spines (e := 94) (head := 106) (args := 56) (by decide)
    have head := const_read store (live.expr (start := 106) (by decide))
      (kind_of_live live (start := 106) (tag := 3) (by decide))
    have slot := live.column (col := 108) (rhs := c 70) (by decide)
    have request := live.request (bus := 246) (message := [c 63, c 103, c 163, c 70, k 1])
      (by decide)
    simp only [List.map_cons, List.map_nil, total] at slot request
    obtain ⟨⟨arity, template, provider, typed⟩, inductiveSlot⟩ := stages.family request
    rw [head, slot] at spine
    exact .family _ _ arity provider _ _ template spine typed inductiveSlot
  · refine rawInert_of_guard rep (guard_of_live live (block := 63) (first := 103) (p := 115)
      (e := 94) (lo := 179) (by decide) (by decide) (by decide) (by decide) headers ranges) ?_
    have spine := live.spine spines (e := 94) (head := 106) (args := 56) (by decide)
    have head := const_read store (live.expr (start := 106) (by decide))
      (kind_of_live live (start := 106) (tag := 3) (by decide))
    have slot := live.column (col := 108) (rhs := c 70) (by decide)
    have request := live.request (bus := 246) (message := [c 63, c 103, c 163, c 70, k 0])
      (by decide)
    simp only [List.map_cons, List.map_nil, total] at slot request
    obtain ⟨⟨arity, template, provider, typed⟩, stuck, noEliminator, noNatOp⟩ :=
      stages.stuck request
    rw [head, slot] at spine
    exact .constant _ _ arity provider _ _ template spine typed stuck noEliminator noNatOp

/-- A unit NpRigid request: the reading is closed and is the encoding of a
raw term that is rigid at the stage. -/
theorem npRigid_of_request (store : Store key params pvs heights traces events d)
    (checked : checkRigid key = true) (spines : Spine.ReadsSpine d traces events)
    (ranges : RangeReads d traces events) (closed : ClosedReads names d traces events)
    (headers : HeaderReads events block first nu large)
    (stages : StageReads d events block first stage) (rep : Represents names nu large)
    {s ps e : F} (sent : ((258, [block, first, s, ps, e]), (1 : F)) ∈ events) :
    EncodedRigid (stage s.val) (formalsAt nu large ps) (readTerm names d traces e) := by
  obtain ⟨m, among, r, live, message⟩ :=
    provider_of_request store.batch checked (by decide : 258 ≠ 2) sent
  simp only [rigidMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl
  all_goals
    simp only [shapeRow, fvarRow, constRow, guarded, List.map_cons, List.map_nil, total,
      List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := message
  · have bounded := closed (live.request (bus := 194) (message := [c 63, k 0]) (by decide))
    refine encodedRigid_of_guard rep (guard_of_live live (block := 56) (first := 72) (p := 75)
      (e := 63) (lo := 133) (by decide) (by decide) (by decide) (by decide) headers ranges) ?_
      bounded
    read_node 6 at 63 with store, live as src
    rw [src]
    exact .pi _ _
  · have bounded := closed (live.request (bus := 194) (message := [c 70, k 0]) (by decide))
    refine encodedRigid_of_guard rep (guard_of_live live (block := 63) (first := 79) (p := 91)
      (e := 70) (lo := 149) (by decide) (by decide) (by decide) (by decide) headers ranges) ?_
      bounded
    have spine := live.spine spines (e := 70) (head := 82) (args := 56) (by decide)
    read_node 1 at 82 with store, live as head
    rw [head] at spine
    exact .fvar _ _ _ _ spine
  · have bounded := closed (live.request (bus := 194) (message := [c 94, k 0]) (by decide))
    refine encodedRigid_of_guard rep (guard_of_live live (block := 63) (first := 103) (p := 115)
      (e := 94) (lo := 179) (by decide) (by decide) (by decide) (by decide) headers ranges) ?_
      bounded
    have spine := live.spine spines (e := 94) (head := 106) (args := 56) (by decide)
    have head := const_read store (live.expr (start := 106) (by decide))
      (kind_of_live live (start := 106) (tag := 3) (by decide))
    have slot := live.column (col := 108) (rhs := c 70) (by decide)
    have request := live.request (bus := 246) (message := [c 63, c 103, c 163, c 70, k 1])
      (by decide)
    simp only [List.map_cons, List.map_nil, total] at slot request
    obtain ⟨⟨arity, template, provider, typed⟩, inductiveSlot⟩ := stages.family request
    rw [head, slot] at spine
    exact .family _ _ arity provider _ _ template spine typed inductiveSlot

/-- A unit NpHN request: a head reduction to the encoding of an inert raw
term of the stage. -/
theorem npHN_of_request (store : Store key params pvs heights traces events d)
    (hr : checkHR key = true) (inert : checkInert key = true) (checked : checkHN key = true)
    (inst1 : Inst1Reads names d traces events) (spines : Spine.ReadsSpine d traces events)
    (ranges : RangeReads d traces events) (headers : HeaderReads events block first nu large)
    (stages : StageReads d events block first stage) (rep : Represents names nu large)
    {s ps h e nf : F} (sent : ((257, [block, first, s, ps, h, e, nf]), (1 : F)) ∈ events) :
    HeadNormalAt (stage s.val) (formalsAt nu large ps) (readTerm names d traces e)
      (readTerm names d traces nf) := by
  obtain ⟨m, among, r, live, message⟩ :=
    provider_of_request store.batch checked (by decide : 257 ≠ 2) sent
  simp only [hnMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  subst among
  simp only [hn, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
  exact ⟨npHR_of_request store hr inst1
      (live.request (bus := 255) (message := [c 39, c 24, c 42]) (by decide)),
    npInert_of_request store inert spines ranges headers stages rep
      (live.request (bus := 256) (message := [c 17, c 33, c 54, c 51, c 42]) (by decide))⟩

end Rows

end VLean.K.Nested.Normal
