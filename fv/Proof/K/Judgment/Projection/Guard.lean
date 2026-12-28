import Proof.K.Judgment.Projection.Prefix
import Proof.K.Judgment.Projection.Tail
import Proof.K.Judgment.Projection.Stores

/-! The two providers of `Bus::ProjectionGuard` (158),
`Rule::projection_guard`. The former row reads the type in the slot record
of the inductive and follows its Pi binders to a sort that is not Prop.
The fields row instantiates the type in the slot record of the constructor,
opens its parameters and the fields before the selected one, and tests
that the selected field is a proof. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Projection
open Swirl Core Core.Families Expressions JudgmentRouting
open Application (Store ReadsInst)
local notation "c" => Swirl.Expr.cur
local notation "litE" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

/-- AIR 184, `projection-guard-former`. The columns are slot `c` 1, `depth`
25, `i` 28, slot `k` 31, `l` 55, `np` 62, `tail` 65, `us` 74 and the rank
80. -/
def guardFormer : Member where
  air := 184
  mult := 85
  message := [c 1, c 31, c 74, c 62, c 28, c 80]
  reqs := [.request 7 (List.range' 1 24) (c 0), .request 105 [4, 25, 65] (c 0),
    Rule.record 65, equalWhen 0 66 (litE 2), equalWhen 0 67 (c 55),
    .request 4 (List.range' 55 7) (c 0), equalWhen 0 60 (litE 0)]

/-- AIR 185, `projection-guard-fields`. The columns are `A` 1, `S` 10, slot
`c` 19, `cursor` 43, `i` 52, slot `k` 55, `l` 79, `np` 86, `raw` 89, `sort`
98, `us` 107, the rank 113 and the premise ranks 118, 121 and 127. -/
def guardFields : Member where
  air := 185
  mult := 130
  message := [c 19, c 55, c 107, c 86, c 52, c 113]
  reqs := sortReqs 1 10 98 79 124 126 113 121 127 true ++
    [.request 7 (List.range' 55 24) (c 0), .request 12 [58, 107, 89] (c 0),
     Rule.record 43, equalWhen 0 44 (litE 6), equalWhen 0 45 (c 1),
     .split (c 0) (c 113) 114 115, Rule.smaller 113 118,
     .split (c 0) (c 86) 87 88, .split (c 0) (c 52) 53 54]
  sends := [⟨159, [c 89, c 86, c 86 +ₑ c 52, c 43, c 118], c 0, 1⟩]

def guards : List Member := [guardFormer, guardFields]

/-- The two guard rows are the only providers of bus 158, together with
the inventories of the field prefix and Pi tail buses that they request. -/
def checkGuard (key : OracleCircuit) : Bool :=
  checkMembers key 158 guards && checkPrefix key && checkTail key

#guard Generated.candidateCircuit.any checkGuard

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame} {message : List F}

private theorem readFormer (store : Store key params pvs heights traces events d)
    (levels : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces)
    (tails : ReadsPiTail d traces events) (h : Received params events guardFormer message r) :
    ∃ count u, PiTail (readExpr d traces (cell r.cur 4)) count (.sort u) ∧ u.isZero = false := by
  have checked := h.checked
  have tail := tails
    (checked.requestAt (gate := c 0) (cols := [4, 25, 65]) (by decide) checked.live)
  rw [sortAt checked store (sort := 65) (l := 55) (by decide) (by decide) (by decide)] at tail
  exact ⟨_, _, tail, zeroFlagAt checked store levels reader (l := 55) (proof := false)
    (by decide) (by decide)⟩

private theorem readFields (store : Store key params pvs heights traces events d)
    (routing : Routing key params pvs traces events)
    (levels : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces)
    (prefixes : ReadsFieldPrefix key params pvs traces events d Γ)
    (plain : ReadsLInst d traces events) (ranks : checkRanked key 159 = true)
    (h : Received params events guardFields message r)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 113).val) :
    ProjectionGuard (Infer Γ.1 Γ.2) (Red Γ.1 Γ.2) (readExpr d traces (cell r.cur 58))
      (d.readLevels (cell r.cur 107)) (cell r.cur 86).val (cell r.cur 52).val := by
  have checked := h.checked
  have own := checked.splitAt (gate := c 0) (value := c 113) (lo := 114) (hi := 115)
    (by decide) checked.live
  have np : (cell r.cur 86).val < 2 ^ 28 :=
    checked.splitAt (gate := c 0) (value := c 86) (lo := 87) (hi := 88) (by decide) checked.live
  have index : (cell r.cur 52).val < 2 ^ 28 :=
    checked.splitAt (gate := c 0) (value := c 52) (lo := 53) (hi := 54) (by decide) checked.live
  have raw := plain
    (checked.requestAt (gate := c 0) (cols := [58, 107, 89]) (by decide) checked.live)
  have sent : ((159, [cell r.cur 89, cell r.cur 86, cell r.cur 86 + cell r.cur 52,
      cell r.cur 43, cell r.cur 118]), (1 : F)) ∈ events := by
    simpa only [emit, total, List.map_cons, List.map_nil, checked.live] using
      h.sends ⟨159, [c 89, c 86, c 86 +ₑ c 52, c 43, c 118], c 0, 1⟩ (by decide)
  have lt := childLt checked own (ranked_request store.batch ranks (by decide)
    (pre := [cell r.cur 89, cell r.cur 86, cell r.cur 86 + cell r.cur 52, cell r.cur 43])
    sent).1 (by decide)
  have opened := prefixes sent (weaken ih lt.le)
  rw [add28 np index, piDomainAt checked store (start := 43) (domain := 1) (by decide)
    (by decide) (by decide)] at opened
  have domain := sortFlag checked store routing levels reader (e := 1) (ty := 10) (sort := 98)
    (l := 79) (indicator := 124) (gate := 126) (parent := 113) (inferRank := 121)
    (redRank := 127) (proof := true) (fun req m => by simp [guardFields, m]) own ih
  refine ⟨_, raw, fun j le => ?_⟩
  by_cases last : j = (cell r.cur 52).val
  · subst last
    exact ⟨_, _, opened.1, fun _ => domain⟩
  · obtain ⟨a, b, binders, field⟩ := opened.2 j (by omega)
    exact ⟨a, b, binders, fun selected => field (selected.resolve_left last)⟩

/-- Every unit guard request either finds a former sort that is not Prop
in the slot record of the inductive, or derives the specification's guard
on the type in the slot record of the constructor. -/
theorem readsProjectionGuard (store : Store key params pvs heights traces events d)
    (inventory : checkGuard key = true) (routing : Routing key params pvs traces events)
    (levels : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces)
    (inst : ReadsInst d traces events) (plain : ReadsLInst d traces events) :
    ReadsProjectionGuard key params pvs traces events d Γ := by
  simp only [checkGuard, Bool.and_eq_true] at inventory
  obtain ⟨⟨members, prefixInventory⟩, tailInventory⟩ := inventory
  have prefixes : ReadsFieldPrefix key params pvs traces events d Γ :=
    readsFieldPrefix store prefixInventory routing levels reader inst
  have tails : ReadsPiTail d traces events := readsPiTail store tailInventory
  intro ind ctor us np i rank kindI uI tyI kindK uK tyK tailI tailK sent indSlot ctorSlot below
  obtain ⟨m, mem, r, received⟩ := receive store.batch (by decide) members sent
  have message := received.message
  have checked := received.checked
  simp only [guards, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · simp only [guardFormer, List.map_cons, List.map_nil, total, List.cons.injEq,
      and_true] at message
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
    have own : ((7, cell r.cur 1 :: cell r.cur 2 :: cell r.cur 3 :: cell r.cur 4 ::
        L.cols r.cur 5 20), (1 : F)) ∈ events :=
      checked.requestAt (gate := c 0) (cols := List.range' 1 24) (by decide) checked.live
    have same := slot_unique store.batch own indSlot
    simp only [List.cons.injEq] at same
    rw [← same.2.2.1]
    exact .inl (readFormer store levels reader tails received)
  · simp only [guardFields, List.map_cons, List.map_nil, total, List.cons.injEq,
      and_true] at message
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
    have own : ((7, cell r.cur 55 :: cell r.cur 56 :: cell r.cur 57 :: cell r.cur 58 ::
        L.cols r.cur 59 20), (1 : F)) ∈ events :=
      checked.requestAt (gate := c 0) (cols := List.range' 55 24) (by decide) checked.live
    have same := slot_unique store.batch own ctorSlot
    simp only [List.cons.injEq] at same
    rw [← same.2.2.1]
    exact .inr (readFields store routing levels reader prefixes plain
      (Bool.and_eq_true_iff.mp prefixInventory).2 received below)

end VLean.K.Judgment.Projection
