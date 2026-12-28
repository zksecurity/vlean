import Proof.K.Nested.Generator.Scan

/-! The class rows: a class's major and index variables (bus 358), its motive
type (bus 359), the parts of an inductive hypothesis (bus 360) and its former
type (bus 357). -/

set_option autoImplicit false
namespace VLean.K.Nested.Generator
open Swirl Expressions Core
open Core.Families.Nested.PublicCheck
open CoreSoundness
open Judgment.Normal (Active)
open LevelNorm (Member Split on eq need natural)
open Shift (readTerm readTerms)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {block first : F} {C : Cert}

/-- `NpMajorAt`: the opened index variables and the major domain of class `i`. -/
theorem npMajorAt_of_request (S : Setting key params pvs heights traces events d block first C)
    {i depth ifs maj : F} (sent : Unit events 358 [block, first, i, depth, ifs, maj]) :
    (∃ M, C.classes[i.val]? = some M) ∧
      C.gen.major i.val depth.val = some (readA C d traces ifs, readE C d traces maj) := by
  obtain ⟨m, among, r, live, msg⟩ := S.provider sent (rows := [major]) (by simp [buses]) (by decide)
  obtain rfl := List.mem_singleton.mp among
  simp only [major, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := msg
  obtain ⟨M, _, class_, ind, lvls, ds, _, nIdx, _, _, _, former, _, _⟩ := S.reads.cls
      (show Unit events 232 [cell r.cur 72, cell r.cur 101, cell r.cur 88, cell r.cur 129,
      cell r.cur 153, cell r.cur 94, cell r.cur 177, cell r.cur 174, cell r.cur 168, cell r.cur 171,
      cell r.cur 104] from live.request (bus := 232) (message := [c 72, c 101, c 88, c 129, c 153, c 94,
      c 177, c 174, c 168, c 171, c 104]) (by decide))
  have inst := S.helpers.instPis (show Unit events 203 [cell r.cur 94, cell r.cur 104,
      cell r.cur 180] from live.request (bus := 203) (message := [c 94, c 104, c 180]) (by decide))
  have opened := S.helpers.opens (show Unit events 202 [cell r.cur 180, cell r.cur 174, cell r.cur 91,
      cell r.cur 122, cell r.cur 79] from live.request (bus := 202) (message := [c 180, c 174, c 91,
      c 122, c 79]) (by decide))
  have args := S.helpers.concat (show Unit events 60 [cell r.cur 94, cell r.cur 122, cell r.cur 65] from
      live.request (bus := 60) (message := [c 94, c 122, c 65]) (by decide))
  have built := S.helpers.apps (show Unit events 61 [cell r.cur 113, cell r.cur 65, cell r.cur 159] from
      live.request (bus := 61) (message := [c 113, c 65, c 159]) (by decide))
  have head := (const_at (C := C) S.store live (start := 113) (slot := 129) (us := 153) (by decide)
      (by decide) (by decide) (by decide))
  rw [head, args] at built
  refine ⟨⟨M, class_⟩, ?_⟩
  simp only [ConLeche.ClassGen.major, Cert.gen, List.getD_eq_getElem?_getD, class_, former,
    Option.getD_some, ds, inst, nIdx, opened, ind, lvls, built, Option.bind_eq_bind, Option.bind_some]
  rfl

/-- `NpMotiveTy`: the motive type of class `i` at a depth. -/
theorem npMotiveTy_of_request (S : Setting key params pvs heights traces events d block first C)
    {i depth out : F} (sent : Unit events 359 [block, first, i, depth, out]) :
    C.gen.motiveTy i.val depth.val = some (readE C d traces out) := by
  obtain ⟨m, among, r, live, msg⟩ := S.provider sent (rows := [motivety]) (by simp [buses]) (by decide)
  obtain rfl := List.mem_singleton.mp among
  simp only [motivety, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := msg
  have elim := (S.reads.arrays (show Unit events 223 [cell r.cur 65, cell r.cur 101, cell r.cur 145,
      cell r.cur 118, cell r.cur 178, cell r.cur 152, cell r.cur 104, cell r.cur 125, cell r.cur 172,
      cell r.cur 159, cell r.cur 111, cell r.cur 138, cell r.cur 165, cell r.cur 131] from
      live.request (bus := 223) (message := [c 65, c 101, c 145, c 118, c 178, c 152, c 104, c 125,
      c 172, c 159, c 111, c 138, c 165, c 131]) (by decide))).2
  have parts := (npMajorAt_of_request S (show Unit events 358 [cell r.cur 65, cell r.cur 101,
      cell r.cur 81, cell r.cur 84, cell r.cur 185, cell r.cur 198] from live.request (bus := 358)
      (message := [c 65, c 101, c 81, c 84, c 185, c 198]) (by decide))).2
  have doms := S.helpers.annotations (show Unit events 175 [9, 0, 0, 0, cell r.cur 94, cell r.cur 192,
      cell r.cur 185, cell r.cur 87] from live.request (bus := 175) (message := [k 9, k 0, k 0, k 0,
      c 94, c 192, c 185, c 87]) (by decide))
  have closed := S.helpers.closeT (show Unit events 172 [cell r.cur 87, 0, cell r.cur 84, cell r.cur 72,
      cell r.cur 207] from live.request (bus := 172) (message := [c 87, k 0, c 84, c 72, c 207])
      (by decide))
  have body := Infer.forall_at C.names S.store live (start := 72) (dom := 198) (body := 216)
    (by decide) (by decide) (by decide) (by decide)
  have sorted := Infer.sort_at (d := d) C.names S.store live (start := 216) (by decide) (by decide)
  rw [(show cell r.cur 218 = cell r.cur 111 from live.column (col := 218) (rhs := c 111) (by decide)),
      elim] at sorted
  rw [sorted] at body
  change readE C d traces (cell r.cur 72) = _ at body
  rw [body, doms] at closed
  rw [ConLeche.ClassGen.motiveTy, parts, closed]
  rfl

/-- `NpIhParts`: the opened telescope of a recursive field and the index
arguments of its leaf at class `t`. -/
theorem npIhParts_of_request (S : Setting key params pvs heights traces events d block first C)
    {t tele w depth xs idx : F}
    (sent : Unit events 360 [block, first, t, tele, w, depth, xs, idx]) :
    C.gen.ihParts t.val tele.val (readE C d traces w) depth.val =
      some (readA C d traces xs, readA C d traces idx) := by
  obtain ⟨m, among, r, live, msg⟩ := S.provider sent (rows := [ihparts]) (by simp [buses]) (by decide)
  obtain rfl := List.mem_singleton.mp among
  simp only [ihparts, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := msg
  obtain ⟨M, _, class_, _, _, _, nPc, _⟩ := S.reads.cls (show Unit events 232 [cell r.cur 72,
      cell r.cur 89, cell r.cur 168, cell r.cur 117, cell r.cur 150, cell r.cur 82, cell r.cur 165,
      cell r.cur 162, cell r.cur 156, cell r.cur 159, cell r.cur 92] from live.request (bus := 232)
      (message := [c 72, c 89, c 168, c 117, c 150, c 82, c 165, c 162, c 156, c 159, c 92])
      (by decide))
  have opened := S.helpers.opens (show Unit events 202 [cell r.cur 174, cell r.cur 171, cell r.cur 79,
      cell r.cur 183, cell r.cur 141] from live.request (bus := 202) (message := [c 174, c 171, c 79,
      c 183, c 141]) (by decide))
  have spine := (S.helpers.spine (show Unit events 15 [cell r.cur 141, cell r.cur 101,
      cell r.cur 65] from live.request (bus := 15) (message := [c 141, c 101, c 65]) (by decide))).2
  have dropped := S.helpers.drop (show Unit events 198 [cell r.cur 65, cell r.cur 165,
      cell r.cur 110] from live.request (bus := 198) (message := [c 65, c 165, c 110]) (by decide))
  simp only [ConLeche.ClassGen.ihParts, opened, Option.bind_eq_bind, Option.bind_some, Cert.gen,
    List.getD_eq_getElem?_getD, class_, Option.getD_some, nPc, dropped, spine]
  rfl

/-! ## Former types -/

private theorem piResult_binders (e : ConLeche.Expr) : e.piResult = e.piBinders.2 := by
  induction e <;> simp_all [ConLeche.Expr.piResult, ConLeche.Expr.piBinders]

/-- The sort at the end of a stored former's telescope excludes a former headed
by a definition. -/
private theorem outside_former {view : ConLeche.Env} {I : ConLeche.Name} {us : List ConLeche.Level}
    {cv : ConLeche.ConstantVal} {caps : ConLeche.IndCaps} {u : ConLeche.Level}
    (stored : view.find? I = some (.indInfo cv caps)) (binders : cv.type.piBinders.2 = .sort u) :
    pubOutsideFormer (ConLeche.mkFEnv view) I us =
      some (cv, cv.type.instantiateLevelParams cv.levelParams us) := by
  have result : cv.type.piResult = .sort u := by
    rw [piResult_binders, binders]
  simp [pubOutsideFormer, ConLeche.mkFEnv_find?, stored, ConLeche.formerDefHeaded,
      ConLeche.formerResSort, result]

/-- `NpFormerTy`: the recorded former type of a class is its instantiated
declared type. -/
theorem npFormerTy_of_request (S : Setting key params pvs heights traces events d block first C)
    {i : F} (sent : Unit events 357 [block, first, i]) :
    ∃ M ty, C.classes[i.val]? = some M ∧ C.formerTys[i.val]? = some ty ∧
      pubFormerTy (ConLeche.mkFEnv C.view) C.shape M = some ty := by
  obtain ⟨m, among, r, live, msg⟩ := S.provider sent (rows := [formertyMember, formertyOutside])
      (by simp [buses]) (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  · simp only [formertyMember, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
    obtain ⟨rfl, rfl, rfl⟩ := msg
    obtain ⟨M, _, class_, _, _, _, _, _, _, _, isMember, former, _⟩ := S.reads.cls
        (show Unit events 232 [cell r.cur 65, cell r.cur 82, cell r.cur 72, cell r.cur 94,
        cell r.cur 118, cell r.cur 75, cell r.cur 169, cell r.cur 166, 1 + cell r.cur 172,
        cell r.cur 163, cell r.cur 85] from live.request (bus := 232) (message := [c 65, c 82, c 72,
        c 94, c 118, c 75, c 169, c 166, k 1 +ₑ c 172, c 163, c 85]) (by decide))
    obtain ⟨x, at_, type⟩ := S.reads.member (show Unit events 226 [cell r.cur 65, cell r.cur 82,
        cell r.cur 172, cell r.cur 130, cell r.cur 127, cell r.cur 124, cell r.cur 154,
        cell r.cur 85] from live.request (bus := 226) (message := [c 65, c 82, c 172, c 130, c 127,
        c 124, c 154, c 85]) (by decide))
    refine ⟨M, _, class_, former, ?_⟩
    rw [pubFormerTy, isMember _ (live.natBound (col := 172) (by decide)) rfl]
    simp [ConLeche.BlockShape.formers, List.getD_eq_getElem?_getD, List.getElem?_map, at_, type]
  · simp only [formertyOutside, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
    obtain ⟨rfl, rfl, rfl⟩ := msg
    obtain ⟨M, _, class_, ind, lvls, _, _, _, _, outside, _, former, _⟩ := S.reads.cls
        (show Unit events 232 [cell r.cur 75, cell r.cur 99, cell r.cur 82, cell r.cur 111,
        cell r.cur 135, cell r.cur 92, cell r.cur 147, cell r.cur 144, 0, cell r.cur 141,
        cell r.cur 102] from live.request (bus := 232) (message := [c 75, c 99, c 82, c 111, c 135,
        c 92, c 147, c 144, k 0, c 141, c 102]) (by decide))
    obtain ⟨cv, caps, stored, levels, type, bound⟩ := S.reads.viewInd
        (show Unit events 241 [cell r.cur 75, cell r.cur 99, 0, cell r.cur 111, cell r.cur 72,
        cell r.cur 175, cell r.cur 150, cell r.cur 172, cell r.cur 65, cell r.cur 85] from
        live.request (bus := 241) (message := [c 75, c 99, k 0, c 111, c 72, c 175, c 150, c 172, c 65,
        c 85]) (by decide))
    refine ⟨M, _, class_, former, ?_⟩
    have enough : (cell r.cur 72).val ≤ (Arrays.readLevels traces (cell r.cur 135)).length := by
      rw [levels_length S.store live (start := 135) (by decide)]
      exact le_of_split live (live.natBound (col := 72) (by decide)) (value :=
          c 72 *ₑ k (-1) +ₑ c 139) (lo := 184)
        (by decide) (by simp only [total]; grind)
    have inst := S.helpers.instantiate (show Unit events 174 [cell r.cur 175, cell r.cur 135,
        cell r.cur 102] from live.request (bus := 174) (message := [c 175, c 135, c 102])
        (by decide)) bound enough
    have sorted : cv.type.piBinders.2 =
        .sort (level (declarationNames indexNames (formals (cell r.cur 72).val))
        (Levels.read traces (cell r.cur 165))) := by
      rw [type, encode, S.helpers.declaredSort _ (show Unit events 201 [cell r.cur 175, cell r.cur 160,
          cell r.cur 153, cell r.cur 163] from live.request (bus := 201) (message := [c 175, c 160,
          c 153, c 163]) (by decide))]
      exact Infer.sort_at (d := d) _ S.store live (start := 163) (by decide) (by decide)
    rw [pubFormerTy, outside rfl]
    simp only [ind, outside_former stored sorted, levels, type, lvls, inst, Option.map_some]

end VLean.K.Nested.Generator
