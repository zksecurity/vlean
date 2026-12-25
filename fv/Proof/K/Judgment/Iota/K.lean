import Proof.K.Judgment.Iota.Shared

/-! The `red-iota-k` row. The major premise is compared with the nullary
constructor application built from its own inferred type, whose sort is
zero under every universe assignment. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Iota
open Swirl Core Core.Families Expressions JudgmentRouting
open Application (Store)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame}

private theorem extra {q : Requirement} (mem : q ∈ kExtra) : q ∈ kRule.reqs := Cols.extra_mem mem

/-- The level of the sort that the major premise's type inhabits has its
zero flag set. -/
private theorem propLevel (h : Rule.Active kRule params events r)
    (store : Store key params pvs heights traces events d)
    (level : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces) :
    (d.readLevel (cell r.cur 180)).isZero = true := by
  have levelReq : ((4, [cell r.cur 180, cell r.cur 181, cell r.cur 182, cell r.cur 183,
      cell r.cur 184, cell r.cur 185, cell r.cur 186]), (1 : F)) ∈ events :=
    request h (cols := List.range' 180 7) (extra (by simp [kExtra]))
  have flag : cell r.cur 185 = 1 := h.col (v := k 1) (extra (by simp [kExtra]))
  obtain ⟨_, balance, ext⟩ := store.batch.balance
  obtain ⟨row, _, fields, denotes⟩ := (Arrays.levels store.batch level).lookup store.batch.decoded
    store.batch.stores store.batch.evaluation balance ext (id := cell r.cur 180) levelReq
  simp only [List.cons.injEq, and_true] at fields
  rw [reader]
  exact denotes.isZero_of_flag (fields.2.2.2.2.1.symm.trans flag)

/-- The optional strict comparison of the major premise with the
constructor application. -/
private theorem majorEq (h : Rule.Active kRule params events r)
    (routing : Routing key params pvs traces events)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 310).val)
    (ne : readExpr d traces (cell r.cur 171) ≠ readExpr d traces (cell r.cur 187)) :
    DefEq Γ.1 Γ.2 (readExpr d traces (cell r.cur 171)) (readExpr d traces (cell r.cur 187)) true := by
  rcases Optional.enabled h.checked (s := kEq)
    (fun q mem => extra (List.mem_append_left _ (List.mem_append_right _ mem))) with same | on
  · exact absurd (congrArg (readExpr d traces) same) ne
  · have premise : ((21, [cell r.cur 171, cell r.cur 187, 1, cell r.cur 356]), cell r.cur 355) ∈
        events := h.extra kDefEq (Cols.inst_mem (by simp))
    rw [show cell r.cur 355 = 1 from on] at premise
    obtain ⟨bound, provider⟩ := routing.ranked (bus := 21)
      (pre := [cell r.cur 171, cell r.cur 187, 1]) (by decide) premise
    obtain ⟨lt, _⟩ := below h ih (gate := c 355) (child := 356)
      (extra (show kEq.split 310 ∈ kExtra by simp [kExtra])) on bound
    exact ih.defeq (mode := true) lt provider

/-- `red-iota-k`: the recursor has the K property, its only rule has no
fields, and the major premise's type is the recursor's own family applied
to the constructor's parameters. -/
theorem k_row (h : Rule.Active kRule params events r)
    (reads : Reads key params pvs heights traces events d Γ (cell r.cur 310).val)
    (level : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 310).val) :
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 38)) (readExpr d traces (cell r.cur 47)) := by
  have store := reads.store
  have facts := Cols.facts (m := kCols) h reads ih
  have ctorArgs : Arrays.readArray d traces (cell r.cur 15) =
      (kCols.row d traces r).ctorPrefix ++ (kCols.row d traces r).fields := facts.ctorArgs
  -- the K record of the recursor, at the rank of its RecData record
  obtain ⟨recKBound, recKData⟩ := reads.decls.recK
    (request h (cols := [239, 19, 341]) (extra (by simp [kExtra])))
  have recK : Γ.2.recK (d.slot (cell r.cur 239)) (cell r.cur 19).val (cell r.cur 341).val :=
    recKData (rankBelow h (gate := c 0) (child := 341)
      (extra (show Rule.smaller 310 341 ∈ kExtra by simp [kExtra])) h.checked.live recKBound)
  have sameRank : cell r.cur 341 = cell r.cur 315 := h.col (v := c 315) (extra (by simp [kExtra]))
  have nparams : (cell r.cur 19).val = (Arrays.readArray d traces (cell r.cur 15)).length :=
    arrayLength h store (start := 15)
      (Cols.constructor_mem (m := kCols) (by simp [Cols.constructor, kCols]))
  rw [sameRank, nparams, ctorArgs] at recK
  have first : (cell r.cur 144).val = 0 :=
    congrArg Fin.val (h.col (v := k 0) (extra (by simp [kExtra])) : cell r.cur 144 = 0)
  -- the major premise's type and its family
  have type : Infer Γ.1 Γ.2 (readExpr d traces (cell r.cur 171)) (readExpr d traces (cell r.cur 214)) :=
    inferBelow h reads.routing ih (x := 171) (ty := 214) (rank := 344) (extra (by simp [kExtra]))
      (extra (show Rule.smaller 310 344 ∈ kExtra by simp [kExtra]))
  have step : readExpr d traces (cell r.cur 214) = readExpr d traces (cell r.cur 56) ∨
      Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 214)) (readExpr d traces (cell r.cur 56)) :=
    optionalRed h reads.routing ih (s := kTypeRed) (fun q mem => extra
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ mem))))
  have familySlot : ((7, cell r.cur 88 :: cell r.cur 89 :: cell r.cur 90 :: cell r.cur 91 ::
      L.cols r.cur 92 20), (1 : F)) ∈ events := slotRead h (start := 88) (extra (by simp [kExtra]))
  have indKind : cell r.cur 89 = 4 := h.col (v := k 4) (extra (by simp [kExtra]))
  rw [indKind] at familySlot
  have ord := reads.decls.ctorOf (sent h (it := kCtorOf) (Cols.inst_mem (by simp)) rfl)
    (Cols.earlierCtor (m := kCols) h reads.decls)
  have ind := reads.decls.inductiveSlot familySlot (.inr ⟨_, _, ord⟩)
  have head := reads.spines (request h (cols := [56, 72, 65]) (extra (by simp [kExtra])))
  have familyHead : readExpr d traces (cell r.cur 72) =
      .const (d.slot (cell r.cur 74)) (d.readLevels (cell r.cur 75)) :=
    constRead h store (start := 72) (extra (by simp [kExtra])) (extra (by simp [kExtra]))
  have headSlot : cell r.cur 74 = cell r.cur 88 := h.col (v := c 88) (extra (by simp [kExtra]))
  have headLevels : cell r.cur 75 = cell r.cur 25 := h.col (v := c 25) (extra (by simp [kExtra]))
  have familyArgs : Arrays.readArray d traces (cell r.cur 65) =
      Arrays.readArray d traces (cell r.cur 15) ++ Arrays.readArray d traces (cell r.cur 81) :=
    reads.concat (request h (cols := [15, 81, 65]) (extra (by simp [kExtra])))
  rw [familyHead, headSlot, headLevels, familyArgs, ctorArgs] at head
  have familyIndices : (cell r.cur 85).val = (Arrays.readArray d traces (cell r.cur 81)).length :=
    arrayLength h store (start := 81) (extra (by simp [kExtra]))
  have recIndices : (cell r.cur 141).val = (Arrays.readArray d traces (cell r.cur 137)).length :=
    arrayLength h store (start := 137) (Cols.spine_mem (m := kCols) (by simp [Cols.spine, kCols]))
  have sameCount : cell r.cur 85 = cell r.cur 141 := h.col (v := c 141) (extra (by simp [kExtra]))
  have indices : (Arrays.readArray d traces (cell r.cur 81)).length =
      (Arrays.readArray d traces (cell r.cur 137)).length := by
    rw [← familyIndices, sameCount, recIndices]
  have fieldCount : (cell r.cur 125).val = (Arrays.readArray d traces (cell r.cur 121)).length :=
    arrayLength h store (start := 121)
      (Cols.constructor_mem (m := kCols) (by simp [Cols.constructor, kCols]))
  have none : cell r.cur 125 = 0 := h.col (v := k 0) (extra (by simp [kExtra]))
  have noFields : (Arrays.readArray d traces (cell r.cur 121)).length = 0 := by
    rw [← fieldCount, none]
    rfl
  -- the sort of the major premise's type
  have sortType : Infer Γ.1 Γ.2 (readExpr d traces (cell r.cur 214))
      (readExpr d traces (cell r.cur 205)) :=
    inferBelow h reads.routing ih (x := 214) (ty := 205) (rank := 324) (extra (by simp [kExtra]))
      (extra (show Rule.smaller 310 324 ∈ kExtra by simp [kExtra]))
  have sortStep : readExpr d traces (cell r.cur 205) = readExpr d traces (cell r.cur 196) ∨
      Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 205)) (readExpr d traces (cell r.cur 196)) :=
    optionalRed h reads.routing ih (s := kSortRed) (fun q mem => extra
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ mem))))))
  have sortTag : cell r.cur 197 = 2 := h.col (v := k 2) (extra (by simp [kExtra]))
  have sortLevel : cell r.cur 198 = cell r.cur 180 := h.col (v := c 180) (extra (by simp [kExtra]))
  obtain ⟨row, same, kind, u, _⟩ := store.read_ctor
    (h.expr (i := 196) (extra (by simp [kExtra]))).fields
  have sortRead : readExpr d traces (cell r.cur 196) = .sort (d.readLevel (cell r.cur 180)) := by
    simpa [construct, kind, u, sortTag, sortLevel] using same
  rw [sortRead] at sortStep
  have checked : Recursive.kCondition Γ.1 Γ.2 (Recursive.Full Γ.1 Γ.2) (kCols.row d traces r)
      (readExpr d traces (cell r.cur 214)) :=
    ⟨_, facts.ctorData, _, _, facts.constType, facts.piTail, _, sortType, _, sortStep,
      propLevel h store level reader⟩
  exact .step _ (.iota (.red_iota_k _ _ (kCols.row d traces r) facts.pre facts.pub facts.ctor recK
    first (readExpr d traces (cell r.cur 214)) (readExpr d traces (cell r.cur 56))
    (d.slot (cell r.cur 88)) (Arrays.readArray d traces (cell r.cur 81)) type step
    (majorEq h reads.routing ih) ind ord head indices noFields facts.fire checked facts.closed))
    (fun _ premise => premise)

end VLean.K.Judgment.Iota
