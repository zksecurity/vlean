import Proof.K.Judgment.Iota.Row
import Proof.K.Judgment.Iota.Ranked

/-! The part of an iota row that `red-iota`, `red-iota-succ` and
`red-iota-k` share: the recursor application, the constructor
application and the firing of the authenticated rule. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Iota
open Swirl Core Core.Families Expressions JudgmentRouting
open Application (Store)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The interpreted reads used by every iota row. The fields through
`piTail` are derived from the batch. The others are unit reads whose
providers have no interpretation yet. Declaration and rule reads are
interpreted only below `limit`, the bound of the judgments. -/
structure Reads (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (heights : List (Option Nat)) (traces : List (Option Trace)) (events : List Event)
    (d : Decoders) (Γ : Context) (limit : Nat) : Prop where
  store : Store key params pvs heights traces events d
  routing : Routing key params pvs traces events
  ranks : Constants.checkDeclarationRanks key = true
  levelArrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel
  spines : Spine.ReadsSpine d traces events
  concat : Stuck.ReadsConcat d traces events
  apps : ReadsApps d traces events
  piTail : ReadsPiTail d traces events
  decls : Stuck.RankedDeclarations Γ d events limit
  linst : Constants.ReadsLInstS d traces events
  constType : Constants.ReadsConstType key params pvs traces events d Γ limit
  rules : RankedRules Γ d traces events limit

/-- Reads at a limit serve every smaller limit. -/
theorem Reads.mono {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {d : Decoders} {Γ : Context} {n n' : Nat}
    (h : Reads key params pvs heights traces events d Γ n) (le : n' ≤ n) :
    Reads key params pvs heights traces events d Γ n' :=
  { h with
    decls := h.decls.mono le
    constType := Constants.ReadsConstType.mono h.constType le
    rules := h.rules.mono le }

/-- The Core row decoded from the cells of an iota row. -/
noncomputable def Cols.row (m : Cols) (d : Decoders) (traces : List (Option Trace)) (r : Frame) :
    RecursorRows.Row where
  recSlot := d.slot (cell r.cur m.recursor)
  ctorSlot := d.slot (cell r.cur m.ctor)
  provider := (cell r.cur m.recRank).val
  item := (cell r.cur m.item).val
  levels := d.readLevels (cell r.cur m.us)
  ctorLevels := d.readLevels (cell r.cur (m.ctorHead+3))
  «prefix» := Arrays.readArray d traces (cell r.cur m.pre)
  indices := Arrays.readArray d traces (cell r.cur m.indices)
  tail := Arrays.readArray d traces (cell r.cur m.tail)
  major := readExpr d traces (cell r.cur m.major)
  reduced := readExpr d traces (cell r.cur m.reduced)
  ctorPrefix := Arrays.readArray d traces (cell r.cur m.ctorPrefix)
  fields := Arrays.readArray d traces (cell r.cur m.fields)
  rhs := readExpr d traces (cell r.cur m.rhs)
  shifted := readExpr d traces (cell r.cur m.shifted)

variable {limit : Nat} {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame}
  {m : Cols} {extra : List Requirement} {inst : List Interaction}

theorem Cols.spine_mem {q : Requirement} (mem : q ∈ m.spine) : q ∈ (m.layout extra inst).reqs :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ mem)))

theorem Cols.constructor_mem {q : Requirement} (mem : q ∈ m.constructor) :
    q ∈ (m.layout extra inst).reqs :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ mem)))

theorem Cols.firing_mem {q : Requirement} (mem : q ∈ m.firing) : q ∈ (m.layout extra inst).reqs :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ mem))

theorem Cols.extra_mem {q : Requirement} (mem : q ∈ extra) : q ∈ (m.layout extra inst).reqs :=
  List.mem_append_right _ (List.mem_append_right _ mem)

theorem Cols.exact_mem {it : Interaction} (mem : it ∈ m.exact) : it ∈ (m.layout extra inst).inst :=
  List.mem_append_left _ mem

theorem Cols.inst_mem {it : Interaction} (mem : it ∈ inst) : it ∈ (m.layout extra inst).inst :=
  List.mem_append_right _ mem

theorem digestCols_total (params : Array F) (r : Frame) (start : Nat) :
    (digestCols start).map (total params r) = L.cols r.cur start 8 := rfl

theorem raw_total (params : Array F) (r : Frame) (out left : Nat) :
    (raw out left).map (total params r) =
      List.zipWith (· - ·) (L.cols r.cur out 8) (L.cols r.cur left 8) := by
  have expand : (raw out left).map (total params r) =
      [cell r.cur out + cell r.cur left * (-1), cell r.cur (out+1) + cell r.cur (left+1) * (-1),
       cell r.cur (out+2) + cell r.cur (left+2) * (-1),
       cell r.cur (out+3) + cell r.cur (left+3) * (-1),
       cell r.cur (out+4) + cell r.cur (left+4) * (-1),
       cell r.cur (out+5) + cell r.cur (left+5) * (-1),
       cell r.cur (out+6) + cell r.cur (left+6) * (-1),
       cell r.cur (out+7) + cell r.cur (left+7) * (-1)] := rfl
  have minus (x y : F) : x + y * (-1) = x - y := by grind
  rw [expand]
  simp only [minus]
  rfl

/-- What the shared requirements of an iota row establish. -/
structure Facts (Γ : Context) (m : Cols) (d : Decoders) (traces : List (Option Trace))
    (r : Frame) : Prop where
  pre : RecursorRows.Prefix Γ.1 Γ.2 (readExpr d traces (cell r.cur m.subject)) (m.row d traces r)
  pub : RecursorRows.Public Γ.1 Γ.2 (m.row d traces r)
  ctor : RecursorRows.CtorSpine (m.row d traces r)
  fire : RecursorRows.Fire Γ.2 (m.row d traces r) (readExpr d traces (cell r.cur m.out))
  ctorData : Γ.2.ctorData (m.row d traces r).ctorSlot (m.row d traces r).ctorPrefix.length
    (m.row d traces r).fields.length (cell r.cur m.ctorRank).val
  constType : Γ.1.constType (m.row d traces r).recSlot (m.row d traces r).levels.length
    (readExpr d traces (cell r.cur (m.recursor+3))) (m.row d traces r).provider
  piTail : PiTail (readExpr d traces (cell r.cur (m.recursor+3)))
    ((m.row d traces r).prefix.length + (m.row d traces r).indices.length + 1)
    (readExpr d traces (cell r.cur m.recTail))
  before : Arrays.readArray d traces (cell r.cur m.before) =
    (m.row d traces r).prefix ++ (m.row d traces r).indices
  ctorArgs : Arrays.readArray d traces (cell r.cur m.ctorArgs) =
    (m.row d traces r).ctorPrefix ++ (m.row d traces r).fields
  closed : closedPair (readExpr d traces (cell r.cur m.subject))
    (readExpr d traces (cell r.cur m.out))

/-- The recursor data of the row, read at a rank below the row's. -/
theorem Cols.recData (h : Rule.Active (m.layout extra inst) params events r)
    (decls : Stuck.RankedDeclarations Γ d events limit) :
    ((81, [cell r.cur m.recursor, cell r.cur (m.pre+4), cell r.cur (m.indices+4),
      cell r.cur m.recRank]), (1 : F)) ∈ events ∧
    (cell r.cur m.recRank).val < (cell r.cur m.rank).val := by
  have dataReq : ((81, [cell r.cur m.recursor, cell r.cur (m.pre+4), cell r.cur (m.indices+4),
      cell r.cur m.recRank]), (1 : F)) ∈ events :=
    request h (cols := [m.recursor, m.pre+4, m.indices+4, m.recRank])
      (Cols.spine_mem (by simp [Cols.spine]))
  exact ⟨dataReq, rankBelow h (gate := c 0) (child := m.recRank)
    (show Rule.smaller m.rank m.recRank ∈ (m.layout extra inst).reqs from
      Cols.spine_mem (by simp [Cols.spine])) h.checked.live (decls.recData dataReq).1⟩

/-- The constructor data of the row, read at a rank below the row's. -/
theorem Cols.ctorData (h : Rule.Active (m.layout extra inst) params events r)
    (decls : Stuck.RankedDeclarations Γ d events limit) :
    ((85, [cell r.cur m.ctor, cell r.cur (m.ctorPrefix+4), cell r.cur (m.fields+4),
      cell r.cur m.ctorRank]), (1 : F)) ∈ events ∧
    (cell r.cur m.ctorRank).val < (cell r.cur m.rank).val := by
  have dataReq : ((85, [cell r.cur m.ctor, cell r.cur (m.ctorPrefix+4), cell r.cur (m.fields+4),
      cell r.cur m.ctorRank]), (1 : F)) ∈ events :=
    request h (cols := [m.ctor, m.ctorPrefix+4, m.fields+4, m.ctorRank])
      (Cols.constructor_mem (by simp [Cols.constructor]))
  exact ⟨dataReq, rankBelow h (gate := c 0) (child := m.ctorRank)
    (show Rule.smaller m.rank m.ctorRank ∈ (m.layout extra inst).reqs from
      Cols.constructor_mem (by simp [Cols.constructor])) h.checked.live (decls.ctorData dataReq).1⟩

/-- The row's own constructor data admits its CtorOf request. -/
theorem Cols.earlierCtor (h : Rule.Active (m.layout extra inst) params events r)
    (decls : Stuck.RankedDeclarations Γ d events limit) :
    EarlierCtor events (cell r.cur m.rank).val (cell r.cur m.ctor) :=
  have ⟨sent, lt⟩ := Cols.ctorData h decls
  ⟨_, _, _, sent, lt⟩

/-- Decode the recursor application: a recursor constant applied to its
prefix, its indices, the major premise and the remaining arguments. -/
theorem Cols.recursorPrefix (h : Rule.Active (m.layout extra inst) params events r)
    (reads : Reads key params pvs heights traces events d Γ (cell r.cur m.rank).val) :
    RecursorRows.Prefix Γ.1 Γ.2 (readExpr d traces (cell r.cur m.subject)) (m.row d traces r) ∧
    Arrays.readArray d traces (cell r.cur m.before) =
      (m.row d traces r).prefix ++ (m.row d traces r).indices ∧
    (cell r.cur (m.through+4)).val =
      (m.row d traces r).prefix.length + (m.row d traces r).indices.length + 1 ∧
    (m.row d traces r).levels.length = (cell r.cur (m.recursor+2)).val := by
  have store := reads.store
  have slotReq := slotRead h (start := m.recursor) (Cols.spine_mem (by simp [Cols.spine]))
  have recKind : cell r.cur (m.recursor+1) = 6 :=
    h.col (v := k 6) (Cols.spine_mem (by simp [Cols.spine]))
  obtain ⟨dataReq, recBelow⟩ := Cols.recData h reads.decls
  have arity := reads.rules.universeCount slotReq dataReq
  rw [recKind] at slotReq
  have kind := reads.decls.kind (kind := .recursorSlot) slotReq (by decide)
  have count : cell r.cur (m.us+4) = cell r.cur (m.recursor+2) :=
    h.col (v := c (m.recursor+2)) (Cols.spine_mem (by simp [Cols.spine]))
  have levelCount := levelsLength h store reads.levelArrays (start := m.us)
    (Cols.spine_mem (by simp [Cols.spine]))
  rw [count] at levelCount
  have spine := reads.spines (request h (cols := [m.subject, m.head, m.args])
    (Cols.spine_mem (by simp [Cols.spine])))
  have head := constRead h store (start := m.head) (Cols.spine_mem (by simp [Cols.spine]))
    (Cols.spine_mem (by simp [Cols.spine]))
  have headSlot : cell r.cur (m.head+2) = cell r.cur m.recursor :=
    h.col (v := c m.recursor) (Cols.spine_mem (by simp [Cols.spine]))
  have headLevels : cell r.cur (m.head+3) = cell r.cur m.us :=
    h.col (v := c m.us) (Cols.spine_mem (by simp [Cols.spine]))
  rw [headSlot, headLevels] at head
  have beforeEq : Arrays.readArray d traces (cell r.cur m.before) =
      Arrays.readArray d traces (cell r.cur m.pre) ++
        Arrays.readArray d traces (cell r.cur m.indices) :=
    reads.concat (request h (cols := [m.pre, m.indices, m.before])
      (Cols.spine_mem (by simp [Cols.spine])))
  have snoc : cell r.cur (m.through+1) = 1 :=
    h.col (v := k 1) (Cols.spine_mem (by simp [Cols.spine]))
  have prior : cell r.cur (m.through+2) = cell r.cur m.before :=
    h.col (v := c m.before) (Cols.spine_mem (by simp [Cols.spine]))
  have entry : cell r.cur (m.through+3) = cell r.cur m.major :=
    h.col (v := c m.major) (Cols.spine_mem (by simp [Cols.spine]))
  have throughRead := arrayRead h store (start := m.through)
    (Cols.spine_mem (by simp [Cols.spine]))
  have throughEq : Arrays.readArray d traces (cell r.cur m.through) =
      Arrays.readArray d traces (cell r.cur m.before) ++
        [readExpr d traces (cell r.cur m.major)] := by
    rcases throughRead.2 with ⟨off, _⟩ | ⟨_, step⟩
    · exact absurd (off.symm.trans snoc) (by decide)
    · rw [step, prior, entry]
  have argsEq : Arrays.readArray d traces (cell r.cur m.args) =
      Arrays.readArray d traces (cell r.cur m.through) ++
        Arrays.readArray d traces (cell r.cur m.tail) :=
    reads.concat (request h (cols := [m.through, m.tail, m.args])
      (Cols.spine_mem (by simp [Cols.spine])))
  have data := (reads.decls.recData dataReq).2 recBelow
  have preLen := arrayLength h store (start := m.pre) (Cols.spine_mem (by simp [Cols.spine]))
  have indicesLen := arrayLength h store (start := m.indices)
    (Cols.spine_mem (by simp [Cols.spine]))
  rw [head, argsEq, throughEq, beforeEq] at spine
  refine ⟨⟨kind, ?_, spine, ?_⟩, beforeEq, ?_, levelCount⟩
  · exact levelCount.trans arity.symm
  · rw [preLen, indicesLen] at data
    exact data
  · rw [throughRead.1.symm, throughEq, beforeEq]
    simp [Cols.row, Nat.add_assoc]

/-- The recursor, the constructor and the rule are public, and the
constructor's slot record has the constructor kind. The slot is the one
whose constructor data the row reads. -/
theorem Cols.public (h : Rule.Active (m.layout extra inst) params events r)
    (reads : Reads key params pvs heights traces events d Γ limit) :
    RecursorRows.Public Γ.1 Γ.2 (m.row d traces r) := by
  have slotReq := slotRead h (start := m.ctor) (Cols.constructor_mem (by simp [Cols.constructor]))
  have ctorKind : cell r.cur (m.ctor+1) = 5 :=
    h.col (v := k 5) (Cols.constructor_mem (by simp [Cols.constructor]))
  rw [ctorKind] at slotReq
  obtain ⟨dataReq, _⟩ := Cols.ctorData h reads.decls
  exact ⟨reads.rules.constructorSlot slotReq dataReq,
    reads.decls.publicSlot (sent h (it := publicSlot m.recursor)
      (Cols.exact_mem (by simp [Cols.exact])) rfl),
    reads.decls.publicSlot (sent h (it := publicSlot m.ctor)
      (Cols.exact_mem (by simp [Cols.exact])) rfl),
    reads.rules.publicExpr (sent h (it := publicExpr m.rhs)
      (Cols.exact_mem (by simp [Cols.exact])) rfl)⟩

/-- Decode the reduced major premise: a constructor constant applied to
its prefix and its fields, with the declared counts. -/
theorem Cols.ctorSpine (h : Rule.Active (m.layout extra inst) params events r)
    (reads : Reads key params pvs heights traces events d Γ (cell r.cur m.rank).val) :
    RecursorRows.CtorSpine (m.row d traces r) ∧
    Arrays.readArray d traces (cell r.cur m.ctorArgs) =
      (m.row d traces r).ctorPrefix ++ (m.row d traces r).fields ∧
    Γ.2.ctorData (m.row d traces r).ctorSlot (m.row d traces r).ctorPrefix.length
      (m.row d traces r).fields.length (cell r.cur m.ctorRank).val := by
  have store := reads.store
  have spine := reads.spines (request h (cols := [m.reduced, m.ctorHead, m.ctorArgs])
    (Cols.constructor_mem (by simp [Cols.constructor])))
  have head := constRead h store (start := m.ctorHead)
    (Cols.constructor_mem (by simp [Cols.constructor]))
    (Cols.constructor_mem (by simp [Cols.constructor]))
  have headSlot : cell r.cur (m.ctorHead+2) = cell r.cur m.ctor :=
    h.col (v := c m.ctor) (Cols.constructor_mem (by simp [Cols.constructor]))
  rw [headSlot] at head
  have argsEq : Arrays.readArray d traces (cell r.cur m.ctorArgs) =
      Arrays.readArray d traces (cell r.cur m.ctorPrefix) ++
        Arrays.readArray d traces (cell r.cur m.fields) :=
    reads.concat (request h (cols := [m.ctorPrefix, m.fields, m.ctorArgs])
      (Cols.constructor_mem (by simp [Cols.constructor])))
  obtain ⟨dataReq, ctorBelow⟩ := Cols.ctorData h reads.decls
  have data := (reads.decls.ctorData dataReq).2 ctorBelow
  rw [arrayLength h store (start := m.ctorPrefix)
      (Cols.constructor_mem (by simp [Cols.constructor])),
    arrayLength h store (start := m.fields)
      (Cols.constructor_mem (by simp [Cols.constructor]))] at data
  rw [head, argsEq] at spine
  exact ⟨spine, argsEq, data⟩

/-- The recursor's declared type at the rank of its record, and its
tail after the binders through the major premise. The ConstType rank is
checked below the row's rank. -/
theorem Cols.recursorType (h : Rule.Active (m.layout extra inst) params events r)
    (reads : Reads key params pvs heights traces events d Γ (cell r.cur m.rank).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur m.rank).val) :
    Γ.1.constType (d.slot (cell r.cur m.recursor)) (cell r.cur (m.recursor+2)).val
      (readExpr d traces (cell r.cur (m.recursor+3))) (cell r.cur m.recRank).val ∧
    PiTail (readExpr d traces (cell r.cur (m.recursor+3))) (cell r.cur (m.through+4)).val
      (readExpr d traces (cell r.cur m.recTail)) := by
  have slotReq := slotRead h (start := m.recursor) (Cols.spine_mem (by simp [Cols.spine]))
  have typeReq : ((24, [cell r.cur m.recursor, cell r.cur (m.recursor+2),
      cell r.cur (m.recursor+3), cell r.cur m.typeRank]), (1 : F)) ∈ events :=
    request h (cols := [m.recursor, m.recursor+2, m.recursor+3, m.typeRank])
      (Cols.constructor_mem (by simp [Cols.constructor]))
  obtain ⟨bound, provider⟩ := Constants.declaration_rank reads.store.batch reads.ranks typeReq
  obtain ⟨lt, earlier⟩ := below h ih (gate := c 0) (child := m.typeRank)
    (show Rule.smaller m.rank m.typeRank ∈ (m.layout extra inst).reqs from
      Cols.constructor_mem (by simp [Cols.constructor])) h.checked.live bound
  obtain ⟨_, _, found⟩ := LiteralTyping.slotRow reads.store.batch slotReq
  have available := reads.constType typeReq found provider lt earlier
  have sameRank : cell r.cur m.typeRank = cell r.cur m.recRank :=
    h.col (v := c m.recRank) (Cols.constructor_mem (by simp [Cols.constructor]))
  rw [sameRank] at available
  exact ⟨available, reads.piTail (request h
    (cols := [m.recursor+3, m.through+4, m.recTail])
    (Cols.constructor_mem (by simp [Cols.constructor])))⟩

/-- The authenticated rule is closed, within the recursor's universe
arity, and applied to the prefix, the fields and the remaining arguments. -/
theorem Cols.fire (h : Rule.Active (m.layout extra inst) params events r)
    (reads : Reads key params pvs heights traces events d Γ (cell r.cur m.rank).val) :
    RecursorRows.Fire Γ.2 (m.row d traces r) (readExpr d traces (cell r.cur m.out)) := by
  have store := reads.store
  have rhsReq := h.expr (i := m.rhs) (Cols.firing_mem (by simp [Cols.firing]))
  obtain ⟨lbr, fvb, lpb, lpbBound⟩ :=
    store.batch.unit_attributes store.expressions store.agrees rhsReq.fields
  have noLoose : cell r.cur (m.rhs+5) = 0 :=
    h.col (v := k 0) (Cols.firing_mem (by simp [Cols.firing]))
  have noFree : cell r.cur (m.rhs+6) = 0 :=
    h.col (v := k 0) (Cols.firing_mem (by simp [Cols.firing]))
  rw [noLoose] at lbr
  rw [noFree] at fvb
  have slotReq := slotRead h (start := m.recursor) (Cols.spine_mem (by simp [Cols.spine]))
  obtain ⟨dataReq, recBelow⟩ := Cols.recData h reads.decls
  have arity := reads.rules.universeCount slotReq dataReq
  have diff := h.checked.splitAt (gate := c 0)
    (value := c (m.recursor+2) +ₑ c (m.rhs+7) *ₑ k (-1)) (lo := m.lpb) (hi := m.lpb+1)
    (Cols.firing_mem (by simp [Cols.firing])) h.checked.live
  have le : (cell r.cur (m.rhs+7)).val ≤ (cell r.cur (m.recursor+2)).val :=
    le28 lpbBound diff (by simp only [total]; grind)
  have lpbLe : Core.exprLpb (readExpr d traces (cell r.cur m.rhs)) ≤
      Γ.2.universeCount (d.slot (cell r.cur m.recursor)) := by
    rw [lpb, arity]
    exact le
  have addressReq : ((28, cell r.cur m.ctor :: L.cols r.cur m.address 8), (1 : F)) ∈ events :=
    request h (cols := m.ctor :: List.range' m.address 8)
      (Cols.firing_mem (by simp [Cols.firing]))
  have hashReq : ((29, cell r.cur m.rhs :: L.cols r.cur m.hash 8), (1 : F)) ∈ events :=
    request h (cols := m.rhs :: List.range' m.hash 8) (Cols.firing_mem (by simp [Cols.firing]))
  have itemReq : ((82, cell r.cur m.recursor :: cell r.cur m.item :: L.cols r.cur m.digest 8),
      (1 : F)) ∈ events :=
    request h (cols := m.recursor :: m.item :: List.range' m.digest 8)
      (Cols.firing_mem (by simp [Cols.firing]))
  have headerReq : ((2, List.replicate 8 0 ++
      (71 :: cell r.cur (m.fields+4) :: List.replicate 6 0) ++ L.cols r.cur m.first 8),
      (1 : F)) ∈ events :=
    sent h (it := m.header) (Cols.exact_mem (by simp [Cols.exact])) rfl
  have addressHash : ((2, L.cols r.cur m.first 8 ++ L.cols r.cur m.address 8 ++
      List.zipWith (· - ·) (L.cols r.cur m.second 8) (L.cols r.cur m.first 8)),
      (1 : F)) ∈ events := by
    have out := sent h (it := m.withAddress) (Cols.exact_mem (by simp [Cols.exact])) rfl
    simpa only [Cols.withAddress, List.map_append, digestCols_total, raw_total] using out
  have ruleHash : ((2, L.cols r.cur m.second 8 ++ L.cols r.cur m.hash 8 ++
      List.zipWith (· - ·) (L.cols r.cur m.digest 8) (L.cols r.cur m.second 8)),
      (1 : F)) ∈ events := by
    have out := sent h (it := m.withHash) (Cols.exact_mem (by simp [Cols.exact])) rfl
    simpa only [Cols.withHash, List.map_append, digestCols_total, raw_total] using out
  have item := reads.rules.recItem (L.cols_length ..) (L.cols_length ..) (L.cols_length ..)
    (L.cols_length ..) (L.cols_length ..) addressReq hashReq headerReq addressHash ruleHash itemReq
    ⟨_, _, _, dataReq, recBelow⟩
  rw [arrayLength h store (start := m.fields)
    (Cols.constructor_mem (by simp [Cols.constructor]))] at item
  have prefixApp := reads.apps (request h (cols := [m.shifted, m.pre, m.prefixApp])
    (Cols.firing_mem (by simp [Cols.firing])))
  have fieldApp := reads.apps (request h (cols := [m.prefixApp, m.fields, m.fieldApp])
    (Cols.firing_mem (by simp [Cols.firing])))
  have out := reads.apps (request h (cols := [m.fieldApp, m.tail, m.out])
    (Cols.firing_mem (by simp [Cols.firing])))
  rw [fieldApp, prefixApp] at out
  have shifted := reads.linst (request h (cols := [m.rhs, m.us, m.shifted])
    (Cols.firing_mem (by simp [Cols.firing])))
  exact ⟨lbr, fvb, lpbLe, item, shifted, out⟩

/-- All shared facts of an active iota row. -/
theorem Cols.facts (h : Rule.Active (m.layout extra inst) params events r)
    (reads : Reads key params pvs heights traces events d Γ (cell r.cur m.rank).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur m.rank).val) :
    Facts Γ m d traces r := by
  obtain ⟨pre, before, depth, arity⟩ := Cols.recursorPrefix h reads
  obtain ⟨ctor, ctorArgs, ctorData⟩ := Cols.ctorSpine h reads
  obtain ⟨constType, piTail⟩ := Cols.recursorType h reads ih
  rw [← arity] at constType
  rw [depth] at piTail
  exact ⟨pre, Cols.public h reads, ctor, Cols.fire h reads, ctorData, constType, piTail, before,
    ctorArgs, h.closed reads.store⟩

end VLean.K.Judgment.Iota
