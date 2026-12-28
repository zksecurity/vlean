import Proof.K.Nested.Recursor.Rule

/-! NpRecOk: one stream recursor against the generated one. The ten rules
share their entries and checks and differ in the case of the class. -/

set_option autoImplicit false
namespace VLean.K.Nested.Recursor
open Swirl Expressions Core Core.Families.Nested Core.Families.Nested.PublicCheck
open Judgment.Normal (Active provider_of_request)
open Shift (readTerm readTerms)
open Typing (levelNames Request GeneratedScope Typed)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {b first : F} {p : PublicBlock} {w : RelaxedWitness}
  {source : Environment} {S₃ S₄ : StageBundle}

/-- The clauses `streamTyped`, `generatedTypes`, `recursorK`, `ruleShapes`,
`majorsFire` and `streamTypes` of the relaxed certificate at recursor `r`,
with class index `i`, class `M` and generated type `t`. -/
structure RecordOk (source : Environment) (S₃ S₄ : StageBundle) (p : PublicBlock) (w : RelaxedWitness)
    (r i : Nat) (rc : RecursorRecord) (M : ConLeche.TargetMajor) (t : ConLeche.Expr) : Prop where
  streamTyped : ∃ u, S₃.infer source 0 (encode (recursorFormals p.original) rc.constant.type) (.sort u)
  target : min r p.original.members.length = M.member.getD p.original.members.length
  parameters : p.recPrefix = w.gen.nP + w.gen.slots.length
  indices : rc.numIndices = M.nIdx
  generated : ConLeche.classGenRecTy w.gen i = some t
  bound : t.looseBVarsBounded 0 = true
  noFvar : t.hasFvar = false
  defined : t.allLevelParamsDefined (recursorFormals p.original) = true
  typed : ∃ u, S₃.infer source 0 t (.sort u)
  compared : S₃.compare 0 (encode (recursorFormals p.original) rc.constant.type) t
  recursorK : ConLeche.recKExpected (shape p w.sort) M = false
  ruleCount : rc.rules.length = M.ctors.length
  ruleShapes : ShapePrefix p w r rc.rules.length
  major : ConLeche.streamNestedOk (encode (recursorFormals p.original) rc.constant.type)
    (p.recPrefix + rc.numIndices) p.recPrefix (ConLeche.generatedFire M p.recPrefix) = true
  streamType : encode (recursorFormals p.original) rc.constant.type = t ∨
    RecTypeAt source S₄ (recursorFormals p.original) (p.recPrefix + rc.numIndices + 1)
      (encode (recursorFormals p.original) rc.constant.type) t

private theorem pred_val {x : F} {t : Nat} (code : t + 1 = x.val) : (-1 + x).val = t := by
  have positive : (1 : F) ≤ x := Fin.le_def.mpr (by rw [← code]; exact Nat.succ_le_succ (Nat.zero_le t))
  rw [show -1 + x = x - 1 by grind, Fin.sub_val_of_le positive, ← code]
  rfl

private theorem member_some {o : Option Nat} {x : F} (code : memberCode o = x.val) (nonzero : x ≠ 0) :
    o = some (-1 + x).val := by
  cases o with
  | none => exact (nonzero (Fin.ext code.symm)).elim
  | some t => rw [pred_val code]

/-- The case conditions of a row select the target and refuse the K flag. -/
private theorem case_of_live (set : Setting key params pvs heights traces events d b first p w)
    {sel : Nat} {q : Case} {same : Bool} {row : Frame}
    (live : Active params events (recRow sel q same) row)
    (hb : cell row.cur 27 = b) (hfirst : cell row.cur 95 = first) {M : ConLeche.TargetMajor}
    (isClass : w.classes[(cell row.cur 92).val]? = some M)
    (code : memberCode M.member = (cell row.cur 80).val) (ctors : M.ctors.length = (cell row.cur 83).val)
    (size : p.original.members.length = (cell row.cur 122).val)
    (prop : (shape p w.sort).isProp = true ↔ cell row.cur 119 = 1) :
    (cell row.cur (216 + q.shift)).val = M.member.getD p.original.members.length ∧
      ConLeche.recKExpected (shape p w.sort) M = false := by
  have zero {e : Swirl.Expr} (mem : e ∈ q.zeros sel) : e ∈ (recRow sel q same).zeros :=
    List.mem_append_left _ (List.mem_append_right _ mem)
  have single (one : cell row.cur 83 = 1) : ∃ x, M.ctors = [x] :=
    List.length_eq_one_iff.mp (by rw [ctors, one]; rfl)
  cases q with
  | outside =>
    have off : cell row.cur 80 = 0 := live.poly (e := c 80) (zero (by simp [Case.zeros, recRow, member]))
    have target : cell row.cur 216 = cell row.cur 122 :=
      live.column (rhs := c 122) (zero (by simp [Case.zeros, recRow, member]))
    have none : M.member = none := by
      cases member : M.member with
      | none => rfl
      | some t => rw [member, off] at code; exact (Nat.succ_ne_zero t code).elim
    simp only [Case.shift, Nat.add_zero, target, none, Option.getD_none, size, ConLeche.recKExpected,
      and_self]
  | many =>
    have some_member := member_some code (nonzero_of_live live (value := c 80) (bit := 230)
      fun z hz => zero (List.mem_append_left _ (List.mem_append_left _ hz)))
    have several := nonzero_of_live live (value := k (-1) +ₑ c 83) (bit := 232)
      fun z hz => zero (List.mem_append_right _ hz)
    have target : cell row.cur 216 = -1 + cell row.cur 80 :=
      live.column (rhs := k (-1) +ₑ c 80) (zero (by simp [Case.zeros, recRow, member]))
    refine ⟨by simp only [Case.shift, Nat.add_zero, target, some_member, Option.getD_some], ?_⟩
    unfold ConLeche.recKExpected
    split
    · next only =>
      refine (several ?_).elim
      have one : cell row.cur 83 = 1 := Fin.ext (by rw [← ctors, only]; rfl)
      simp only [total, one]
      decide
    · rfl
  | members =>
    have some_member := member_some code (nonzero_of_live live (value := c 80) (bit := 230)
      fun z hz => zero (List.mem_append_left _ (List.mem_append_left _ hz)))
    have several := nonzero_of_live live (value := k (-1) +ₑ c 122) (bit := 232)
      fun z hz => zero (List.mem_append_right _ hz)
    have target : cell row.cur 216 = -1 + cell row.cur 80 :=
      live.column (rhs := k (-1) +ₑ c 80) (zero (by simp [Case.zeros, recRow, member]))
    refine ⟨by simp only [Case.shift, Nat.add_zero, target, some_member, Option.getD_some], ?_⟩
    have notOne : (shape p w.sort).k ≠ 1 := by
      intro one
      rw [shape_k, size] at one
      refine several ?_
      simp only [total, show cell row.cur 122 = 1 from Fin.ext one]
      decide
    unfold ConLeche.recKExpected
    split <;> simp [notOne]
  | prop =>
    have some_member := member_some code (nonzero_of_live live (value := c 80) (bit := 230)
      fun z hz => zero (List.mem_append_left _ hz))
    have target : cell row.cur 216 = -1 + cell row.cur 80 :=
      live.column (rhs := k (-1) +ₑ c 80) (zero (by simp [Case.zeros, recRow, member]))
    have off : cell row.cur 119 = 0 := live.poly (e := c 119) (zero (by simp [Case.zeros, recRow, member]))
    refine ⟨by simp only [Case.shift, Nat.add_zero, target, some_member, Option.getD_some], ?_⟩
    have notProp : (shape p w.sort).isProp = false := by
      rw [off] at prop
      exact Bool.eq_false_iff.mpr fun yes => (by decide : (0 : F) ≠ 1) (prop.mp yes)
    unfold ConLeche.recKExpected
    split <;> simp [notProp]
  | fields =>
    have some_member := member_some code (nonzero_of_live live (value := c 80) (bit := 257)
      fun z hz => zero (List.mem_append_left _ (List.mem_append_left _ hz)))
    have several := nonzero_of_live live (value := c 183) (bit := 259)
      fun z hz => zero (List.mem_append_right _ hz)
    have target : cell row.cur 243 = -1 + cell row.cur 80 :=
      live.column (rhs := k (-1) +ₑ c 80) (zero (by simp [Case.zeros, recRow, member]))
    have entry := live.request (bus := 233) (message := [c 27, c 95, c 92, k 0, c 186, c 183])
      (by simp [recRow, member, Case.reads])
    simp only [List.map_cons, List.map_nil, total, hb, hfirst] at entry
    obtain ⟨M', x, isClass', atCtor, _, fields⟩ := set.entries.classCtors entry
    cases Option.some.inj (isClass'.symm.trans isClass)
    refine ⟨by simp only [Case.shift, target, some_member, Option.getD_some], ?_⟩
    unfold ConLeche.recKExpected
    split
    · next only =>
      rw [only] at atCtor
      cases Option.some.inj atCtor
      have fieldful : x.2 ≠ 0 := fun none => several (Fin.ext (fields.symm.trans none))
      simp [fieldful]
    · rfl

/-- The entries and the generated type's scope at any of the ten rows. -/
private structure RowFacts (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (p : PublicBlock) (w : RelaxedWitness) (ty gty : F) (r i : Nat) (rc : RecursorRecord)
    (M : ConLeche.TargetMajor) : Prop where
  atRec : p.recursors[r]? = some rc
  atClass : w.read.recCls[r]? = some i
  isClass : w.classes[i]? = some M
  type : rc.constant.type = readExpr d traces ty
  atType : w.gtys[r]? = some (readTerm (levelNames p.original.large) d traces gty)
  closed : ClosedTerm p (readExpr d traces gty)

private theorem facts_of_live (set : Setting key params pvs heights traces events d b first p w)
    {sel : Nat} {q : Case} {same : Bool} {row : Frame}
    (live : Active params events (recRow sel q same) row)
    (hb : cell row.cur 27 = b) (hfirst : cell row.cur 95 = first) :
    ∃ rc M, RowFacts events d traces p w (cell row.cur (219 + q.shift)) (cell row.cur 110)
        (cell row.cur (189 + q.shift)).val (cell row.cur 92).val rc M ∧
      min (cell row.cur (189 + q.shift)).val p.original.members.length =
        M.member.getD p.original.members.length ∧
      ConLeche.recKExpected (shape p w.sort) M = false ∧
      p.recPrefix = w.gen.nP + w.gen.slots.length ∧ rc.numIndices = M.nIdx ∧
      rc.rules.length = M.ctors.length ∧ rc.rules.length = (cell row.cur (186 + q.shift)).val := by
  have ask {bus : Nat} {message : List Swirl.Expr}
      (mem : LevelNorm.need sel bus message ∈ recReads sel q.shift) :
      Request events bus (message.map (total params row)) :=
    live.request (List.mem_append_left _ (List.mem_append_left _ mem))
  have zero {e : Swirl.Expr} (mem : e ∈ recZeros sel q.shift) : e ∈ (recRow sel q same).zeros :=
    List.mem_append_left _ (List.mem_append_left _ mem)
  have small {col : Nat} (mem : col ∈ recNaturals q.shift) : (cell row.cur col).val < 2 ^ 28 :=
    live.natBound (List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _ mem)))
  have recursor := ask (bus := 228) (message := [c 27, c 95, c (189 + q.shift), c (192 + q.shift),
    c (183 + q.shift), c (216 + q.shift), c (186 + q.shift), c (219 + q.shift), c 92, c 110])
    (by simp [recReads])
  have header := ask (bus := 222) (message := [c 27, c 95, c 155, c 152, c 137, c 125, c 122, c 140,
    c 128, c 146, c 131, c 134, c 143, c 149, c 158, c 164, c 119, c 161]) (by simp [recReads])
  have cls := ask (bus := 232) (message := [c 27, c 95, c 92, c 50, c 74, c 34, c 89, c 86, c 80, c 83,
    c 41]) (by simp [recReads])
  have bound := ask (bus := 194) (message := [c 110, k 0]) (by simp [recReads])
  have noFvar := ask (bus := 195) (message := [c 110]) (by simp [recReads])
  have range := ask (bus := 190) (message := [c 110, k 0, c 125 +ₑ c 152]) (by simp [recReads])
  simp only [List.map_cons, List.map_nil, total, hb, hfirst] at recursor header cls bound noFvar range
  obtain ⟨rc, _, atRec, type, indices, ruleCount, target, atClass, _⟩ := set.entries.recursors recursor
  obtain ⟨_, _, _, _, atType⟩ := set.block.recursors recursor
  obtain ⟨universes, parameters, isLarge⟩ := set.block.header header
  obtain ⟨size, _, _, slots, _, before, prop⟩ := set.entries.header header
  obtain ⟨M, isClass, _, _, nIdx, code, ctors⟩ := set.entries.classes cls
  have closed := set.closed (small (by simp [recNaturals])) (small (by simp [recNaturals])) universes
    isLarge bound noFvar range
  obtain ⟨selected, refused⟩ := case_of_live set live hb hfirst isClass code ctors size prop
  have stem : cell row.cur 158 = cell row.cur 137 + cell row.cur 146 :=
    live.column (rhs := c 137 +ₑ c 146) (zero (by simp [recZeros, recRow, member]))
  have width : cell row.cur (186 + q.shift) = cell row.cur 83 :=
    live.column (rhs := c 83) (zero (by simp [recZeros, recRow, member]))
  have extent := live.poly (e := (c 158 +ₑ c (183 + q.shift)) -ₑ (c 86 +ₑ c 158))
    (zero (by simp [recZeros, recRow, member]))
  have sameIndices : cell row.cur (183 + q.shift) = cell row.cur 86 := by
    simp only [total] at extent
    grind
  refine ⟨rc, M, ⟨atRec, atClass, isClass, type, ?_, closed⟩, target.trans selected, refused, ?_, ?_, ?_,
    ruleCount⟩
  · rw [atType]
    exact congrArg some closed.encoded.symm
  · rw [before, stem, val_add_small (small (by simp [recNaturals])) (small (by simp [recNaturals])),
      ← parameters, ← slots, set.shaped.parameters, set.shaped.slots]
  · rw [indices, sameIndices, nIdx]
  · rw [ruleCount, width, ctors]

private theorem recMembers_cases {m : LevelNorm.Member} (among : m ∈ recMembers) :
    ∃ sel q same, m = recRow sel q same := by
  simp only [recMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, _, rfl⟩

private theorem recRow_of_request (set : Setting key params pvs heights traces events d b first p w)
    {r : F} (sent : Request events 374 [b, first, r]) :
    ∃ sel q same row, Active params events (recRow sel q same) row ∧ cell row.cur 27 = b ∧
      cell row.cur 95 = first ∧ cell row.cur (189 + q.shift) = r := by
  obtain ⟨m, among, row, live, message⟩ :=
    provider_of_request set.store.batch (checkedBus set.checked (bus := 374) (rows := recMembers)
      (by simp [buses])) (by decide) sent
  obtain ⟨sel, q, same, rfl⟩ := recMembers_cases among
  change [cell row.cur 27, cell row.cur 95, cell row.cur (189 + q.shift)] = _ at message
  simp only [List.cons.injEq, and_true] at message
  exact ⟨sel, q, same, row, live, message⟩

/-- A unit NpRecOk request bounds the universe names of the generated type.
No typing judgment is used, so this supplies the scope that the last view
needs. -/
theorem generatedScope_of_request (set : Setting key params pvs heights traces events d b first p w)
    {r : F} (sent : Request events 374 [b, first, r]) :
    ∃ t, w.gtys[r.val]? = some t ∧ t.allLevelParamsDefined (recursorFormals p.original) = true := by
  obtain ⟨sel, q, same, row, live, hb, hfirst, rfl⟩ := recRow_of_request set sent
  obtain ⟨rc, M, facts, _⟩ := facts_of_live set live hb hfirst
  exact ⟨_, facts.atType, facts.closed.defined⟩

/-- A unit NpRecOk request establishes every clause of the certificate at
that recursor. -/
theorem npRecOk_of_request (set : Setting key params pvs heights traces events d b first p w)
    (generated : GeneratedScope p w)
    (typed₃ : Typed events d traces b first 3 source p.original.large S₃)
    (typed₄ : Typed events d traces b first 4 source p.original.large S₄)
    {r : F} (sent : Request events 374 [b, first, r]) :
    ∃ rc i M t, p.recursors[r.val]? = some rc ∧ w.read.recCls[r.val]? = some i ∧
      w.classes[i]? = some M ∧ w.gtys[r.val]? = some t ∧
      RecordOk source S₃ S₄ p w r.val i rc M t := by
  obtain ⟨sel, q, same, row, live, hb, hfirst, rfl⟩ := recRow_of_request set sent
  obtain ⟨rc, M, facts, target, refused, parameters, indices, ruleCount, count⟩ :=
    facts_of_live set live hb hfirst
  have ask {bus : Nat} {message : List Swirl.Expr}
      (mem : LevelNorm.need sel bus message ∈ recReads sel q.shift) :
      Request events bus (message.map (total params row)) :=
    live.request (List.mem_append_left _ (List.mem_append_left _ mem))
  have zero {e : Swirl.Expr} (mem : e ∈ recZeros sel q.shift) : e ∈ (recRow sel q same).zeros :=
    List.mem_append_left _ (List.mem_append_left _ mem)
  have inferS := ask (bus := 253) (message := [c 27, c 95, k 3, c 171, k 0, c (219 + q.shift), c 174])
    (by simp [recReads])
  have inferG := ask (bus := 253) (message := [c 27, c 95, k 3, c 98, k 0, c 110, c 101])
    (by simp [recReads])
  have compared := ask (bus := 267) (message := [c 27, c 95, k 3, k 0, c (219 + q.shift), c 110])
    (by simp [recReads])
  have computed := ask (bus := 365) (message := [c 27, c 95, c 92, c 110]) (by simp [recReads])
  have shapes := ask (bus := 376) (message := [c 27, c 95, c (189 + q.shift), c (186 + q.shift)])
    (by simp [recReads])
  have nested := ask (bus := 378) (message := [c 27, c 95, c (189 + q.shift)]) (by simp [recReads])
  simp only [List.map_cons, List.map_nil, total, hb, hfirst] at inferS inferG compared computed shapes nested
  obtain ⟨u, sortS⟩ := sort_at set.store live (levelNames p.original.large) (start := 174)
    (List.mem_append_left _ (List.mem_append_left _ (by simp [recReads, recRow, member])))
    (zero (by simp [recZeros, recRow, member]))
  obtain ⟨v, sortG⟩ := sort_at set.store live (levelNames p.original.large) (start := 101)
    (List.mem_append_left _ (List.mem_append_left _ (by simp [recReads, recRow, member])))
    (zero (by simp [recZeros, recRow, member]))
  have streamType : encode (recursorFormals p.original) rc.constant.type =
      readTerm (levelNames p.original.large) d traces (cell row.cur 110) ∨
      RecTypeAt source S₄ (recursorFormals p.original) (p.recPrefix + rc.numIndices + 1)
        (encode (recursorFormals p.original) rc.constant.type)
        (readTerm (levelNames p.original.large) d traces (cell row.cur 110)) := by
    cases same with
    | true =>
      have id : cell row.cur (219 + q.shift) = cell row.cur 110 :=
        live.column (rhs := c 110) (by simp [recRow, member])
      left
      rw [facts.type, id]
      exact facts.closed.encoded.symm
    | false =>
      have agree := live.request (bus := 379) (message := [c 27, c 95, c (189 + q.shift)])
        (by simp [recRow, member])
      simp only [List.map_cons, List.map_nil, total, hb, hfirst] at agree
      exact .inr (npRecTy_of_request set generated typed₄ agree rc _ facts.atRec facts.atType)
  have type_eq : readTerm (levelNames p.original.large) d traces (cell row.cur (219 + q.shift)) =
      encode (recursorFormals p.original) rc.constant.type := by
    have defined : (encode (recursorFormals p.original) rc.constant.type).allLevelParamsDefined
        (recursorFormals p.original) = true := by
      rcases streamType with same | agree
      · rw [same]
        exact facts.closed.defined
      · exact agree.closed.2.2.2
    rw [← stored_eq defined, stored, facts.type]
  have typeS := typed₃.infer inferS
  have typeG := typed₃.infer inferG
  have equal := typed₃.compare compared
  rw [type_eq, sortS] at typeS
  rw [sortG] at typeG
  rw [type_eq] at equal
  refine ⟨rc, _, M, _, facts.atRec, facts.atClass, facts.isClass, facts.atType, ?_⟩
  exact {
    streamTyped := ⟨u, typeS⟩
    target := target
    parameters := parameters
    indices := indices
    generated := set.generator.type computed
    bound := facts.closed.bound
    noFvar := facts.closed.noFvar
    defined := facts.closed.defined
    typed := ⟨v, typeG⟩
    compared := equal
    recursorK := refused
    ruleCount := ruleCount
    ruleShapes := count ▸ npShape_of_request set shapes
    major := by
      have fires := npNestedOk_of_request set nested rc _ M facts.atRec facts.atClass facts.isClass
      rwa [stored, facts.type, show CoreSoundness.term (levelNames p.original.large) id
        (readExpr d traces (cell row.cur (219 + q.shift))) = _ from type_eq] at fires
    streamType := streamType }

end VLean.K.Nested.Recursor
