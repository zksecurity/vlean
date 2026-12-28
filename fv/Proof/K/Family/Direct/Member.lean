import Proof.K.Family.Direct.Shape
import Proof.K.Family.Direct.Rules
import Spec.Rules.Families.RecursiveDirect

/-! The member of a direct block, from the row and its finished constructor
loop. The row fixes the former, the motive, the major premise, the result and
the flags. The loop fixes the constructors and their minor premises, and the
rows on bus 151 give the equations. -/

set_option autoImplicit false
namespace VLean.K.Family.Direct
open Swirl J0 Core Core.Families
open Expressions hiding childDifference
open Judgment.Normal (Active)
open Judgment.Application (Store)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The staged context of the checks on the recursor: the fixed columns of
the block and the types of all its entries. -/
abbrev staged (roles : Roles) (Γ : Context) (b : Block) : Context :=
  withTypes (withColumns Γ b roles) b roles b.entries

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {t : Kind} {r : Frame} {d : Decoders} {name : Digest → ConLeche.Name} {log : Log}
  {annotations : Nat → Option Nat} {roles : Roles} {Γ Δ : Context}
  {cs : List Record} {minors : List VLean.Expr}

/-- The constructor array of the row has one entry for each constructor. -/
theorem count_eq (store : Store key params pvs heights traces events d)
    (h : Active params events (rule t) r)
    (loop : Loop annotations Δ d traces events log (site t r) cs minors) :
    (cell r.cur 36).val = cs.length ∧ cs.length < 2 ^ 28 := by
  obtain ⟨length, bound⟩ := h.arrayLength store (start := 32) (by cases t <;> decide)
  have entries := loop.entries
  change Arrays.readArray d traces (cell r.cur 32) = _ at entries
  rw [entries, List.length_map] at length
  exact ⟨length.symm, length ▸ bound⟩

/-- There is at least one constructor. -/
theorem nonempty (h : Active params events (rule t) r) (count : (cell r.cur 36).val = cs.length) :
    0 < cs.length := by
  have bound := h.bound (s := ⟨c t.selector, k (-1) +ₑ c 36, 102, 103⟩) (by cases t <;> decide) h.live
  rw [← count]
  refine Nat.pos_of_ne_zero fun zero => ?_
  have eq : cell r.cur 36 = 0 := Fin.ext zero
  simp only [total, eq] at bound
  exact absurd bound (by decide)

/-- A proposition eliminates into every sort when it has one constructor. -/
theorem large_eq (h : Active params events (rule .prop) r)
    (count : (cell r.cur 36).val = cs.length) : isLarge .prop r = (cs.length == 1) := by
  have test := h.test (value := k (-1) +ₑ c 36) (bit := 104) (inverse := 105) (by decide)
  simp only [total] at test
  by_cases one : cs.length = 1
  · have eq : cell r.cur 36 = 1 := Fin.ext (count.trans one)
    have on : cell r.cur 104 = 1 := test.trans (ite_eq_left (by rw [eq]; decide))
    simp [isLarge, on, one]
  · have ne : -1 + cell r.cur 36 ≠ 0 := fun zero => one (by
      have eq : cell r.cur 36 = 1 := by grind
      rw [← count, eq]
      rfl)
    have off : cell r.cur 104 = 0 := test.trans (ite_eq_right ne)
    simp [isLarge, off, one]

/-- The block is recursive if a constructor of the loop is. -/
theorem recursive_eq (loop : Loop annotations Δ d traces events log (site t r) cs minors) :
    (block d traces name t r cs).recursive = cs.any (·.form.isRecursive) := by
  have flag := loop.recursive
  change cell r.cur (204 + t.early) = _ at flag
  change decide (cell r.cur (204 + t.early) = 1) = _
  rw [flag]
  cases cs.any (·.form.isRecursive) <;> simp

/-- The K flag: only a nonrecursive proposition with large elimination has it. -/
theorem isK_eq (h : Active params events (rule t) r)
    (loop : Loop annotations Δ d traces events log (site t r) cs minors) :
    (member d traces name t r cs).isK = match t with
      | .positive => false
      | .prop => isLarge .prop r && !cs.any (·.form.isRecursive) := by
  cases t with
  | positive => exact decide_eq_false (by change ¬(0 : F) = 1; decide)
  | prop =>
    have flag := loop.recursive
    change cell r.cur 206 = _ at flag
    have eq := h.poly (e := c 104 *ₑ (k 1 +ₑ c 206 *ₑ k (-1)) -ₑ c 207) (by decide)
    have large := largeFlag_eq h
    change cell r.cur 104 = _ at large
    change decide (cell r.cur 207 = 1) = _
    simp only [total] at eq
    rw [flag, large] at eq
    have value : cell r.cur 207 = (if isLarge .prop r then 1 else 0) *
        (1 + (if cs.any (·.form.isRecursive) then 1 else 0) * -1) := by grind
    rw [value]
    change _ = (isLarge .prop r && !cs.any (·.form.isRecursive))
    generalize isLarge .prop r = large
    generalize cs.any (·.form.isRecursive) = recursive
    revert large recursive
    decide

/-- The K flag of the row's message is a bit, the K flag of the member. -/
theorem hashK_eq (h : Active params events (rule t) r)
    (loop : Loop annotations Δ d traces events log (site t r) cs minors) :
    (site t r).hashK = if (member d traces name t r cs).isK then 1 else 0 := by
  cases t with
  | positive => rfl
  | prop =>
    have flag := loop.recursive
    change cell r.cur 206 = _ at flag
    have eq := h.poly (e := c 104 *ₑ (k 1 +ₑ c 206 *ₑ k (-1)) -ₑ c 207) (by decide)
    have large := largeFlag_eq h
    change cell r.cur 104 = _ at large
    change cell r.cur 207 = if decide (cell r.cur 207 = 1) then 1 else 0
    simp only [total] at eq
    rw [flag, large] at eq
    have value : cell r.cur 207 = (if isLarge .prop r then 1 else 0) *
        (1 + (if cs.any (·.form.isRecursive) then 1 else 0) * -1) := by grind
    rw [value]
    generalize isLarge .prop r = large
    generalize cs.any (·.form.isRecursive) = recursive
    revert large recursive
    decide

/-- The recursor's type has the shape of a direct recursor over the loop's
minor premises, and its own type is a sort in the staged context. -/
theorem recursorShape (batch : Batch key params pvs heights traces events)
    (store : Store key params pvs heights traces events d)
    (levels : d.readLevel = Levels.read traces) (arrays : d.readLevels = Arrays.readLevels traces)
    (level : Levels.checkAir key = true)
    (levelParams : Nested.HeaderRest.checkLevelParams key = true)
    (ranks : Ranks key params pvs traces events t r) (h : Active params events (rule t) r)
    (loop : Loop annotations Δ d traces events log (site t r) cs minors)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 97).val) :
    DirectRecursorShape Γ (block d traces name t r cs) (member d traces name t r cs) minors where
  minorCount := by simpa [member] using loop.minorCount
  typeShape := by
    obtain ⟨count, small⟩ := count_eq store h loop
    obtain ⟨motive, telescope⟩ := loop.telescope
    change readExpr d traces (cell r.cur 51) =
      .pi motive (minors.foldr VLean.Expr.pi (readExpr d traces (cell r.cur (171 + t.early)))) at telescope
    have pi := recursor_pi store h
    rw [telescope, result_read (name := name) batch store arrays level levelParams h count small] at pi
    rw [← motive_read (name := name) (cs := cs) batch store levels arrays level levelParams h,
      ← (VLean.Expr.pi.inj pi).1, ← result_read (name := name) batch store arrays level levelParams h
        count small]
    exact telescope
  formed := by
    have checked := ih.check ranks.checkBefore ranks.check
    simp only [Decoders.reading, recursor_sort store h] at checked
    exact ⟨_, checked⟩

/-- One constructor of the loop satisfies the direct rule. The flag is that
of the constructor. -/
theorem constructor_of_step (batch : Batch key params pvs heights traces events)
    (store : Store key params pvs heights traces events d)
    (arrays : d.readLevels = Arrays.readLevels traces) (level : Levels.checkAir key = true)
    (levelParams : Nested.HeaderRest.checkLevelParams key = true)
    (equations : checkEquations key = true) (ops : Operations d traces events)
    (routing : Judgment.Routing key params pvs traces events)
    (h : Active params events (rule t) r)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 97).val)
    {j : Nat} {x : Record} {minor : VLean.Expr}
    (step : Step annotations Δ d traces events log (site t r) cs.length j x minor) :
    DirectRecursiveConstructor annotations Δ Γ (block d traces name t r cs)
      (member d traces name t r cs) (d.readLevel (cell r.cur (105 + t.early))) j
      (constructor d traces name x) minor x.form.isRecursive := by
  obtain ⟨us, bound⟩ := levels_read batch store.arrays level levelParams h
  have major := major_read (name := name) (cs := cs) batch store arrays level levelParams h
  have entry := step.entry _ major
  have head := recursor_head (name := name) (cs := cs) batch store arrays level levelParams h bound
  have type := step.type
  have minorEq := step.minor
  have body := step.body
  have count : (member d traces name t r cs).ctors.length = cs.length := by simp [member]
  change _ = x.form.type _ (.const (d.slot (cell r.cur 8)) (d.readLevels (cell r.cur 42))) at type
  change _ = x.form.minor _ (readExpr d traces (cell r.cur (121 + t.early))) _ _ at minorEq
  change LamPrefix (readExpr d traces (cell r.cur 51)) _ _ (x.form.body _
    (readExpr d traces (cell r.cur (121 + t.early))) (readExpr d traces (cell r.cur 72)) _ _) at body
  rw [arrays, us] at type
  rw [major, entry] at minorEq
  rw [major, head, ← count] at body
  have equation : ∃ prefixVars fields openedRhs, DirectEquation Γ (block d traces name t r cs)
      (member d traces name t r cs) (constructor d traces name x) prefixVars fields openedRhs := by
    obtain ⟨n, fields, isCount, isFields, sent⟩ := step.rule
    exact equation_of_request store equations ops routing ih (le_refl _) sent
      (isCount.trans count.symm) isFields head entry rfl
  cases form : x.form with
  | nullary =>
    rw [form] at type minorEq body
    exact .ordinary ⟨⟨none, .nullary (by simp [constructor, form, Form.numFields]) type, minorEq, body⟩,
      equation⟩
  | recursive =>
    rw [form] at type minorEq body
    exact .recursive (by simp [constructor, form, Form.numFields]) type minorEq body equation
  | field domain shifted =>
    rw [form] at type minorEq body
    have field := step.field domain shifted form
    obtain ⟨pos, u, sort, leq⟩ := field.sorted _ (former_sort store h)
    exact .ordinary ⟨⟨some _, .field (readExpr d traces domain) (readExpr d traces shifted)
      (by simp [constructor, form, Form.numFields]) type field.closed field.independent
      ⟨u, sort, leq⟩ field.bare pos (field.shift _ major), minorEq, body⟩, equation⟩

/-- Position `j` of the member's constructors is record `j` of the loop. -/
theorem record_at {j : Nat} {ctor : Constructor}
    (found : (member d traces name t r cs).ctors[j]? = some ctor) :
    ∃ x, cs[j]? = some x ∧ constructor d traces name x = ctor := by
  simpa [member] using found

section
variable (batch : Batch key params pvs heights traces events)
  (store : Store key params pvs heights traces events d)
  (levels : d.readLevel = Levels.read traces) (arrays : d.readLevels = Arrays.readLevels traces)
  (level : Levels.checkAir key = true) (predicates : Levels.Predicates.checkInventory key = true)
  (levelParams : Nested.HeaderRest.checkLevelParams key = true)
  (equations : checkEquations key = true) (ops : Operations d traces events)
  (routing : Judgment.Routing key params pvs traces events)
  (ranks : Ranks key params pvs traces events t r) (h : Active params events (rule t) r)

include batch store levels arrays level predicates levelParams equations ops routing ranks h

/-- A loop without a recursive constructor gives the nonrecursive member. -/
theorem direct_member
    (loop : Loop annotations (withColumns Γ (block d traces name t r cs) roles) d traces events log
      (site t r) cs minors)
    (ih : Point.Below key params pvs traces events (d.reading traces)
      (staged roles Γ (block d traces name t r cs)) (cell r.cur 97).val)
    (plain : cs.any (·.form.isRecursive) = false) :
    DirectMember roles annotations (withColumns Γ (block d traces name t r cs) roles)
      (block d traces name t r cs) (member d traces name t r cs) where
  single := rfl
  noParams := rfl
  noIndices := rfl
  nonrecursive := (recursive_eq loop).trans plain
  nonempty := by
    simpa [member] using nonempty h (count_eq store h loop).1
  shape := by
    refine ⟨_, minors, former_sort store h, ?_,
      recursorShape batch store levels arrays level levelParams ranks h loop ih, ?_⟩
    · have sort := former_level batch level predicates h
      have isK := isK_eq (name := name) h loop
      have count := (count_eq store h loop).1
      rw [levels]
      cases t with
      | positive => exact .inl ⟨sort, rfl, isK⟩
      | prop =>
        refine .inr ⟨sort, ?_, ?_⟩
        · simpa [block, member] using large_eq h count
        · rw [isK, plain]
          simp [block]
    · intro j ctor minor atCtor atMinor
      obtain ⟨x, found, rfl⟩ := record_at atCtor
      have built := constructor_of_step (name := name) (cs := cs) batch store arrays level levelParams
        equations ops routing h ih (loop.step j x minor found atMinor)
      have off : x.form.isRecursive = false :=
        Bool.eq_false_iff.mpr (List.any_eq_false.mp plain x (List.mem_of_getElem? found))
      rw [off] at built
      cases built with
      | ordinary step => exact step

/-- A loop with a recursive constructor gives the recursive member. -/
theorem direct_recursive_member
    (loop : Loop annotations (withColumns Γ (block d traces name t r cs) roles) d traces events log
      (site t r) cs minors)
    (ih : Point.Below key params pvs traces events (d.reading traces)
      (staged roles Γ (block d traces name t r cs)) (cell r.cur 97).val)
    (recursive : cs.any (·.form.isRecursive) = true) :
    DirectRecursiveMember roles annotations (withColumns Γ (block d traces name t r cs) roles)
      (block d traces name t r cs) (member d traces name t r cs) where
  single := rfl
  noParams := rfl
  noIndices := rfl
  nonempty := by
    simpa [member] using nonempty h (count_eq store h loop).1
  recursive := (recursive_eq loop).trans recursive
  noK := by
    rw [isK_eq h loop, recursive]
    cases t <;> simp
  shape := by
    refine ⟨_, minors, cs.map (·.form.isRecursive), former_sort store h, ?_,
      recursorShape batch store levels arrays level levelParams ranks h loop ih, ?_, ?_, ?_⟩
    · have sort := former_level batch level predicates h
      have count := (count_eq store h loop).1
      rw [levels]
      cases t with
      | positive => exact .inl ⟨sort, rfl⟩
      | prop => exact .inr ⟨sort, by simpa [block, member] using large_eq h count⟩
    · simp [member]
    · rw [List.any_map]
      exact recursive
    · intro j ctor minor flag atCtor atMinor atFlag
      obtain ⟨x, found, rfl⟩ := record_at atCtor
      have flagEq : x.form.isRecursive = flag := by simpa [found] using atFlag
      exact flagEq ▸ constructor_of_step (name := name) (cs := cs) batch store arrays level levelParams
        equations ops routing h ih (loop.step j x minor found atMinor)

end

/-- The slot store closes every type of the block under the universe count
of its entry. -/
theorem types_closed (slots : Slot.checkInventory key = true)
    (batch : Batch key params pvs heights traces events)
    (store : Store key params pvs heights traces events d)
    (h : Active params events (rule t) r) (bound : (cell r.cur 10).val < 2 ^ 28)
    (loop : Loop annotations Δ d traces events log (site t r) cs minors) :
    ∀ e ∈ (block d traces name t r cs).entries, Closed e.universes e.constant.type := by
  obtain ⟨_, balance, boundary⟩ := batch.balance
  have reads := batch.slotReading store.expressions store.agrees
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  obtain ⟨_, ⟨_, _, formerSent⟩, ⟨_, _, recursorSent⟩⟩ := requested_of_active h
  have former := (Slot.closure_of_lookup layout slots batch.evaluation balance boundary batch.bounds
    formerSent).1.closed reads rfl
  have recursor := (Slot.closure_of_lookup layout slots batch.evaluation balance boundary batch.bounds
    recursorSent).1.closed reads rfl
  change Closed (cell r.cur 50).val _ at recursor
  rw [recursor_arity h bound] at recursor
  intro e mem
  rw [entries_eq] at mem
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
    List.mem_map] at mem
  rcases mem with rfl | ⟨⟨ctor, j⟩, found, rfl⟩ | rfl
  · exact former
  · obtain ⟨x, atRecord, rfl⟩ := record_at (t := t) (r := r)
      (List.mem_zipIdx_iff_getElem?.mp found)
    have some : ∃ minor, minors[j]? = some minor := by
      have lt := (List.getElem?_eq_some_iff.mp atRecord).1
      exact ⟨_, List.getElem?_eq_getElem (loop.minorCount ▸ lt)⟩
    obtain ⟨minor, atMinor⟩ := some
    exact (Slot.closure_of_lookup layout slots batch.evaluation balance boundary batch.bounds
      (loop.step j x minor atRecord atMinor).slot).1.closed reads rfl
  · exact recursor

end VLean.K.Family.Direct
