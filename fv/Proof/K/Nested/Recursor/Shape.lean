import Proof.K.Nested.Recursor.Common

/-! NpShape, NpKeys and NpNestedOk: the rules of a stream recursor against the
constructors of its class, their distinct constructors, and its major premise. -/

set_option autoImplicit false
namespace VLean.K.Nested.Recursor
open Swirl Expressions Core Core.Families.Nested Core.Families.Nested.PublicCheck
open Judgment.Normal (Active provider_of_request)
open CoreSoundness (Names term)
open Shift (readTerm readTerms)
open Typing (levelNames Request)
open Occur (kind_of_live)
open scoped Occur

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {b first : F} {p : PublicBlock} {w : RelaxedWitness}

/-- `NpShape(r, n)`: the first `n` rules of recursor `r` name the first `n`
constructors of its class, with their field counts. -/
def ShapePrefix (p : PublicBlock) (w : RelaxedWitness) (r n : Nat) : Prop :=
  ∀ rc i M, p.recursors[r]? = some rc → w.read.recCls[r]? = some i → w.classes[i]? = some M →
    ∀ j < n, ∃ row x, rc.rules[j]? = some row ∧ M.ctors[j]? = some x ∧
      indexNames.constant row.ctor = x.1.name ∧ row.numFields = x.2

theorem npShape_of_request (set : Setting key params pvs heights traces events d b first p w)
    {r n : F} (sent : Request events 376 [b, first, r, n]) : ShapePrefix p w r.val n.val := by
  induction size : n.val using Nat.strong_induction_on generalizing n with
  | ind _ ih =>
    obtain ⟨m, among, row, live, message⟩ :=
      provider_of_request set.store.batch (checkedBus set.checked (bus := 376) (rows := shapeMembers)
        (by simp [buses])) (by decide) sent
    simp only [shapeMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _, _] = _ at message
      simp only [total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl⟩ := message
      subst size
    · intro _ _ _ _ _ _ j lt
      exact (Nat.not_lt_zero j lt).elim
    · have next := valAddOne (live.natBound (col := 82) (by decide))
      have earlier := ih _ (by omega : (cell row.cur 82).val < _)
        (live.request (bus := 376) (message := [c 27, c 61, c 94, c 82]) (by decide)) rfl
      obtain ⟨rc, entry, _, atRec, atRule, ctor, fields, _⟩ := set.entries.rules (live.request (bus := 229)
        (message := [c 27, c 61, c 94, c 82, c 37, c 91, c 97, c 64]) (by decide))
      obtain ⟨_, _, _, _, _, _, _, atClass, _⟩ := set.entries.recursors (live.request (bus := 228)
        (message := [c 27, c 61, c 94, c 106, c 85, c 130, c 88, c 133, c 34, c 73]) (by decide))
      obtain ⟨M, x, isClass, atCtor, name, count⟩ := set.entries.classCtors (live.request (bus := 233)
        (message := [c 27, c 61, c 34, c 82, c 37, c 91]) (by decide))
      intro rc' i M' atRec' atClass' isClass' j lt
      rw [next] at lt
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with before | rfl
      · exact earlier rc' i M' atRec' atClass' isClass' j before
      · cases Option.some.inj (atRec'.symm.trans atRec)
        cases Option.some.inj (atClass'.symm.trans atClass)
        cases Option.some.inj (isClass'.symm.trans isClass)
        exact ⟨entry, x, atRule, atCtor, by rw [ctor, name], by rw [fields, count]⟩

/-- `NpKeys(r, j, n)`: the constructor of rule `j` differs from the
constructors of the first `n` rules. -/
def KeysPrefix (p : PublicBlock) (r j n : Nat) : Prop :=
  ∀ rc row, p.recursors[r]? = some rc → rc.rules[j]? = some row →
    ∀ i < n, ∃ other, rc.rules[i]? = some other ∧ row.ctor ≠ other.ctor

theorem npKeys_of_request (set : Setting key params pvs heights traces events d b first p w)
    (ids : ConstructorIds events d b first) {r j n : F} (sent : Request events 377 [b, first, r, j, n]) :
    KeysPrefix p r.val j.val n.val := by
  induction size : n.val using Nat.strong_induction_on generalizing n with
  | ind _ ih =>
    obtain ⟨m, among, row, live, message⟩ :=
      provider_of_request set.store.batch (checkedBus set.checked (bus := 377) (rows := keysMembers)
        (by simp [buses])) (by decide) sent
    simp only [keysMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _, _, _] = _ at message
      simp only [total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := message
      subst size
    · intro _ _ _ _ i lt
      exact (Nat.not_lt_zero i lt).elim
    · have next := valAddOne (live.natBound (col := 106) (by decide))
      have earlier := ih _ (by omega : (cell row.cur 106).val < _)
        (live.request (bus := 377) (message := [c 27, c 82, c 115, c 103, c 106]) (by decide)) rfl
      have ownEntry := live.request (bus := 229)
        (message := [c 27, c 82, c 115, c 103, c 34, c 109, c 118, c 85]) (by decide)
      have otherEntry := live.request (bus := 229)
        (message := [c 27, c 82, c 115, c 106, c 58, c 112, c 127, c 94]) (by decide)
      obtain ⟨rc, own, _, atRec, atRule, ctor, _⟩ := set.entries.rules ownEntry
      obtain ⟨rc₂, other, _, atRec₂, atRule₂, ctor₂, _⟩ := set.entries.rules otherEntry
      have different := nonzero_of_live live (value := c 34 +ₑ (c 58 *ₑ k (-1))) (bit := 136) (by decide)
      have ownSlot := live.record (bus := 7) (start := 34) (width := 24) (by decide)
      have otherSlot := live.record (bus := 7) (start := 58) (width := 24) (by decide)
      cases Option.some.inj (atRec₂.symm.trans atRec)
      intro rc' own' atRec' atRule' i lt
      rw [next] at lt
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with before | rfl
      · exact earlier rc' own' atRec' atRule' i before
      · cases Option.some.inj (atRec'.symm.trans atRec)
        cases Option.some.inj (atRule'.symm.trans atRule)
        refine ⟨other, atRule₂, fun same => different ?_⟩
        rw [ctor, ctor₂] at same
        have id : cell row.cur 34 = cell row.cur 58 :=
          ids ownEntry otherEntry ownSlot otherSlot same
        simp only [total, id]
        grind

/-- `NpNestedOk(r)`: the major premise of the stored type has the firing mode
of the class. -/
def MajorFires (p : PublicBlock) (w : RelaxedWitness) (r : Nat) : Prop :=
  ∀ rc i M, p.recursors[r]? = some rc → w.read.recCls[r]? = some i → w.classes[i]? = some M →
    ConLeche.streamNestedOk (stored p rc.constant.type) (p.recPrefix + rc.numIndices) p.recPrefix
      (ConLeche.generatedFire M p.recPrefix) = true

theorem npNestedOk_of_request (set : Setting key params pvs heights traces events d b first p w)
    {r : F} (sent : Request events 378 [b, first, r]) : MajorFires p w r.val := by
  obtain ⟨m, among, row, live, message⟩ :=
    provider_of_request set.store.batch (checkedBus set.checked (bus := 378) (rows := nestedMembers)
      (by simp [buses])) (by decide) sent
  simp only [nestedMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  all_goals
    change [_, _, _] = _ at message
    simp only [total, List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl⟩ := message
    intro rc i M atRec atClass isClass
  · obtain ⟨_, _, _, _, _, _, _, atClass', _⟩ := set.entries.recursors (live.request (bus := 228)
      (message := [c 27, c 95, c 113, c 116, c 107, c 140, c 110, c 143, c 92, c 98]) (by decide))
    obtain ⟨M', isClass', _, _, _, code, _⟩ := set.entries.classes (live.request (bus := 232)
      (message := [c 27, c 95, c 92, c 50, c 74, c 34, c 89, c 86, c 80, c 83, c 41]) (by decide))
    cases Option.some.inj (atClass'.symm.trans atClass)
    cases Option.some.inj (isClass'.symm.trans isClass)
    have inside := nonzero_of_live live (value := c 80) (bit := 152) (by decide)
    have some_member : ∃ t, M.member = some t := by
      cases member : M.member with
      | none =>
        rw [member] at code
        exact (inside (Fin.ext code.symm)).elim
      | some t => exact ⟨t, rfl⟩
    obtain ⟨t, member⟩ := some_member
    simp [ConLeche.generatedFire, member, ConLeche.streamNestedOk]
  · obtain ⟨rc', _, atRec', type, indices, _, _, atClass', _⟩ := set.entries.recursors
      (live.request (bus := 228)
        (message := [c 34, c 134, c 240, c 243, c 220, c 267, c 223, c 270, c 115, c 137]) (by decide))
    obtain ⟨M', isClass', levels, pins, _, code, _⟩ := set.entries.classes (live.request (bus := 232)
      (message := [c 34, c 134, c 115, c 73, c 97, c 57, c 112, c 109, c 103, c 106, c 64]) (by decide))
    obtain ⟨_, _, _, _, _, before, _⟩ := set.entries.header (live.request (bus := 222)
      (message := [c 34, c 134, c 182, c 179, c 164, c 152, c 149, c 167, c 155, c 173, c 158, c 161,
        c 170, c 176, c 185, c 191, c 146, c 188]) (by decide))
    cases Option.some.inj (atRec'.symm.trans atRec)
    cases Option.some.inj (atClass'.symm.trans atClass)
    cases Option.some.inj (isClass'.symm.trans isClass)
    simp only [total] at type indices levels pins code before
    rw [show cell row.cur 103 = 0 from live.poly (e := c 103) (by decide)] at code
    have member : M.member = none := by
      cases member : M.member with
      | none => rfl
      | some t => rw [member] at code; exact (Nat.succ_ne_zero t code).elim
    have store := set.store
    have sum := val_add_small (live.natBound (col := 185) (by decide)) (live.natBound (col := 220) (by decide))
    have abstracted := npMapAbstract_of_request set.store set.helpers (levelNames p.original.large)
      (live.request (bus := 175) (message := [k 6, c 185, k 0, k 0, c 127, c 207, c 57, c 226]) (by decide))
    have lifted := npMapLift_of_request set.store set.helpers (levelNames p.original.large)
      (live.request (bus := 175) (message := [k 2, c 220, k 0, k 0, c 127, c 207, c 226, c 213]) (by decide))
    have strip := Tele.npStrip_of_request set.store set.helpers.strip set.helpers.concat
      (levelNames p.original.large)
      (live.request (bus := 199) (message := [c 270, c 185 +ₑ c 220, c 233, c 41]) (by decide))
    have bvars := (Tele.npBvarSeq_of_request set.store set.helpers.bvarSeq (levelNames p.original.large)
      (live.request (bus := 205) (message := [c 50, c 220]) (by decide))).2
    have length := (Occur.array_length set.store live (start := 50) (by decide)).1
    have joined := Judgment.Stuck.readsConcat set.store set.helpers.concat
      (live.request (bus := 60) (message := [c 213, c 50, c 27]) (by decide))
    have spine := CoreSoundness.spineAgreement (levelNames p.original.large) id _ _ _
      (Spine.readsSpine set.store set.helpers.spine
        (live.request (bus := 15) (message := [c 118, c 198, c 27]) (by decide)))
    rw [show cell row.cur (50 + 4) = cell row.cur 220 from
      live.column (col := 54) (rhs := c 220) (by decide)] at length
    simp only [total] at abstracted lifted strip bvars joined spine
    rw [List.length_map, length] at bvars
    rw [sum, ← before, ← indices] at strip
    read_node 6 at 41 with store, live as body
    read_node 3 at 198 with store, live as head
    rw [show cell row.cur 43 = cell row.cur 118 from live.column (col := 43) (rhs := c 118) (by decide)] at body
    rw [show cell row.cur 201 = cell row.cur 97 from live.column (col := 201) (rhs := c 97) (by decide)] at head
    have zero : (0 : F).val = 0 := rfl
    simp only [ConLeche.generatedFire, member, ConLeche.auxRuleFire, ConLeche.streamNestedOk]
    rw [stored, type, show term (levelNames p.original.large) id
      (readExpr d traces (cell row.cur 270)) = readTerm (levelNames p.original.large) d traces
        (cell row.cur 270) from rfl, strip]
    simp only [readTerm, body, term]
    rw [head] at spine
    simp only [term] at spine
    simp only [spine.1, spine.2]
    rw [zero] at abstracted lifted
    have args : (Arrays.readArray d traces (cell row.cur 27)).map (term (levelNames p.original.large) id) =
        readTerms (levelNames p.original.large) d traces (cell row.cur 213) ++
          readTerms (levelNames p.original.large) d traces (cell row.cur 50) := by
      rw [joined, List.map_append]
    rw [args, levels, pins, Nat.add_sub_cancel_left, indices, before, lifted, abstracted, bvars]
    simp

end VLean.K.Nested.Recursor
