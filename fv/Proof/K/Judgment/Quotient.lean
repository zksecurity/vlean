import Proof.K.Judgment.Quotient.Premises

/-! Interpretation of the two AIR 211 Red providers for the remaining arm
of judgment induction. Slot kinds, pinned addresses and published types
are observations of the supplied environment. The row supplies the
requests that identify the observed slots and their declaration ranks. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Quotient
open Swirl Core Core.Families Core.QuotientRows Expressions JudgmentRouting
open LevelNorm (eq need on natural)
open Normal (record)
open Application (Store)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " -ₑ " => Swirl.Expr.sub

def checkInventory (key : OracleCircuit) : Bool :=
  checkRows key &&
    (checkApps key && Stuck.checkConcat key && Spine.checkInventory key && Arrays.checkGet key &&
      Arrays.Equality.checkInventory key && Levels.checkAir key &&
      Levels.Predicates.checkInventory key && Constants.checkDeclarationRanks key)

#guard Generated.candidateCircuit.any checkInventory

def checkConcrete (key : OracleCircuit) : IO Unit := do
  unless checkInventory key do
    throw (IO.userError "AIR 211 quotient reduction or helper inventory changed")

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame} {lift : Bool}

local notation "cellAt" => cell r.cur
local notation "exprAt" => readExpr d traces ∘ cell r.cur
local notation "arrayAt" => Arrays.readArray d traces ∘ cell r.cur
local notation "levelArrayAt" => d.readLevels ∘ cell r.cur
local notation "rowCols" => columns lift

private noncomputable def witness (d : Decoders) (traces : List (Option Trace)) (r : Frame)
    (lift : Bool) : Row :=
  let s := columns lift
  let v := cell r.cur
  let expr := readExpr d traces ∘ v
  let array := Arrays.readArray d traces ∘ v
  { elim := d.slot (v s.elim.slot)
    ctor := d.slot (v s.ctor.slot)
    recProvider := (v s.elim.rank).val
    ctorProvider := (v s.ctor.rank).val
    first := d.readLevels (v s.first)
    ctorLevels := d.readLevels (v s.ctorLevels)
    args := array 19
    «prefix» := array s.prefixArgs
    tail := array s.tail
    ctorArgs := array s.ctorArgs
    major := expr s.major.input
    constructorApp := expr s.major.output
    fn := expr s.fn
    x := expr s.representative }

private theorem get_entry (h : Normal.Active params events (member lift) r)
    (store : Store key params pvs heights traces events d) (gets : Arrays.checkGet key = true)
    {a i : Nat} {n : F} (mem : need (rowCols).selector 8 [c a, k n, c i] ∈ (member lift).reads) :
    Get (arrayAt a) n.val (exprAt i) :=
  Arrays.get store.batch store.arrays gets (h.request mem) (readExpr d traces)

private theorem parameters (h : Normal.Active params events (member lift) r)
    (routing : Judgment.Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d) (gets : Arrays.checkGet key = true)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cellAt (rowCols).rank).val) :
    Parameters (DefEq Γ.1 Γ.2) (witness d traces r lift) := by
  refine ⟨exprAt (rowCols).carrier.input, exprAt (rowCols).carrier.output, exprAt (rowCols).relation.input,
    exprAt (rowCols).relation.output, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact get_entry h store gets (n := 0) (by cases lift <;> decide)
  · exact get_entry h store gets (n := 0) (by cases lift <;> decide)
  · exact optional_defeq h routing ih (rowCols).carrier true
      (fun e mem => by cases lift <;> simp only [member, List.mem_append] <;> tauto)
      (by cases lift <;> decide) (by cases lift <;> decide)
  · exact get_entry h store gets (n := 1) (by cases lift <;> decide)
  · exact get_entry h store gets (n := 1) (by cases lift <;> decide)
  · exact optional_defeq h routing ih (rowCols).relation true
      (fun e mem => by cases lift <;> simp only [member, List.mem_append] <;> tauto)
      (by cases lift <;> decide) (by cases lift <;> decide)

private theorem fire (h : Normal.Active params events (member lift) r)
    (routing : Judgment.Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d) (gets : Arrays.checkGet key = true)
    (spines : Spine.ReadsSpine d traces events) (concat : Stuck.ReadsConcat d traces events)
    (apps : ReadsApps d traces events)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cellAt (rowCols).rank).val) :
    Fire (Red Γ.1 Γ.2) (witness d traces r lift) (levelArrayAt ((rowCols).elim.head+3)) (rowCols).prefixLength.val
      (exprAt (rowCols).left) (exprAt (rowCols).right) := by
  have elimSpine := h.spine spines (e := (rowCols).left) (head := (rowCols).elim.head) (args := 19)
    (by cases lift <;> decide)
  have ctorSpine := h.spine spines (e := (rowCols).major.output) (head := (rowCols).ctor.head) (args := (rowCols).ctorArgs)
    (by cases lift <;> decide)
  rw [Normal.const_read store (h.expr (start := (rowCols).elim.head) (by cases lift <;> decide))
    (h.column (rhs := k 3) (by cases lift <;> decide))] at elimSpine
  rw [Normal.const_read store (h.expr (start := (rowCols).ctor.head) (by cases lift <;> decide))
    (h.column (rhs := k 3) (by cases lift <;> decide))] at ctorSpine
  have elimSlot : cellAt ((rowCols).elim.head+2) = cellAt (rowCols).elim.slot :=
    h.column (rhs := c (rowCols).elim.slot) (by cases lift <;> decide)
  have ctorSlot : cellAt ((rowCols).ctor.head+2) = cellAt (rowCols).ctor.slot :=
    h.column (rhs := c (rowCols).ctor.slot) (by cases lift <;> decide)
  have ctorUs : cellAt ((rowCols).ctor.head+3) = cellAt (rowCols).ctorLevels :=
    h.column (rhs := c (rowCols).ctorLevels) (by cases lift <;> decide)
  rw [elimSlot] at elimSpine
  rw [ctorSlot, ctorUs] at ctorSpine
  have prefixLength := (h.arrayLength store (start := (rowCols).prefixArgs) (by cases lift <;> decide)).1
  have prefixSize : cellAt ((rowCols).prefixArgs+4) = (rowCols).prefixLength :=
    h.column (rhs := k (rowCols).prefixLength) (by cases lift <;> decide)
  have ctorLength := (h.arrayLength store (start := (rowCols).ctorArgs) (by cases lift <;> decide)).1
  have ctorSize : cellAt ((rowCols).ctorArgs+4) = 3 :=
    h.column (rhs := k 3) (by cases lift <;> decide)
  have snoc := Stuck.array_snoc h store (start := (rowCols).through) (prior := (rowCols).prefixArgs)
    (entry := (rowCols).major.input) (by cases lift <;> decide)
    (h.column (rhs := k 1) (by cases lift <;> decide))
    (h.column (rhs := c (rowCols).prefixArgs) (by cases lift <;> decide))
    (h.column (rhs := c (rowCols).major.input) (by cases lift <;> decide))
  have split := concat (h.request (message := [c (rowCols).through, c (rowCols).tail, c 19]) (by cases lift <;> decide))
  change arrayAt 19 = arrayAt (rowCols).through ++ arrayAt (rowCols).tail at split
  simp only [Function.comp_apply, snoc] at split
  have app := store.app (h.expr (start := (rowCols).app) (by cases lift <;> decide)).fields
    (h.column (col := (rowCols).app+1) (rhs := k 4) (by cases lift <;> decide))
  have fn : cellAt ((rowCols).app+2) = cellAt (rowCols).fn :=
    h.column (rhs := c (rowCols).fn) (by cases lift <;> decide)
  have arg : cellAt ((rowCols).app+3) = cellAt (rowCols).representative :=
    h.column (rhs := c (rowCols).representative) (by cases lift <;> decide)
  have result := apps (h.request (message := [c (rowCols).app, c (rowCols).tail, c (rowCols).right]) (by cases lift <;> decide))
  change exprAt (rowCols).right = (arrayAt (rowCols).tail).foldl VLean.Expr.app (exprAt (rowCols).app) at result
  change exprAt (rowCols).app = .app (exprAt ((rowCols).app+2)) (exprAt ((rowCols).app+3)) at app
  simp only [Function.comp_apply] at app result
  rw [app, fn, arg] at result
  exact ⟨elimSpine, prefixLength.trans (congrArg Fin.val prefixSize), split,
    get_entry h store gets (n := 3) (by cases lift <;> decide), major_reduces h routing ih,
    ctorSpine, ctorLength.trans (congrArg Fin.val ctorSize),
    get_entry h store gets (n := 2) (by cases lift <;> decide), result⟩

private theorem level_eq (h : Normal.Active params events (member lift) r)
    (store : Store key params pvs heights traces events d)
    (arrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (inventory : Arrays.Equality.checkInventory key = true)
    (norms : Equality.LevelNorms (d.reading traces) events) :
    levelArrayAt (rowCols).first = levelArrayAt (rowCols).ctorLevels ∨
      LevelEqArray (levelArrayAt (rowCols).first) (levelArrayAt (rowCols).ctorLevels) := by
  change d.readLevels (cellAt (rowCols).first) = d.readLevels (cellAt (rowCols).ctorLevels) ∨ _
  by_cases same : cellAt (rowCols).levels.input = cellAt (rowCols).levels.output
  · exact .inl (congrArg d.readLevels (show cellAt (rowCols).first = cellAt (rowCols).ctorLevels from
      by cases lift <;> exact same))
  obtain ⟨_, sent⟩ := optional_request h (rowCols).levels
    (fun e mem => by cases lift <;> simp only [member, List.mem_append] <;> tauto)
    (by cases lift <;> decide : (rowCols).levels.request (rowCols).selector 23 [] ∈ (member lift).reads) same
  have eq := Arrays.Equality.eq_of_request store.batch store.arrays inventory d.readLevel
    (fun req => norms req) sent
  refine .inr ?_
  change LevelEqArray (d.readLevels (cellAt (rowCols).first)) (d.readLevels (cellAt (rowCols).ctorLevels))
  rw [arrays, arrays]
  cases lift <;> exact eq

private theorem first_view (h : Normal.Active params events (member lift) r)
    (store : Store key params pvs heights traces events d) :
    Arrays.View .level traces (cellAt (rowCols).first) (cellAt ((rowCols).first+1))
      (cellAt ((rowCols).first+2)) (cellAt ((rowCols).first+3)) (1 : F) := by
  have sent : ((6, cellAt (rowCols).first :: cellAt ((rowCols).first+1) :: cellAt ((rowCols).first+2) ::
      cellAt ((rowCols).first+3) :: cellAt ((rowCols).first+4) :: L.cols r.cur ((rowCols).first+5) 1), (1 : F)) ∈ events :=
    h.record (by cases lift <;> decide : record (rowCols).selector 6 (rowCols).first 6 ∈ (member lift).reads)
  have size : cellAt ((rowCols).first+4) = 1 := h.column (rhs := k 1) (by cases lift <;> decide)
  rw [size] at sent
  exact Arrays.view store.batch store.arrays sent

private theorem lift_levels (h : Normal.Active params events (member true) r)
    (store : Store key params pvs heights traces events d)
    (arrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel) :
    d.readLevels (cellAt 105) = [d.readLevel (cellAt 108)] ∧
      d.readLevels (cellAt 132) = d.readLevels (cellAt 105) ++ [d.readLevel (cellAt 241)] := by
  have first := first_view h store
  have length : (Arrays.Kind.level.read traces (cellAt 105)).length = 1 := first.length
  have one : Arrays.Kind.level.read traces (cellAt 105) = [cellAt 108] := by
    rcases first.cases with ⟨_, nil⟩ | ⟨_, _, snoc⟩
    · change Arrays.Kind.level.read traces (cellAt 105) = [] at nil
      simp [nil] at length
    · change Arrays.Kind.level.read traces (cellAt 105) =
        Arrays.Kind.level.read traces (cellAt 107) ++ [cellAt 108] at snoc
      rw [snoc] at length ⊢
      have empty : Arrays.Kind.level.read traces (cellAt 107) = [] :=
        List.length_eq_zero_iff.mp (by simpa using length)
      rw [empty, List.nil_append]
  have sent : ((6, [cellAt 132, cellAt 239, cellAt 240, cellAt 241, cellAt 242, cellAt 243]),
      (1 : F)) ∈ events := h.request (bus := 6)
        (message := [c 132, c 239, c 240, c 241, c 242, c 243]) (by decide)
  have tag : cellAt 239 = 1 := h.column (rhs := k 1) (by decide)
  have prefixId : cellAt 240 = cellAt 105 := h.column (rhs := c 105) (by decide)
  rw [tag, prefixId] at sent
  rcases (Arrays.view (b := .level) store.batch store.arrays sent).cases with ⟨bad, _⟩ | ⟨_, _, snoc⟩
  · exact ((by decide : (1 : F) ≠ 0) bad).elim
  · simp only [arrays, one, snoc, List.map_append, List.map_singleton, and_self]

private theorem representative (h : Normal.Active params events (member true) r)
    (store : Store key params pvs heights traces events d) (gets : Arrays.checkGet key = true)
    (level : Levels.checkAir key = true) (pos : Levels.Predicates.checkInventory key = true)
    (reader : d.readLevel = Levels.read traces) (routing : Judgment.Routing key params pvs traces events)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cellAt 234).val) :
    Recursive.representativeCondition (Recursive.Full Γ.1 Γ.2) (witness d traces r true)
      (d.readLevel (cellAt 108)) := by
  obtain ⟨checked, flag⟩ := Stuck.bit h (col := 50) (by decide)
  cases checked
  · have active : cellAt 251 = 1 := by
      have gate := h.poly (e := Stuck.complement 50 -ₑ c 251) (by decide)
      simp only [Stuck.complement, total, show cellAt 50 = 0 from flag, Fin.zero_mul, Fin.add_zero] at gate
      grind
    have sent : ((17, [cellAt 108]), (1 : F)) ∈ events :=
      Stuck.gated_request h (gate := c 251) (bus := 17) (msg := [c 108]) (by decide) active
    rw [reader]
    exact .inl (Levels.Predicates.pos_of_request store.batch level pos sent)
  · have active : cellAt 250 = 1 := by
      have gate : cellAt 50 = cellAt 250 := h.column (rhs := c 250) (by decide)
      exact gate.symm.trans flag
    have sent : ((18, [cellAt 225, cellAt 196, cellAt 252]), (1 : F)) ∈ events :=
      Stuck.gated_request h (gate := c 250) (bus := 18) (msg := [c 225, c 196, c 252]) (by decide) active
    obtain ⟨bound, provider⟩ := routing.ranked (bus := 18) (pre := [cellAt 225, cellAt 196]) (by decide) sent
    refine .inr ⟨exprAt 10, exprAt 196, get_entry h store gets (n := 0) (by decide),
      ih.check (gated_smaller h (gate := c 250) (by decide) active bound) provider, ?_⟩
    intro different
    exact ⟨false, optional_defeq h routing ih repType false
      (fun e mem => by simp only [member, ite_true, List.mem_append]; tauto)
      (by decide) (by decide) different⟩

private theorem ctor_head (h : Normal.Active params events (member lift) r)
    (store : Store key params pvs heights traces events d) (ranks : Constants.checkDeclarationRanks key = true)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cellAt (rowCols).rank).val)
    (types : LiteralTyping.ReadsSlotType Γ.1 d traces events) (pins : ReadsPins params d Γ.1 events)
    (kind : ReadsMkKind Γ.1 d events)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cellAt (rowCols).rank).val) :
    Head Γ.1 (witness d traces r lift).ctor (witness d traces r lift).ctorProvider .mk := by
  have slot : ((7, cellAt (rowCols).ctor.slot :: cellAt ((rowCols).ctor.slot+1) :: L.cols r.cur ((rowCols).ctor.slot+2) 22),
      (1 : F)) ∈ events := h.record (by cases lift <;> decide :
        record (rowCols).selector 7 (rowCols).ctor.slot 24 ∈ (member lift).reads)
  have tag : cellAt ((rowCols).ctor.slot+1) = 8 := h.column (rhs := k 8) (by cases lift <;> decide)
  rw [tag] at slot
  have pin : LiteralTyping.ReadsPin params d events Γ.1 (rowCols).ctor.pin
      (fun i => Γ.1.quotAddress i = some .mk) := by cases lift <;> exact pins.constructorPin
  have meaning := (rowCols).ctor.declaration h store ranks decl types pin ih
    (by cases lift <;> decide) (by cases lift <;> decide)
    (by cases lift <;> decide) (by cases lift <;> decide)
  exact ⟨kind slot meaning.2, meaning.1, by cases lift <;> exact meaning.2⟩

private theorem elim_head (h : Normal.Active params events (member lift) r)
    (store : Store key params pvs heights traces events d) (ranks : Constants.checkDeclarationRanks key = true)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cellAt (rowCols).rank).val)
    (types : LiteralTyping.ReadsSlotType Γ.1 d traces events) (pins : ReadsPins params d Γ.1 events)
    (reads : Stuck.ReadsDeclarations Γ d events)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cellAt (rowCols).rank).val) :
    Head Γ.1 (witness d traces r lift).elim (witness d traces r lift).recProvider
      (if lift then .lift else .ind) := by
  have slot : ((7, cellAt (rowCols).elim.slot :: cellAt ((rowCols).elim.slot+1) :: L.cols r.cur ((rowCols).elim.slot+2) 22),
      (1 : F)) ∈ events := h.record (by cases lift <;> decide :
        record (rowCols).selector 7 (rowCols).elim.slot 24 ∈ (member lift).reads)
  have tag : cellAt ((rowCols).elim.slot+1) = (rowCols).elim.tag :=
    h.column (rhs := k (rowCols).elim.tag) (by cases lift <;> decide)
  rw [tag] at slot
  have pin : LiteralTyping.ReadsPin params d events Γ.1 (rowCols).elim.pin
      (fun i => Γ.1.quotAddress i = some (if lift then .lift else .ind)) := by
    cases lift
    · exact pins.ind
    · exact pins.lift
  have meaning := (rowCols).elim.declaration h store ranks decl types pin ih
    (by cases lift <;> decide) (by cases lift <;> decide)
    (by cases lift <;> decide) (by cases lift <;> decide)
  refine ⟨reads.kind slot ?_, meaning.1, ?_⟩
  · cases lift <;> decide
  · cases lift <;> exact meaning.2

private theorem red_active (h : Normal.Active params events (member lift) r)
    (inventory : checkInventory key = true)
    (routing : Judgment.Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d)
    (arrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (reader : d.readLevel = Levels.read traces)
    (norms : Equality.LevelNorms (d.reading traces) events)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cellAt (rowCols).rank).val)
    (types : LiteralTyping.ReadsSlotType Γ.1 d traces events) (pins : ReadsPins params d Γ.1 events)
    (reads : Stuck.ReadsDeclarations Γ d events) (mkKind : ReadsMkKind Γ.1 d events)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cellAt (rowCols).rank).val) :
    Red Γ.1 Γ.2 (exprAt (rowCols).left) (exprAt (rowCols).right) := by
  simp only [checkInventory, Bool.and_eq_true] at inventory
  obtain ⟨_, helpers⟩ := inventory
  obtain ⟨⟨⟨⟨⟨⟨⟨apps, concat⟩, spines⟩, gets⟩, levelEq⟩, level⟩, pos⟩, ranks⟩ := helpers
  have paramsEq := parameters h routing store gets ih
  have fires := fire h routing store gets (Spine.readsSpine store spines)
    (Stuck.readsConcat store concat) (readsApps store apps) ih
  have levelEq := level_eq h store arrays levelEq norms
  have elim := elim_head h store ranks decl types pins reads ih
  have ctor := ctor_head h store ranks decl types pins mkKind ih
  have closedPair : closedPair (exprAt (rowCols).left) (exprAt (rowCols).right) :=
    ⟨Stuck.closed h store (by cases lift <;> decide) (by cases lift <;> decide),
      Stuck.closed h store (by cases lift <;> decide) (by cases lift <;> decide)⟩
  cases lift
  · have first : (witness d traces r false).first.length = 1 := by
      change (d.readLevels (cellAt 102)).length = 1
      rw [arrays, List.length_map]
      exact (first_view h store).length
    have us : cellAt 129 = cellAt 102 := h.column (rhs := c 102) (by decide)
    change Fire _ _ (d.readLevels (cellAt 129)) 4 _ _ at fires
    rw [us] at fires
    exact .step _ (.ind (.red_quot_ind _ _ _ elim ctor first levelEq paramsEq fires closedPair))
      (fun _ premise => premise)
  · obtain ⟨first, us⟩ := lift_levels h store arrays
    change Fire _ _ (d.readLevels (cellAt 132)) 5 _ _ at fires
    rw [us] at fires
    exact .step _ (.lift (.red_quot_lift _ _ _ _ _ elim ctor first levelEq paramsEq fires
      (representative h store gets level pos reader routing ih) closedPair)) (fun _ premise => premise)

/-- Dispatch the AIR 211 case of `Remaining.red`. Both selectors use only
the existing declaration interface and judgments strictly below `rank`.
The Pos, Get, Apps, Concat, Spine and LevelEqArray requests are interpreted
from checked inventories. -/
theorem red_quotient_row {route : Route} {a : Air} {trace : Trace} {pv : Array F}
    {j : Nat} {out : List Event} {x y rank : F}
    (inventory : checkInventory key = true)
    (routing : Judgment.Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d)
    (arrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (reader : d.readLevel = Levels.read traces)
    (norms : Equality.LevelNorms (d.reading traces) events)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ rank.val)
    (types : LiteralTyping.ReadsSlotType Γ.1 d traces events) (pins : ReadsPins params d Γ.1 events)
    (reads : Stuck.ReadsDeclarations Γ d events) (mkKind : ReadsMkKind Γ.1 d events)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 [x,y,rank])
    (selected : route.air = 211) :
    Red Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  have rows : checkRows key = true := by
    simp only [checkInventory, Bool.and_eq_true] at inventory
    exact inventory.1
  obtain ⟨lift, h, rfl, rfl, rfl⟩ := active_of_provider routing rows provider selected
  exact red_active h inventory routing store arrays reader norms decl types pins reads mkKind ih

end VLean.K.Judgment.Quotient
