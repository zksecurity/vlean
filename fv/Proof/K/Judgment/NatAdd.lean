import Proof.K.Judgment.NatAdd.Rows
import Proof.K.Judgment.NatAdd.Chain
import Proof.K.Judgment.Constants

/-! The AIR 161 case of `Judgment.Remaining.red`. All four operand
edges and the declaration edge descend below the provider's rank. -/

set_option autoImplicit false
namespace VLean.K.Judgment.NatAdd
open Swirl Core Core.Families Core.Primitive Expressions JudgmentRouting
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The slot at the signed `Nat.add` address, once it publishes a type.
This is the only additional environment observation of AIR 161. -/
def ReadsAddPin (params : Array F) (d : Decoders) (env : Environment)
    (events : List Event) : Prop :=
  LiteralTyping.ReadsPin params d events env addPin fun slot => env.natOpClass slot = 1

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame}

private theorem optional_read (h : Rule.Active layout params events r)
    (routing : Routing key params pvs traces events)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 124).val)
    (o : OptionalRead) (mem : ∀ req ∈ o.requirements, req ∈ layout.reqs) :
    (cell r.cur o.input ≠ cell r.cur o.output →
      Red Γ.1 Γ.2 (readExpr d traces (cell r.cur o.input)) (readExpr d traces (cell r.cur o.output))) := by
  intro different
  have test := h.checked.zeroTestAt (gate := c 0) (value := o.difference)
    (bit := o.bit) (inverse := o.bit+1)
    (fun q hq => mem q (List.mem_append_right _ hq)) h.checked.live
  have nz : total #[] r o.difference ≠ 0 := by
    simp only [OptionalRead.difference, total]
    grind
  have bit := test.2 nz
  have zero := h.checked.zeroAt (poly := c 0 *ₑ (k 1 +ₑ c o.bit *ₑ k (-1)) -ₑ c (o.bit+2))
    (mem _ (by simp [OptionalRead.requirements]))
  have enabled : cell r.cur (o.bit+2) = 1 := by
    simp only [total, h.checked.live, bit, Fin.one_mul, Fin.zero_mul, Fin.add_zero] at zero
    grind
  have sent := h.checked.requestAt (bus := 20) (cols := [o.input, o.output, o.bit+3])
    (gate := c (o.bit+2)) (mem _ (by simp [OptionalRead.requirements])) enabled
  obtain ⟨bound, provider⟩ := routing.ranked (bus := 20)
    (pre := [cell r.cur o.input, cell r.cur o.output]) (by decide) sent
  have split := h.checked.splitAt (gate := c (o.bit+2)) (value := Rule.gap 124 (o.bit+3))
    (lo := o.bit+4) (hi := o.bit+5) (mem _ (by simp [OptionalRead.requirements])) enabled
  have rankBound : (cell r.cur 124).val < 2 ^ 28 := h.rank
  exact ih.red (Range.lt28 bound rankBound split (by simp only [Rule.gap, total]; grind)).1 provider

private def operandFlags (r : Frame) (argument literal : OptionalRead) : ReadFlags :=
  ⟨decide (cell r.cur argument.input ≠ cell r.cur argument.output),
   decide (cell r.cur literal.input ≠ cell r.cur literal.output)⟩

private theorem operand (h : Rule.Active layout params events r)
    (routing : Routing key params pvs traces events)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 124).val)
    (argument literal : OptionalRead) (same : argument.output = literal.output)
    (argMem : ∀ req ∈ argument.requirements, req ∈ layout.reqs)
    (litMem : ∀ req ∈ literal.requirements, req ∈ layout.reqs) :
    let a := readExpr d traces (cell r.cur argument.input)
    let l := readExpr d traces (cell r.cur literal.input)
    let w := readExpr d traces (cell r.cur argument.output)
    (operandFlags r argument literal).steps (Red Γ.1 Γ.2) a l w ∧
    (operandFlags r argument literal).skips a l w := by
  constructor
  · intro which on
    cases which
    · exact optional_read h routing ih argument argMem (of_decide_eq_true on)
    · rw [same]
      exact optional_read h routing ih literal litMem (of_decide_eq_true on)
  · intro which off
    cases which
    · exact congrArg (readExpr d traces) (Classical.not_not.mp (of_decide_eq_false off))
    · rw [same]
      exact congrArg (readExpr d traces) (Classical.not_not.mp (of_decide_eq_false off))

private theorem subject (h : Rule.Active layout params events r)
    (store : Application.Store key params pvs heights traces events d)
    (levels : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel) :
    readExpr d traces (cell r.cur 79) =
      app₂ (d.slot (cell r.cur 55)) (readExpr d traces (cell r.cur 19))
        (readExpr d traces (cell r.cur 37)) := by
  let v := cell r.cur
  have outer := store.app (h.expr (i := 79) (by decide)).fields
    (h.col (i := 80) (v := k 4) (by decide))
  have inner := store.app (h.expr (i := 97) (by decide)).fields
    (h.col (i := 98) (v := k 4) (by decide))
  obtain ⟨row, eq, tag, slot, us⟩ := store.read_ctor (h.expr (i := 106) (by decide)).fields
  have levelReq := h.checked.requestAt (bus := 6) (cols := 109 :: List.range' 129 5)
    (gate := c 0) (by decide) h.checked.live
  have nil : v 129 = 0 := h.col (i := 129) (v := k 0) (by decide)
  have empty : d.readLevels (v 109) = [] := by
    rcases (Arrays.view (b := .level) store.batch store.arrays levelReq).cases with
      ⟨_, none⟩ | ⟨one, _⟩
    · rw [levels, none, List.map_nil]
    · change v 129 = 1 at one
      rw [nil] at one
      exact absurd one (by decide)
  have headTag : v 107 = 3 := h.col (v := k 3) (by decide)
  have headSlot : v 108 = v 55 := h.col (v := c 55) (by decide)
  change cell row 9 = v 107 at tag
  change cell row 10 = v 108 at slot
  change cell row 11 = v 109 at us
  have head : readExpr d traces (v 106) = .const (d.slot (v 55)) [] := by
    simpa [construct, tag, slot, us, headTag, headSlot, empty] using eq
  have outerFn : v 81 = v 97 := h.col (v := c 97) (by decide)
  have outerArg : v 82 = v 37 := h.col (v := c 37) (by decide)
  have innerFn : v 99 = v 106 := h.col (v := c 106) (by decide)
  have innerArg : v 100 = v 19 := h.col (v := c 19) (by decide)
  change readExpr d traces (v 79) = .app (readExpr d traces (v 81)) (readExpr d traces (v 82)) at outer
  change readExpr d traces (v 97) = .app (readExpr d traces (v 99)) (readExpr d traces (v 100)) at inner
  rw [outer, outerFn, outerArg, inner, innerFn, innerArg, head]
  rfl

private theorem declaration (h : Rule.Active layout params events r)
    (store : Application.Store key params pvs heights traces events d)
    (inventory : Constants.checkDeclarationRanks key = true)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 124).val)
    (pin : ReadsAddPin params d Γ.1 events)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 124).val) :
    Γ.1.constType (d.slot (cell r.cur 55)) 0 (readExpr d traces (cell r.cur 115))
      (cell r.cur 134).val ∧ Γ.1.natOpClass (d.slot (cell r.cur 55)) = 1 := by
  let v := cell r.cur
  have sent : ((24, [v 55, 0, v 115, v 134]), (1 : F)) ∈ events := by
    simpa only [emit, declarationRequest, List.map_cons, List.map_nil, total, h.checked.live]
      using h.extra declarationRequest (by decide)
  have address : ((28, v 55 :: ExportCore.paramDigest params addPin), (1 : F)) ∈ events := by
    simpa only [emit, addressRequest, List.map_cons, LiteralTyping.pinned, List.map_map,
      Function.comp_def, total, h.checked.live, ExportCore.paramDigest]
      using h.extra addressRequest (by decide)
  have slot := h.checked.requestAt (bus := 7) (cols := List.range' 55 24)
    (gate := c 0) (by decide) h.checked.live
  change ((7, v 55 :: L.cols r.cur 56 23), (1 : F)) ∈ events at slot
  obtain ⟨_, _, found⟩ := LiteralTyping.slotRow store.batch slot
  obtain ⟨bound, provider⟩ := Constants.declaration_rank store.batch inventory sent
  have split := h.checked.splitAt (gate := c 0) (value := Rule.gap 124 134)
    (lo := 135) (hi := 136) (by decide) h.checked.live
  have rankBound : (v 124).val < 2 ^ 28 := h.rank
  have lt := (Range.lt28 bound rankBound split (by simp only [Rule.gap, total]; grind)).1
  have available := decl sent found provider lt
    ⟨fun lower => ih.check (lower.trans lt), fun lower => ih.infer (lower.trans lt),
      fun lower => ih.red (lower.trans lt), fun lower => ih.defeq (lower.trans lt)⟩
  exact ⟨available, pin.read address available⟩

def checkInventory (key : OracleCircuit) : Bool :=
  checkRow key && checkChain key && Constants.checkDeclarationRanks key

/-- AIR 161 reduces the application of the pinned addition constant.
Its result bound and addition certificate come from the actual unit
requests on buses 102 and 96. This row issues no Stuck request. -/
theorem red_nat_add_row {route : Route} {a : Air} {trace : Trace} {pv : Array F}
    {j : Nat} {out : List Event} {x y rank : F} {log : J0.Log} {base : Decoders}
    (inventory : checkInventory key = true)
    (routing : Routing key params pvs traces events)
    (store : Application.Store key params pvs heights traces events (Literals.decoders key params events base))
    (literals : Literals.checkInventory key = true)
    (bounded : Literals.Bounded.checkInventory key = true)
    (commit : ClosedExpr.checkCommitInventory key = true)
    (compress : UnitCompressLogged log events) (good : ¬J0.Bad log)
    (levels : ∀ i, (Literals.decoders key params events base).readLevels i =
      (Arrays.Kind.level.read traces i).map (Literals.decoders key params events base).readLevel)
    (pin : ReadsAddPin params (Literals.decoders key params events base) Γ.1 events)
    (decl : Constants.ReadsConstType key params pvs traces events
      (Literals.decoders key params events base) Γ rank.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 [x,y,rank])
    (selected : route.air = 161)
    (ih : Point.Below key params pvs traces events
      ((Literals.decoders key params events base).reading traces) Γ rank.val) :
    Red Γ.1 Γ.2 (((Literals.decoders key params events base).reading traces).expr x)
      (((Literals.decoders key params events base).reading traces).expr y) := by
  obtain ⟨rows, ranks⟩ := Bool.and_eq_true_iff.mp inventory
  obtain ⟨redCheck, chainCheck⟩ := Bool.and_eq_true_iff.mp rows
  obtain ⟨h, rfl, rfl, rfl⟩ := of_provider redCheck routing provider selected
  let d := Literals.decoders key params events base
  let r := frameAt trace pv j
  let v := cell r.cur
  obtain ⟨leftExpr, leftLen, leftSmall⟩ := literal_of_record store literals (by
    have sent := (h.expr (i := 1) (by decide)).fields
    rw [h.col (i := 2) (v := k 9) (by decide)] at sent
    exact sent)
  obtain ⟨rightExpr, rightLen, rightSmall⟩ := literal_of_record store literals (by
    have sent := (h.expr (i := 10) (by decide)).fields
    rw [h.col (i := 11) (v := k 9) (by decide)] at sent
    exact sent)
  obtain ⟨resultExpr, resultLen, resultSmall⟩ := literal_of_record store literals (by
    have sent := (h.expr (i := 88) (by decide)).fields
    rw [h.col (i := 89) (v := k 9) (by decide)] at sent
    exact sent)
  have length₁ : (v 12 + v 162).val = max (v 3).val (v 12).val :=
    h.checked.maximumColsAt (gate := c 0) (left := 3) (right := 12) (bit := 161)
      (product := 162) (lo := 163) (hi := 164)
      (by intro req mem; simp only [layout, Rule.Layout.reqs, List.mem_append]; tauto)
      h.checked.live leftSmall rightSmall
  have within : (v 12 + v 162).val < 2 ^ 28 := by
    rw [length₁]
    exact max_lt leftSmall rightSmall
  have sumLength : (v 90 + v 166).val = max (max (v 3).val (v 12).val) (v 90).val := by
    rw [← length₁]
    exact h.checked.maximumAt (gate := c 0) (difference := secondDifference)
      (distance := secondDistance) (bit := 165) (product := 166) (lo := 167) (hi := 168)
      (by intro req mem; simp only [layout, Rule.Layout.reqs, List.mem_append]; tauto)
      h.checked.live within resultSmall
      (by simp only [secondDifference, total]; grind)
      (by simp only [secondDistance, total]; grind)
  have sumSent : ((96, [v 1, v 10, v 88, v 90 + v 166, 0]), (1 : F)) ∈ events := by
    simpa only [emit, sumRequest, List.map_cons, List.map_nil, total, h.checked.live]
      using h.extra sumRequest (by decide)
  have sum : Primitive.Sum (literalAt d traces (v 1)) (literalAt d traces (v 10))
      (literalAt d traces (v 88)) := by
    unfold Primitive.Sum
    rw [leftLen, rightLen, resultLen, ← sumLength]
    exact (addition_of_request store chainCheck literals commit compress good sumSent).2
  have boundSent := h.checked.requestAt (bus := 102) (cols := [88]) (gate := c 0)
    (by decide) h.checked.live
  obtain ⟨n, eq, cap⟩ :=
    Literals.Bounded.unit_natBounded store.batch bounded literals store.expressions commit
      compress good base boundSent
  have valueBound : natBounded (Arithmetic.decode (literalAt d traces (v 88)).digits) := by
    have equal := resultExpr.symm.trans eq
    change VLean.Expr.natLit (Arithmetic.decode (literalAt d traces (v 88)).digits) =
      .natLit n at equal
    rwa [VLean.Expr.natLit.inj equal]
  obtain ⟨declared, address⟩ := declaration h store ranks decl pin ih
  obtain ⟨leftSteps, leftSkips⟩ := operand h routing ih leftArg leftLit rfl
    (by intro q mem; simp only [layout, Rule.Layout.reqs, List.mem_append]; tauto)
    (by intro q mem; simp only [layout, Rule.Layout.reqs, List.mem_append]; tauto)
  obtain ⟨rightSteps, rightSkips⟩ := operand h routing ih rightArg rightLit rfl
    (by intro q mem; simp only [layout, Rule.Layout.reqs, List.mem_append]; tauto)
    (by intro q mem; simp only [layout, Rule.Layout.reqs, List.mem_append]; tauto)
  have closed := h.closed store
  have app := subject h store levels
  change closedPair (readExpr d traces (v 79)) (readExpr d traces (v 88)) at closed
  change Red Γ.1 Γ.2 (readExpr d traces (v 79)) (readExpr d traces (v 88))
  rw [app, resultExpr] at closed ⊢
  simp only [leftArg, leftLit] at leftSteps leftSkips
  simp only [rightArg, rightLit] at rightSteps rightSkips
  rw [leftExpr] at leftSteps leftSkips
  rw [rightExpr] at rightSteps rightSkips
  exact Recursive.baseFull
    (.red_nat_add _ _ _ _ _ _ _ _ _ _ valueBound address declared
      (operandFlags r leftArg leftLit) (operandFlags r rightArg rightLit)
      leftSteps leftSkips rightSteps rightSkips sum closed)

end VLean.K.Judgment.NatAdd
