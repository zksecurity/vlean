import Proof.CoreSoundness.LiteralSupport
import Proof.CoreSoundness.RecursiveProjection

set_option autoImplicit false
namespace VLean.Core.Recursive
open VLean.CoreSoundness
open VLean.Core
open VLean.Core.Recursive (Fact BaseRow)
open ConLeche.Model ConLeche.Model.Rules

variable {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} {s : Environment}
variable {n : Names} {φ : ConLeche.Name → Nat} {inputs : Fact → Prop}
variable {binders : Core.Recursive.BaseConditions} {a b : Expr}

theorem reductionScope (h : BaseRow s binders inputs (.red a b))
    (scope : ∀ {e out}, inputs (.red e out) → ScopeResult e out) : ScopeResult a b := by
  intro P sc
  cases h with
  | red_beta _ _ _ _ op _ => exact substScope op _ sc.1.2 (by simpa using sc.2)
  | red_zeta _ _ _ _ op _ => exact substScope op _ sc.2.2 (by simpa using sc.2.1)
  | red_delta _ _ _ _ _ _ _ _ _ _ _ _ op _ => exact closedScope _ (universeClosed op)
  | red_app _ _ _ step _ => exact ⟨scope step _ sc.1, sc.2⟩
  | red_trans _ _ _ first last _ => exact scope last _ (scope first _ sc)
  | red_delta_nat_left | red_delta_nat_right =>
    exact ⟨⟨closedScope _ (universeClosed (by assumption)),sc.1.2⟩,sc.2⟩
  | red_nat_succ => exact ⟨trivial,trivial⟩
  | _ => trivial

theorem reductionValue (m : EnvModel V env) (ag : EnvironmentAgreement s n env)
    (w : World) (h : BaseRow s basePremises inputs (.red a b))
    (scope : ∀ {e out}, inputs (.red e out) → ScopeResult e out)
    (sem : ∀ {e out}, inputs (.red e out) → Scoped w.available e →
      RedSem m.M φ w.depth (term n w.index e) (term n w.index out)) (sc : Scoped w.available a) :
    RedSem m.M φ w.depth (term n w.index a) (term n w.index b) := by
  let r := w.index
  let d := w.depth
  have argumentEquality {f : Primitive.ReadFlags} {arg common : Expr} {lit : Primitive.Literal}
      (steps : f.steps (Core.Recursive.Red inputs) arg lit.expr common)
      (skips : f.skips arg lit.expr common) (available : Scoped w.available arg) :
      DefEqSem m.M φ w.depth (term n w.index arg) (term n w.index lit.expr) := by
    apply readEquality _ skips
    intro side on
    apply sem (steps side on)
    cases side
    · exact available
    · trivial
  cases h with
  | red_nat_add c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips sum cl =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (argumentEquality leftSteps leftSkips sc.1.2) (argumentEquality rightSteps rightSkips sc.2)
    have sumVal := Natural.sumValue sum
    simp +decide [ConLeche.natOpResult,Primitive.Literal.expr,term]
    all_goals omega
  | red_nat_sub c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips sum cl =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (argumentEquality leftSteps leftSkips sc.1.2) (argumentEquality rightSteps rightSkips sc.2)
    have sumVal := Natural.sumValue sum
    simp +decide [ConLeche.natOpResult,Primitive.Literal.expr,term]
    all_goals omega
  | red_nat_sub_trunc c p t a b wa wb x y v gap bounded address decl left right leftSteps leftSkips rightSteps rightSkips zero positive sum cl =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (argumentEquality leftSteps leftSkips sc.1.2) (argumentEquality rightSteps rightSkips sc.2)
    have sumVal := Natural.sumValue sum
    have positiveVal := Natural.positiveValue positive
    have zeroVal := Natural.emptyValue zero
    simp +decide [ConLeche.natOpResult,Primitive.Literal.expr,term]
    all_goals omega
  | red_nat_beq_true c p t a b wa wb x y address decl left right leftSteps leftSkips rightSteps rightSkips resultSlot resultProvider resultTy boolAddress boolDecl same cl =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (argumentEquality leftSteps leftSkips sc.1.2) (argumentEquality rightSteps rightSkips sc.2)
    have boolName := ag.boolCtorLookup _ _ _ _ boolAddress boolDecl
    simp only [Primitive.Literal.expr] at same
    simp +decide [ConLeche.natOpResult,term,boolName]
    all_goals simp_all [Primitive.Literal.expr]
  | red_nat_beq_less c p t a b wa wb x y address decl left right leftSteps leftSkips rightSteps rightSkips resultSlot resultProvider resultTy boolAddress boolDecl gap positive sum cl =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (argumentEquality leftSteps leftSkips sc.1.2) (argumentEquality rightSteps rightSkips sc.2)
    have boolName := ag.boolCtorLookup _ _ _ _ boolAddress boolDecl
    have sumVal := Natural.sumValue sum
    have positiveVal := Natural.positiveValue positive
    simp +decide [ConLeche.natOpResult,term,boolName]
    all_goals omega
  | red_nat_beq_greater c p t a b wa wb x y address decl left right leftSteps leftSkips rightSteps rightSkips resultSlot resultProvider resultTy boolAddress boolDecl gap positive sum cl =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (argumentEquality leftSteps leftSkips sc.1.2) (argumentEquality rightSteps rightSkips sc.2)
    have boolName := ag.boolCtorLookup _ _ _ _ boolAddress boolDecl
    have sumVal := Natural.sumValue sum
    have positiveVal := Natural.positiveValue positive
    simp +decide [ConLeche.natOpResult,term,boolName]
    all_goals omega
  | red_nat_ble_true c p t a b wa wb x y address decl left right leftSteps leftSkips rightSteps rightSkips resultSlot resultProvider resultTy boolAddress boolDecl gap sum cl =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (argumentEquality leftSteps leftSkips sc.1.2) (argumentEquality rightSteps rightSkips sc.2)
    have boolName := ag.boolCtorLookup _ _ _ _ boolAddress boolDecl
    have sumVal := Natural.sumValue sum
    simp +decide [ConLeche.natOpResult,term,boolName]
    all_goals omega
  | red_nat_ble_false c p t a b wa wb x y address decl left right leftSteps leftSkips rightSteps rightSkips resultSlot resultProvider resultTy boolAddress boolDecl gap positive sum cl =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (argumentEquality leftSteps leftSkips sc.1.2) (argumentEquality rightSteps rightSkips sc.2)
    have boolName := ag.boolCtorLookup _ _ _ _ boolAddress boolDecl
    have sumVal := Natural.sumValue sum
    have positiveVal := Natural.positiveValue positive
    simp +decide [ConLeche.natOpResult,term,boolName]
    all_goals omega
  | red_nat_mul c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips product cl =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (argumentEquality leftSteps leftSkips sc.1.2) (argumentEquality rightSteps rightSkips sc.2)
    have eq := Arithmetic.multiplication _ _ _ product
    simp +decide [ConLeche.natOpResult,Primitive.Literal.expr,term,eq]
  | red_nat_div_zero c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips zero result cl =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (argumentEquality leftSteps leftSkips sc.1.2) (argumentEquality rightSteps rightSkips sc.2)
    have zeroVal := Natural.emptyValue zero
    simp +decide [ConLeche.natOpResult,Primitive.Literal.expr,term,zeroVal,Natural.emptyValue result]
  | red_nat_mod_zero c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips zero result cl =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (argumentEquality leftSteps leftSkips sc.1.2) (argumentEquality rightSteps rightSkips sc.2)
    have zeroVal := Natural.emptyValue zero
    simp +decide [Primitive.Literal.expr] at result
    simp +decide [ConLeche.natOpResult,Primitive.Literal.expr,term,zeroVal,result]
  | red_nat_div c p t a b wa wb x y v q rem product gap bounded address decl left right leftSteps leftSkips rightSteps rightSkips positive mul dividend divisor result cl =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (argumentEquality leftSteps leftSkips sc.1.2) (argumentEquality rightSteps rightSkips sc.2)
    have positiveVal := Natural.positiveValue positive
    have eq := (Natural.divisionValues mul dividend divisor positive).1
    simp only [Primitive.Literal.expr,Expr.natLit.injEq] at result
    simp +decide [ConLeche.natOpResult,Primitive.Literal.expr,term,eq,result]
  | red_nat_mod c p t a b wa wb x y v q rem product gap bounded address decl left right leftSteps leftSkips rightSteps rightSkips positive mul dividend divisor result cl =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (argumentEquality leftSteps leftSkips sc.1.2) (argumentEquality rightSteps rightSkips sc.2)
    have positiveVal := Natural.positiveValue positive
    have eq := (Natural.divisionValues mul dividend divisor positive).2
    simp only [Primitive.Literal.expr,Expr.natLit.injEq] at result
    simp +decide [ConLeche.natOpResult,Primitive.Literal.expr,term,eq,result]
  | red_nat_gcd_left c p t a b wa wb x y v fx fy u w ua productB bounded address decl left right leftSteps leftSkips rightSteps rightSkips factorX factorY leftMultiple rightMultiple difference cl =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (argumentEquality leftSteps leftSkips sc.1.2) (argumentEquality rightSteps rightSkips sc.2)
    have eq := Natural.gcdValue (Arithmetic.multiplication _ _ _ factorX)
      (Arithmetic.multiplication _ _ _ factorY) (u := Arithmetic.decode u.digits) (v := Arithmetic.decode w.digits)
      (Or.inl (by simpa only [Arithmetic.multiplication _ _ _ leftMultiple,
        Arithmetic.multiplication _ _ _ rightMultiple] using Natural.sumValue difference))
    simp +decide [ConLeche.natOpResult,Primitive.Literal.expr,term,eq]
  | red_nat_gcd_right c p t a b wa wb x y v fx fy u w ua productB bounded address decl left right leftSteps leftSkips rightSteps rightSkips factorX factorY leftMultiple rightMultiple difference cl =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (argumentEquality leftSteps leftSkips sc.1.2) (argumentEquality rightSteps rightSkips sc.2)
    have eq := Natural.gcdValue (Arithmetic.multiplication _ _ _ factorX)
      (Arithmetic.multiplication _ _ _ factorY) (u := Arithmetic.decode u.digits) (v := Arithmetic.decode w.digits)
      (Or.inr (by simpa only [Arithmetic.multiplication _ _ _ leftMultiple,
        Arithmetic.multiplication _ _ _ rightMultiple] using Natural.sumValue difference))
    simp +decide [ConLeche.natOpResult,Primitive.Literal.expr,term,eq]
  | red_nat_land c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips logic cl =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (argumentEquality leftSteps leftSkips sc.1.2) (argumentEquality rightSteps rightSkips sc.2)
    have val := Natural.logicValue logic (by omega) (by omega) (by omega)
    simp +decide [ConLeche.natOpResult, Primitive.Literal.expr,term]
    exact val.symm
  | red_nat_lor c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips logic cl =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (argumentEquality leftSteps leftSkips sc.1.2) (argumentEquality rightSteps rightSkips sc.2)
    have val := Natural.logicValue logic (by omega) (by omega) (by omega)
    simp +decide [ConLeche.natOpResult, Primitive.Literal.expr,term]
    exact val.symm
  | red_nat_xor c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips logic cl =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (argumentEquality leftSteps leftSkips sc.1.2) (argumentEquality rightSteps rightSkips sc.2)
    have val := Natural.logicValue logic (by omega) (by omega) (by omega)
    simp +decide [ConLeche.natOpResult, Primitive.Literal.expr,term]
    exact val.symm
  | red_nat_pow c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips length high size power cl =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (argumentEquality leftSteps leftSkips sc.1.2) (argumentEquality rightSteps rightSkips sc.2)
    simp +decide [ConLeche.natOpResult, Primitive.Literal.expr,term]
    rw [Arithmetic.exponentiation _ _ _ _ power,Natural.twoDigits _ length]
  | red_nat_pow_base c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips length high shortBase smallBase atZero atPositive cl =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (argumentEquality leftSteps leftSkips sc.1.2) (argumentEquality rightSteps rightSkips sc.2)
    simp +decide [ConLeche.natOpResult, Primitive.Literal.expr,term]
    by_cases hz : y.digits.length = 0
    · obtain ⟨one,dig⟩ := atZero hz
      simp [Natural.emptyValue hz, Arithmetic.oneDigit _ (Nat.le_of_eq one),dig]
    · have pos := Natural.positiveValue (x := y) (by omega)
      have val := atPositive hz
      simp only [Primitive.Literal.expr,Expr.natLit.injEq] at val
      rw [val,Arithmetic.oneDigit _ shortBase]
      rcases (show Arithmetic.digit x.digits 0 = 0 ∨ Arithmetic.digit x.digits 0 = 1 by omega) with z | z <;>
        simp [z,Nat.ne_of_gt pos]
  | red_nat_shift_left_zero c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips zero result cl =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (argumentEquality leftSteps leftSkips sc.1.2) (argumentEquality rightSteps rightSkips sc.2)
    have zeroVal := Natural.emptyValue zero
    simp +decide [ConLeche.natOpResult, Primitive.Literal.expr,term]
    simp [zeroVal,Natural.emptyValue result]
  | red_nat_shift_right_zero c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips bl bh zero count high low cl =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (argumentEquality leftSteps leftSkips sc.1.2) (argumentEquality rightSteps rightSkips sc.2)
    have zeroVal := Natural.emptyValue zero
    simp +decide [ConLeche.natOpResult, Primitive.Literal.expr,term]
    rw [Natural.rightZeroValue count high low,zeroVal]
  | red_nat_shift_left c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips q s length bits count words wordShift size fits shift cl =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (argumentEquality leftSteps leftSkips sc.1.2) (argumentEquality rightSteps rightSkips sc.2)
    simp +decide [ConLeche.natOpResult, Primitive.Literal.expr,term]
    rw [Natural.twoDigits _ length, ← Natural.countValue count, Natural.leftValue shift bits fits]
  | red_nat_shift_right c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips q s length bits count inside fits shift cl =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (argumentEquality leftSteps leftSkips sc.1.2) (argumentEquality rightSteps rightSkips sc.2)
    simp +decide [ConLeche.natOpResult, Primitive.Literal.expr,term]
    rw [Natural.twoDigits _ length, ← Natural.countValue count, Natural.rightValue shift inside fits]
  | red_delta_nat_left | red_delta_nat_right =>
    exact Red.appFn_sound (Red.appFn_sound (primitiveDelta m ag r d (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption)))
  | red_nat_zero x c p t empty pin decl _ =>
    have name := ag.natCtorLookup c p t false pin decl
    have zero := List.length_eq_zero_iff.mp empty
    simpa [Primitive.Literal.expr,term,zero,Arithmetic.decode,name,ConLeche.natLitToConstructor]
      using (Red.natLit_soundU (M := m.M) (φ := φ) (d := d) (n := 0)).cond
  | red_nat_succ x pred one c p t _ len unit nz sum pin decl _ =>
    have name := ag.natCtorLookup c p t true pin decl
    have value := Natural.sumOne len unit nz sum
    simpa [Primitive.Literal.expr,term,value,name,ConLeche.natLitToConstructor]
      using (Red.natLit_soundU (M := m.M) (φ := φ) (d := d) (n := Arithmetic.decode pred.digits + 1)).cond
  | red_nat_succ_lit x pred one c p t a wa _ ap ia ae lp il le len unit nz sum pin decl support _ =>
    have name := ag.natCtorLookup c p t true pin decl
    have stored := LiteralSupport.natStored m ag ⟨by assumption,⟨c,p,t,pin,decl⟩⟩
    have support := ConLeche.natLitSupported_of_stored m.wf m.laws.basis_pinned.natKinds stored
    have packed := Natural.succPacked m support (Natural.optional ap (fun yes => sem (ia yes) sc.2) (fun h => congrArg _ (ae h)))
      (Natural.optional lp (fun yes => sem (il yes) trivial) (fun h => congrArg (term n r) (le h)))
    simpa [Primitive.Literal.expr,term,Natural.sumOne len unit nz sum,name] using packed
  | red_beta _ _ _ _ op _ => rw [instOne op]; exact Red.beta_sound
  | red_zeta _ _ _ _ op _ => rw [instOne op]; exact Red.zeta_sound
  | red_app _ _ _ step _ => exact Red.appFn_sound (sem step sc.1)
  | red_trans _ _ _ first last _ => exact Red.trans_sound (sem first sc) (sem last (scope first _ sc))
  | red_delta c k p us v t out ar cls elim val tyy op lb =>
    exact deltaAt m ag r d ar tyy val (Or.inl ⟨cls,elim⟩) op (fun _ => lb.2)

end VLean.Core.Recursive
