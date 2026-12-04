import Proof.CoreSoundness.LiteralSupport
import Proof.CoreSoundness.BitValues
import Proof.CoreSoundness.Binary
import Proof.CoreSoundness.Scope
import Proof.CoreSoundness.UniverseSubstitution
import ConLeche.Model.Rules.RedSound
import ConLeche.Model.Rules.InferSound

set_option autoImplicit false

namespace VLean.CoreSoundness

open VLean.Core ConLeche.Model ConLeche.Model.Rules ConLeche.Sem
open ConLeche (ρ₀)

variable {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V}
variable {φ : ConLeche.Name → Nat}

private theorem numberEval (φ : ConLeche.Name → Nat) (k : Nat) :
    (numberLevel k).eval φ = k := by
  induction k <;> simp_all [numberLevel, ConLeche.Level.eval]

private theorem evalView (e : ConLeche.Expr) (σ ρ : Nat → V) :
    (atAssignment φ e).eval M φ σ ρ = e.eval M φ σ ρ := by
  induction e generalizing ρ <;> simp_all [atAssignment, ConLeche.Expr.eval, numberEval,
    List.map_map, Function.comp_def]

private theorem wdView (e : ConLeche.Expr) (σ ρ : Nat → V) :
    WellDenoted M φ σ ρ (atAssignment φ e) ↔ WellDenoted M φ σ ρ e := by
  induction e generalizing ρ <;> simp_all [atAssignment, WellDenoted, evalView]

theorem instanceSem {e out : Expr} {us : List Level} (n : Names) (r : Nat → Nat)
    (ps : List ConLeche.Name) (nd : ps.Nodup) (len : us.length = ps.length) (h : LInstS e us out)
    (σ ρ : Nat → V) :
    let lhs := term n r out
    let rhs := (term (declarationNames n ps) id e).instantiateLevelParams ps (us.map (level n))
    eval M φ σ ρ lhs = eval M φ σ ρ rhs ∧ (WellDenoted M φ σ ρ lhs ↔ WellDenoted M φ σ ρ rhs) := by
  dsimp only
  have eq := universeView n φ ps us nd len h r
  exact ⟨(evalView _ σ ρ).symm.trans ((congrArg (fun x => x.eval M φ σ ρ) eq).trans (evalView _ σ ρ)),
    (wdView _ σ ρ).symm.trans (eq ▸ wdView _ σ ρ)⟩

private theorem noFree (n : Names) (r : Nat → Nat) (e : Expr) (h : e.fvb = 0) :
    (term n r e).hasFvar = false := by
  induction e <;> simp_all [Expr.fvb, term, ConLeche.Expr.hasFvar]

theorem closedFrame (n : Names) (r : Nat → Nat) (d : Nat) (e : Expr) (fv : e.fvb = 0)
    (lb : e.lbr = 0) : Frame d (term n r e) ∧ ∀ x, LeavesSub (term n r e) x := by
  have h := noFree n r e fv
  apply frame_atom (ConLeche.Expr.fvarLeaves_eq_nil_of_not_hasFvar h)
    (ConLeche.Expr.WScoped.of_not_hasFvar h)
  rw [ConLeche.Expr.looseBVarsBounded_iff, boundedTerm, lb]
  exact Nat.le_refl 0

theorem storedType {s : Environment} {n : Names} {env : ConLeche.Env} (m : EnvModel V env)
    (ag : EnvironmentAgreement s n env) (r : Nat → Nat) (d : Nat) {c k p : Nat}
    {us : List Level} {t out : Expr} (len : us.length = k) (decl : s.constType c k t p)
    (h : LInstS t us out) (lb : out.lbr = 0) :
    InferSemFull m.M φ d (term n r (.const c us)) (term n r out) := by
  obtain ⟨ci, found, ar, nd, ty⟩ := ag.typeLookup _ _ _ _ decl
  have size := len.trans ar.symm
  have closed := closedFrame n r d out (universeClosed h) lb
  refine fun _ => ⟨closed.1, closed.2 _, fun σ _ => ?_⟩
  have sem := m.const_at found (us := us.map (level n)) (by simpa using size) φ σ ρ₀
  rw [ty] at sem
  obtain ⟨eq, wd⟩ := instanceSem (M := m.M) (φ := φ) n r _ nd size h σ ρ₀
  exact ⟨by trivial, ⟨wd.mpr sem.1.1, eq.symm ▸ sem.1.2⟩, eq.symm ▸ sem.2⟩

theorem readEquality {f : Primitive.ReadFlags} {arg lit w : Expr} {n : Names} {r : Nat → Nat} {d : Nat}
    (steps : ∀ side : Bool, f.present side = true →
      RedSem M φ d (term n r (if side then lit else arg)) (term n r w)) (skips : f.skips arg lit w) :
    DefEqSem M φ d (term n r arg) (term n r lit) :=
  Natural.commonEq (Natural.optional _ (steps false) (fun off => congrArg (term n r) (skips false off)))
    (Natural.optional _ (steps true) (fun off => congrArg (term n r) (skips true off)))

theorem binarySlot {s : Environment} {n : Names} {env : ConLeche.Env} (m : EnvModel V env)
    (ag : EnvironmentAgreement s n env) {r : Nat → Nat} {d c k p : Nat} {t a b out : Expr}
    {x y : Primitive.Literal} (cls : s.natOpClass c = k) (decl : s.constType c 0 t p)
    (pos : 0 < k) (hi : k ≤ 14) (member : primitiveName k ∈ ConLeche.Rules.natBinOpNames)
    (left : DefEqSem m.M φ d (term n r a) (term n r x.expr))
    (right : DefEqSem m.M φ d (term n r b) (term n r y.expr))
    (value : ConLeche.natOpResult (primitiveName k) (Arithmetic.decode x.digits) (Arithmetic.decode y.digits)
      = some (term n r out)) :
    RedSem m.M φ d (term n r (Primitive.app₂ c a b)) (term n r out) := by
  obtain ⟨ci,found,_⟩ := ag.typeLookup _ _ _ _ decl
  have name := ag.primitiveLookup c p t k cls pos hi decl
  rw [name] at found
  simpa only [Primitive.app₂,term,List.map_nil,name] using Natural.binarySound m member
    (by rw [found]; rfl) left right value

theorem deltaAt {s : Environment} {n : Names} {env : ConLeche.Env} (m : EnvModel V env)
    (ag : EnvironmentAgreement s n env) (r : Nat → Nat) (d : Nat) {c k p : Nat}
    {us : List Level} {v t out : Expr} (ar : us.length = k) (tyy : s.constType c k t p)
    (val : s.constValue c v p) (eligible : (s.natOpClass c = 0 ∧ s.eliminator c = false) ∨
      (k = 0 ∧ 0 < s.natOpClass c ∧ s.natOpClass c ≤ 14)) (op : LInstS v us out)
    (bound : v.lbr = 0 → out.lbr = 0) : RedSem m.M φ d (term n r (.const c us)) (term n r out) := by
  obtain ⟨ci, hf, len, nd, _⟩ := ag.typeLookup _ _ _ _ tyy
  obtain ⟨cv,hint,hd⟩ := ag.definitionLookup _ _ _ _ _ tyy val eligible
  rw [hd] at hf
  cases hf
  have size : us.length = cv.levelParams.length := ar.trans len.symm
  have valid := (m.wf.consts _ (ConLeche.Env.find?_mem hd)).2.2.2.2.1 _ _ _ rfl
  have lb := valid.2.2.2
  rw [ConLeche.Expr.looseBVarsBounded_iff,boundedTerm] at lb
  have closed := closedFrame n r d out (universeClosed op) (bound (by omega))
  refine fun _ => ⟨closed.1, closed.2 _, fun σ _ _ _ => ?_⟩
  have sem := m.defn_at hd (us := us.map (level n)) (by simpa using size) φ σ ρ₀
  obtain ⟨eq, wd⟩ := instanceSem (M := m.M) (φ := φ) n r _ nd size op σ ρ₀
  exact ⟨wd.mpr sem.2, sem.1.trans eq.symm⟩

theorem primitiveDelta {s : Environment} {n : Names} {env : ConLeche.Env} (m : EnvModel V env)
    (ag : EnvironmentAgreement s n env) (r : Nat → Nat) (d : Nat) {c p : Nat} {t v : Expr}
    (cls : 0 < s.natOpClass c) (binary : s.natOpClass c ≤ 14) (val : s.constValue c v p)
    (decl : s.constType c 0 t p) (inst : LInstS v [] v) :
    RedSem m.M φ d (term n r (.const c [])) (term n r v) :=
  deltaAt m ag r d rfl decl val (Or.inr ⟨rfl,cls,binary⟩) inst id

theorem redSound {s : Environment} {n : Names} {env : ConLeche.Env} (m : EnvModel V env)
    (ag : EnvironmentAgreement s n env) (r : Nat → Nat) (d : Nat) {a b : Expr} (h : Red s a b) :
    RedSem m.M φ d (term n r a) (term n r b) := by
  induction h using VLean.Core.Induction.Red.rec (motive_2 := fun _ _ _ => True) with
  | stuck_fvar | stuck_const | stuck_proj | stuck_quot | stuck_succ => trivial
  | red_nat_add c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips sum cl iha ihb =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (readEquality iha leftSkips) (readEquality ihb rightSkips)
    have sumVal := Natural.sumValue sum
    simp +decide [ConLeche.natOpResult,Primitive.Literal.expr,term]
    all_goals omega
  | red_nat_sub c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips sum cl iha ihb =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (readEquality iha leftSkips) (readEquality ihb rightSkips)
    have sumVal := Natural.sumValue sum
    simp +decide [ConLeche.natOpResult,Primitive.Literal.expr,term]
    all_goals omega
  | red_nat_sub_trunc c p t a b wa wb x y v gap bounded address decl left right leftSteps leftSkips rightSteps rightSkips zero positive sum cl iha ihb =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (readEquality iha leftSkips) (readEquality ihb rightSkips)
    have sumVal := Natural.sumValue sum
    have positiveVal := Natural.positiveValue positive
    have zeroVal := Natural.emptyValue zero
    simp +decide [ConLeche.natOpResult,Primitive.Literal.expr,term]
    all_goals omega
  | red_nat_beq_true c p t a b wa wb x y address decl left right leftSteps leftSkips rightSteps rightSkips resultSlot resultProvider resultTy boolAddress boolDecl same cl iha ihb =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (readEquality iha leftSkips) (readEquality ihb rightSkips)
    have boolName := ag.boolCtorLookup _ _ _ _ boolAddress boolDecl
    simp only [Primitive.Literal.expr] at same
    simp +decide [ConLeche.natOpResult,term,boolName]
    all_goals simp_all [Primitive.Literal.expr]
  | red_nat_beq_less c p t a b wa wb x y address decl left right leftSteps leftSkips rightSteps rightSkips resultSlot resultProvider resultTy boolAddress boolDecl gap positive sum cl iha ihb =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (readEquality iha leftSkips) (readEquality ihb rightSkips)
    have boolName := ag.boolCtorLookup _ _ _ _ boolAddress boolDecl
    have sumVal := Natural.sumValue sum
    have positiveVal := Natural.positiveValue positive
    simp +decide [ConLeche.natOpResult,term,boolName]
    all_goals omega
  | red_nat_beq_greater c p t a b wa wb x y address decl left right leftSteps leftSkips rightSteps rightSkips resultSlot resultProvider resultTy boolAddress boolDecl gap positive sum cl iha ihb =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (readEquality iha leftSkips) (readEquality ihb rightSkips)
    have boolName := ag.boolCtorLookup _ _ _ _ boolAddress boolDecl
    have sumVal := Natural.sumValue sum
    have positiveVal := Natural.positiveValue positive
    simp +decide [ConLeche.natOpResult,term,boolName]
    all_goals omega
  | red_nat_ble_true c p t a b wa wb x y address decl left right leftSteps leftSkips rightSteps rightSkips resultSlot resultProvider resultTy boolAddress boolDecl gap sum cl iha ihb =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (readEquality iha leftSkips) (readEquality ihb rightSkips)
    have boolName := ag.boolCtorLookup _ _ _ _ boolAddress boolDecl
    have sumVal := Natural.sumValue sum
    simp +decide [ConLeche.natOpResult,term,boolName]
    all_goals omega
  | red_nat_ble_false c p t a b wa wb x y address decl left right leftSteps leftSkips rightSteps rightSkips resultSlot resultProvider resultTy boolAddress boolDecl gap positive sum cl iha ihb =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (readEquality iha leftSkips) (readEquality ihb rightSkips)
    have boolName := ag.boolCtorLookup _ _ _ _ boolAddress boolDecl
    have sumVal := Natural.sumValue sum
    have positiveVal := Natural.positiveValue positive
    simp +decide [ConLeche.natOpResult,term,boolName]
    all_goals omega
  | red_nat_mul c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips product cl iha ihb =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (readEquality iha leftSkips) (readEquality ihb rightSkips)
    have eq := Arithmetic.multiplication _ _ _ product
    simp +decide [ConLeche.natOpResult,Primitive.Literal.expr,term,eq]
  | red_nat_div_zero c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips zero result cl iha ihb =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (readEquality iha leftSkips) (readEquality ihb rightSkips)
    have zeroVal := Natural.emptyValue zero
    simp +decide [ConLeche.natOpResult,Primitive.Literal.expr,term,zeroVal,Natural.emptyValue result]
  | red_nat_mod_zero c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips zero result cl iha ihb =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (readEquality iha leftSkips) (readEquality ihb rightSkips)
    have zeroVal := Natural.emptyValue zero
    simp +decide [Primitive.Literal.expr] at result
    simp +decide [ConLeche.natOpResult,Primitive.Literal.expr,term,zeroVal,result]
  | red_nat_div c p t a b wa wb x y v q rem product gap bounded address decl left right leftSteps leftSkips rightSteps rightSkips positive mul dividend divisor result cl iha ihb =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (readEquality iha leftSkips) (readEquality ihb rightSkips)
    have positiveVal := Natural.positiveValue positive
    have eq := (Natural.divisionValues mul dividend divisor positive).1
    simp only [Primitive.Literal.expr,Expr.natLit.injEq] at result
    simp +decide [ConLeche.natOpResult,Primitive.Literal.expr,term,eq,result]
  | red_nat_mod c p t a b wa wb x y v q rem product gap bounded address decl left right leftSteps leftSkips rightSteps rightSkips positive mul dividend divisor result cl iha ihb =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (readEquality iha leftSkips) (readEquality ihb rightSkips)
    have positiveVal := Natural.positiveValue positive
    have eq := (Natural.divisionValues mul dividend divisor positive).2
    simp only [Primitive.Literal.expr,Expr.natLit.injEq] at result
    simp +decide [ConLeche.natOpResult,Primitive.Literal.expr,term,eq,result]
  | red_nat_gcd_left c p t a b wa wb x y v fx fy u w ua productB bounded address decl left right leftSteps leftSkips rightSteps rightSkips factorX factorY leftMultiple rightMultiple difference cl iha ihb =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (readEquality iha leftSkips) (readEquality ihb rightSkips)
    have eq := Natural.gcdValue (Arithmetic.multiplication _ _ _ factorX)
      (Arithmetic.multiplication _ _ _ factorY) (u := Arithmetic.decode u.digits) (v := Arithmetic.decode w.digits)
      (Or.inl (by simpa only [Arithmetic.multiplication _ _ _ leftMultiple,
        Arithmetic.multiplication _ _ _ rightMultiple] using Natural.sumValue difference))
    simp +decide [ConLeche.natOpResult,Primitive.Literal.expr,term,eq]
  | red_nat_gcd_right c p t a b wa wb x y v fx fy u w ua productB bounded address decl left right leftSteps leftSkips rightSteps rightSkips factorX factorY leftMultiple rightMultiple difference cl iha ihb =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (readEquality iha leftSkips) (readEquality ihb rightSkips)
    have eq := Natural.gcdValue (Arithmetic.multiplication _ _ _ factorX)
      (Arithmetic.multiplication _ _ _ factorY) (u := Arithmetic.decode u.digits) (v := Arithmetic.decode w.digits)
      (Or.inr (by simpa only [Arithmetic.multiplication _ _ _ leftMultiple,
        Arithmetic.multiplication _ _ _ rightMultiple] using Natural.sumValue difference))
    simp +decide [ConLeche.natOpResult,Primitive.Literal.expr,term,eq]
  | red_nat_land c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips logic cl iha ihb =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (readEquality iha leftSkips) (readEquality ihb rightSkips)
    have val := Natural.logicValue logic (by omega) (by omega) (by omega)
    simp +decide [ConLeche.natOpResult, Primitive.Literal.expr,term]
    exact val.symm
  | red_nat_lor c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips logic cl iha ihb =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (readEquality iha leftSkips) (readEquality ihb rightSkips)
    have val := Natural.logicValue logic (by omega) (by omega) (by omega)
    simp +decide [ConLeche.natOpResult, Primitive.Literal.expr,term]
    exact val.symm
  | red_nat_xor c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips logic cl iha ihb =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (readEquality iha leftSkips) (readEquality ihb rightSkips)
    have val := Natural.logicValue logic (by omega) (by omega) (by omega)
    simp +decide [ConLeche.natOpResult, Primitive.Literal.expr,term]
    exact val.symm
  | red_nat_pow c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips length high size power cl iha ihb =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (readEquality iha leftSkips) (readEquality ihb rightSkips)
    simp +decide [ConLeche.natOpResult, Primitive.Literal.expr,term]
    rw [Arithmetic.exponentiation _ _ _ _ power,Natural.twoDigits _ length]
  | red_nat_pow_base c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips length high shortBase smallBase atZero atPositive cl iha ihb =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (readEquality iha leftSkips) (readEquality ihb rightSkips)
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
  | red_nat_shift_left_zero c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips zero result cl iha ihb =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (readEquality iha leftSkips) (readEquality ihb rightSkips)
    have zeroVal := Natural.emptyValue zero
    simp +decide [ConLeche.natOpResult, Primitive.Literal.expr,term]
    simp [zeroVal,Natural.emptyValue result]
  | red_nat_shift_right_zero c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips bl bh zero count high low cl iha ihb =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (readEquality iha leftSkips) (readEquality ihb rightSkips)
    have zeroVal := Natural.emptyValue zero
    simp +decide [ConLeche.natOpResult, Primitive.Literal.expr,term]
    rw [Natural.rightZeroValue count high low,zeroVal]
  | red_nat_shift_left c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips q s length bits count words wordShift size fits shift cl iha ihb =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (readEquality iha leftSkips) (readEquality ihb rightSkips)
    simp +decide [ConLeche.natOpResult, Primitive.Literal.expr,term]
    rw [Natural.twoDigits _ length, ← Natural.countValue count, Natural.leftValue shift bits fits]
  | red_nat_shift_right c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips q s length bits count inside fits shift cl iha ihb =>
    apply binarySlot (x := x) (y := y) m ag address decl (by decide) (by decide) (by decide)
      (readEquality iha leftSkips) (readEquality ihb rightSkips)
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
  | red_nat_succ_lit x pred one c p t a wa _ ap _ ae lp _ le len unit nz sum pin decl support _ ia il =>
    have name := ag.natCtorLookup c p t true pin decl
    have stored := LiteralSupport.natStored m ag ⟨by assumption,⟨c,p,t,pin,decl⟩⟩
    have support := ConLeche.natLitSupported_of_stored m.wf m.laws.basis_pinned.natKinds stored
    have packed := Natural.succPacked m support (Natural.optional ap ia (fun h => congrArg _ (ae h)))
      (Natural.optional lp il (fun h => congrArg (term n r) (le h)))
    simpa [Primitive.Literal.expr,term,Natural.sumOne len unit nz sum,name] using packed
  | red_beta _ _ _ _ op _ => rw [instOne op]; exact Red.beta_sound
  | red_zeta _ _ _ _ op _ => rw [instOne op]; exact Red.zeta_sound
  | red_app _ _ _ _ _ ih => exact Red.appFn_sound ih
  | red_trans _ _ _ _ _ _ ih jh => exact Red.trans_sound ih jh
  | red_delta c k p us v t out ar cls elim val tyy op lb =>
    exact deltaAt m ag r d ar tyy val (Or.inl ⟨cls,elim⟩) op (fun _ => lb.2)

end VLean.CoreSoundness
