import Proof.CoreSoundness.LiteralWitness
import Proof.CoreSoundness.WitnessData.Natural
import ConLeche.Model.Fold
import ConLeche.SetModel.TaggedSum

set_option autoImplicit false
namespace VLean.CoreSoundness.PrimitiveWitness
open VLean.Core ConLeche.Model ConLeche.SetModel ConLeche.SetTheory ConLeche.Sem
open ConLeche (Env ConstantVal ConstantInfo Name SetTheory EnvWF σ₀ ρ₀)

private def names : Names := ⟨fun i => match i with
  | 0 => ConLeche.natName | 1 => ConLeche.natZeroName | 2 => ConLeche.natSuccName
  | 3 => ConLeche.natAddName | 4 => ConLeche.natBeqName | 5 => ConLeche.boolName
  | 6 => ConLeche.boolFalseName | 7 => ConLeche.boolTrueName | _ => .str .anonymous "plusImpl", fun i => .num .anonymous i⟩

private def cv (i : Nat) : ConstantVal := ⟨names.constant i,[],term names id (Examples.primitiveType i)⟩
private def install (env : Env) (i : Nat) := env.consC (.axiomInfo (cv i))
def base := (((Env.empty.consC ConLeche.natI).consC ConLeche.natZeroA).consC
  ConLeche.natSuccA).consC ConLeche.natRecA
private def helper : ConstantVal := ⟨names.constant 8, [], (cv 3).type⟩
private def addInfo : ConstantInfo := .defnInfo (cv 3) (.const helper.name []) .abbrev
private def beforeAdd := ((install (install (install base 5) 6) 7).consC (.axiomInfo helper))
def target := install (beforeAdd.consC addInfo) 4

variable {V : Type _} [SetTheory V]

noncomputable def operation (f : Nat → Nat → Nat) : V :=
  lamV omega (Tower.natFibre fun k => lamV omega (Tower.natFibre fun l => vnat (f k l)))

theorem applied (f : Nat → Nat → Nat) (k l : Nat) :
    app (app (operation f : V) (vnat k)) (vnat l) = vnat (f k l) := by
  simp only [operation,app_lamV (vnat_mem_omega _),Tower.natFibre_vnat]

theorem operationType (f : Nat → Nat → Nat) :
    (operation f : V) ∈ˢ piV omega (fun _ => piV omega fun _ => omega) := by
  apply lamV_mem _ (fun _ _ => IsTy_piV)
  rintro x h
  obtain ⟨k,rfl⟩ := mem_omega_iff.mp h
  rw [Tower.natFibre_vnat]
  apply lamV_mem _ (fun _ _ => IsTy_omega)
  intro y hy
  obtain ⟨l,rfl⟩ := mem_omega_iff.mp hy
  rw [Tower.natFibre_vnat]; exact vnat_mem_omega _

private def comparison (a b : Nat) : Nat := if a = b then 1 else 0

noncomputable def package (M : Name → List Nat → V) (n : Name) (ks : List Nat) : V :=
  if (base.find? n).isSome then M n ks else if n = ConLeche.boolName then omega
  else if n = ConLeche.boolTrueName then vnat 1 else if n = ConLeche.boolFalseName then vnat 0
  else if n = ConLeche.natAddName ∨ n = helper.name then operation Nat.add else if n = ConLeche.natBeqName then operation comparison
  else pt

theorem natValue (m : EnvModel V base) : package m.M ConLeche.natName [] = omega :=
  m.laws.basis_pinned.val (ci := ConLeche.natI) rfl (by decide) rfl (pinnedValS_nat [])
theorem zeroValue (m : EnvModel V base) : package m.M ConLeche.natZeroName [] = vnat 0 :=
  by
    rw [show (vnat 0 : V) = natzero by rw [vnat,natzero]]
    exact m.laws.basis_pinned.val (ci := ConLeche.natZeroA) rfl (by decide) rfl (pinnedValS_natZero [])
theorem succValue (m : EnvModel V base) : package m.M ConLeche.natSuccName [] = natSuccV V :=
  m.laws.basis_pinned.val (ci := ConLeche.natSuccA) rfl (by decide) rfl (pinnedValS_natSucc [])

private theorem typing (m : EnvModel V base) (i : Nat) (mem : i ∈ [5,6,7,3,4]) :
    ConstTy (package m.M) (.axiomInfo (cv i)) := by
  intro vs len
  obtain rfl : vs = [] := List.length_eq_zero_iff.mp len
  have boolV : package m.M ConLeche.boolName [] = omega := rfl
  have truth : package m.M ConLeche.boolTrueName [] = vnat 1 := rfl
  have falsity : package m.M ConLeche.boolFalseName [] = vnat 0 := rfl
  simp at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨trivial, IsTy_univ 1⟩,omega_mem_univ_succ 0⟩
  · exact ⟨⟨trivial, IsTy_omega⟩,vnat_mem_omega 0⟩
  · exact ⟨⟨trivial, IsTy_omega⟩,vnat_mem_omega 1⟩
  all_goals
    let N := ConLeche.Expr.const ConLeche.natName []
    let B := ConLeche.Expr.const ConLeche.boolName []
    first
      | change WellDenotedTy _ _ _ _ (.forallE N (.forallE N N)) ∧
          operation Nat.add ∈ˢ eval _ _ _ _ (.forallE N (.forallE N N))
      | change WellDenotedTy _ _ _ _ (.forallE N (.forallE N B)) ∧
          operation comparison ∈ˢ eval _ _ _ _ (.forallE N (.forallE N B))
    simp only [N,B,WellDenotedTy,WD_forallE,WD_const,eval_const,eval_forallE,List.map_nil,natValue,boolV]
    exact ⟨⟨⟨trivial,IsTy_omega,fun _ _ => ⟨trivial,IsTy_omega,fun _ _ => trivial,fun _ _ => IsTy_omega⟩,
      fun _ _ => IsTy_piV⟩,IsTy_piV⟩,operationType _⟩

def Equations (M : Name → List Nat → V) (c : Name) : Prop :=
  ∀ eq ∈ ConLeche.natOpEquations 0 c, ∀ (φ : Name → Nat) (x y : V),
    x ∈ˢ M ConLeche.natName [] → y ∈ˢ M ConLeche.natName [] →
    eval M φ (natVars x y) ρ₀ eq.1 = eval M φ (natVars x y) ρ₀ eq.2

private theorem equations (m : EnvModel V base) (i : Nat) (mem : i ∈ [5,6,7,3,4])
    (op : (cv i).name ∈ ConLeche.natOpNames) : Equations (package m.M) (cv i).name := by
  simp at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl <;> try exact (by decide : ¬(_ ∈ ConLeche.natOpNames)) op |>.elim
  all_goals
    intro eq h φ x y hx hy
    rw [natValue] at hx hy
    obtain ⟨k,rfl⟩ := mem_omega_iff.mp hx
    obtain ⟨l,rfl⟩ := mem_omega_iff.mp hy
    have av : package m.M ConLeche.natAddName [] = operation Nat.add := rfl
    have bv : package m.M ConLeche.natBeqName [] = operation comparison := rfl
    have bt : package m.M ConLeche.boolTrueName [] = vnat 1 := rfl
    have bf : package m.M ConLeche.boolFalseName [] = vnat 0 := rfl
    have succ (n : Nat) : app (natSuccV V) (vnat n) = vnat (n+1) := by
      rw [natSuccV_app V (vnat_mem_omega n),vnat,natsucc]
    first | change eq ∈ ConLeche.natOpEquations 0 ConLeche.natAddName at h
          | change eq ∈ ConLeche.natOpEquations 0 ConLeche.natBeqName at h
    simp +decide [ConLeche.natOpEquations] at h
    rcases h with (rfl | rfl | rfl | rfl) <;>
      simp only [eval_app,eval_const,eval_fvar,List.map_nil,natVars_zero,natVars_one,zeroValue,succValue,
        av,bv,bt,bf,succ,applied] <;> simp [comparison,Nat.add_assoc]

theorem extend {V : Type _} [SetTheory V] {env : Env} (m : EnvModel V env)
    (c : ConstantVal) (fresh : env.find? c.name = none)
    (shape : ConLeche.litShapeOk (.axiomInfo c) = true)
    (valid : c.type.hasFvar = false ∧ c.type.allLevelParamsDefined c.levelParams = true ∧
      c.type.constsResolve env = true ∧ c.type.looseBVarsBounded 0 = true)
    (off : ConLeche.reservedBasisNames.contains c.name = false ∧
      c.name ∉ ConLeche.natDivModNames ∧ c.name ∉ ConLeche.reduceOpNames)
    (newRow : c.name ∈ ConLeche.natOpNames →
      ConLeche.natOpGuard (env.consC (.axiomInfo c)) c.name = true ∧
      (ConLeche.natOpDeps c.name).all (ConLeche.natOpPinnedOk (env.consC (.axiomInfo c))) = true ∧
      Equations m.M c.name)
    (ty : ConstTy m.M (.axiomInfo c)) :
    ∃ m' : EnvModel V (env.consC (.axiomInfo c)), m'.M = m.M := by
  let ci := ConstantInfo.axiomInfo c
  have wf : EnvWF (env.consC ci) :=
    ConLeche.EnvWF.cons shape m.wf ⟨valid.1,valid.2.1,ConLeche.Expr.constsResolve_mono valid.2.2.1,valid.2.2.2,
      (fun _ _ _ h => nomatch h), (fun _ _ _ _ _ h => nomatch h)⟩
      (.of_not_ind (fun _ _ h => nomatch h)) (.of_not_ctor (fun _ _ _ _ h => nomatch h))
      (.of_not_rec (fun _ _ _ _ _ h => nomatch h))
  have same : MWith m.M ci.name (m.M ci.name) = m.M := by funext n; simp [MWith]; rintro rfl; rfl
  have agr := agreeOn_MWith (M := m.M) (m.M ci.name) (show env.find? ci.name = none from fresh)
  have ops : NatOps (env.consC ci) (MWith m.M ci.name (m.M ci.name)) := by
    intro name member entry found
    by_cases h : ci.name = name
    · subst name; rw [same]; exact newRow member
    · exact natOpsS_entry_cons (c₀ := ci) m.laws.nat_ops fresh agr member h found
  obtain ⟨m', hm, _⟩ := harvestCons m (c₀ := ci) (m.M ci.name) fresh wf off.1
    (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h) (same.symm ▸ ty)
    (fun _ _ _ h => nomatch h)
    (reduceOpsS_cons_fresh m.laws.reduce_ops fresh agr (Or.inr off.2.2))
    ⟨ops,consTransport.div_mod m fresh wf agr off.2.1,
      recRulesS_cons_fresh consTransport m fresh wf agr (fun _ _ _ _ _ h => nomatch h),
      consTransport.tower_ok m fresh wf agr⟩
    (consTransport.lfp m fresh wf agr)
  exact ⟨m', hm.trans same⟩


private theorem installAddition (m : EnvModel V beforeAdd) (mBase : EnvModel V base)
    (value : m.M = package mBase.M) : ∃ m' : EnvModel V (beforeAdd.consC addInfo), m'.M = m.M := by
  have fresh : beforeAdd.find? addInfo.name = none := by decide
  have wf : EnvWF (beforeAdd.consC addInfo) :=
    ConLeche.EnvWF.cons (by decide) m.wf ⟨by decide,by decide,by decide,by decide,
      (fun _ _ _ h => by cases h; decide), (fun _ _ _ _ _ h => nomatch h)⟩
      (.of_not_ind (fun _ _ h => nomatch h)) (.of_not_ctor (fun _ _ _ _ h => nomatch h))
      (.of_not_rec (fun _ _ _ _ _ h => nomatch h))
  have same : MWith m.M addInfo.name (m.M addInfo.name) = m.M := by funext n; simp [MWith]; rintro rfl; rfl
  have agr := agreeOn_MWith (M := m.M) (m.M addInfo.name) fresh
  have owned : NatOps (beforeAdd.consC addInfo) (MWith m.M addInfo.name (m.M addInfo.name)) := by
    intro name member entry found
    by_cases h : addInfo.name = name
    · subst name; rw [same,value]
      exact ⟨by decide,by decide,equations mBase 3 (by decide) member⟩
    · exact natOpsS_entry_cons (c₀ := addInfo) m.laws.nat_ops fresh agr member h found
  obtain ⟨next,eq,_⟩ := harvestCons m (c₀ := addInfo) (m.M addInfo.name) fresh wf (by decide)
    (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
    (by rw [same,value]; exact typing mBase 3 (by decide))
    (by rw [same,value]; intro _ _ _ h; cases h; intro vs; exact ⟨rfl,trivial⟩)
    (reduceOpsS_cons_fresh m.laws.reduce_ops fresh agr (.inr (by decide)))
    ⟨owned,consTransport.div_mod m fresh wf agr (by decide),
      recRulesS_cons_fresh consTransport m fresh wf agr (fun _ _ _ _ _ h => nomatch h),
      consTransport.tower_ok m fresh wf agr⟩ (consTransport.lfp m fresh wf agr)
  exact ⟨next,eq.trans same⟩

theorem modelWithPackage (V : Type _) [SetTheory V] : ∃ (mBase : EnvModel V base) (m : EnvModel V target), m.M = package mBase.M := by
  obtain ⟨m, _, _⟩ := basisS_natK consTransport (EnvModel.empty (V := V)) (env₂ := base)
    ⟨rfl,rfl,rfl,rfl,rfl⟩
  have ag : AgreeOn base m.M (package m.M) := fun n found => by funext ks; simp [package,found]
  let m₀ := m.agree ag (m.laws.agree m.wf ag)
    fun D hD => LfpOk.transport m.wf ag (fun _ _ hf _ => hf) (m.lfp_ok D hD)
  have h₀ : m₀.M = package m.M := rfl

  obtain ⟨m₁, h₁⟩ := extend m₀ (cv 5) (by decide) (by decide) (by decide) (by decide)
    (fun member => False.elim ((by decide : ¬((cv 5).name ∈ ConLeche.natOpNames)) member)) (by rw [h₀]; exact typing m _ (by decide))
  replace h₁ := h₁.trans h₀
  obtain ⟨m₂, h₂⟩ := extend m₁ (cv 6) (by decide) (by decide) (by decide) (by decide)
    (fun member => False.elim ((by decide : ¬((cv 6).name ∈ ConLeche.natOpNames)) member)) (by rw [h₁]; exact typing m _ (by decide))
  replace h₂ := h₂.trans h₁
  obtain ⟨m₃, h₃⟩ := extend m₂ (cv 7) (by decide) (by decide) (by decide) (by decide)
    (fun member => False.elim ((by decide : ¬((cv 7).name ∈ ConLeche.natOpNames)) member)) (by rw [h₂]; exact typing m _ (by decide))
  replace h₃ := h₃.trans h₂
  obtain ⟨withHelper, eqHelper⟩ := extend m₃ helper (by decide) (by decide) (by decide) (by decide)
    (fun member => False.elim ((by decide : ¬(helper.name ∈ ConLeche.natOpNames)) member)) (by
      rw [h₃]; exact typing m 3 (by decide))
  obtain ⟨m₄, h₄⟩ := installAddition withHelper m (eqHelper.trans h₃)
  replace h₄ := h₄.trans (eqHelper.trans h₃)
  obtain ⟨m₅, h₅⟩ := extend m₄ (cv 4) (by decide) (by decide) (by decide) (by decide)
    (fun member => ⟨by decide,by decide,by rw [h₄]; exact equations m _ (by decide) member⟩) (by rw [h₄]; exact typing m _ (by decide))
  replace h₅ := h₅.trans h₄
  exact ⟨m,m₅,h₅⟩

private theorem agreement : EnvironmentAgreement Examples.primitiveEnv names target := by
  constructor
  · rintro c p t k cls pos hi ⟨lt,_,_,_⟩
    change c < 8 at lt
    have choices : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> subst k <;> first | rfl | (change 0 < 0 at pos; omega) | (change 15 ≤ 14 at hi; omega)
  · rintro c p t flag addr ⟨lt,_,_,_⟩
    change c < 8 at lt
    have choices : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases addr <;> rfl
  · rintro c p t flag addr ⟨lt,_,_,_⟩
    change c < 8 at lt
    have choices : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases addr <;> rfl
  · intro _ _ _ h; contradiction
  · rintro _ _ _ _ ⟨h,_⟩; contradiction
  · intro c p t pin _
    change (c == 0) = true at pin
    obtain rfl := beq_iff_eq.mp pin; rfl
  · rintro c _ _ _ ⟨lt,rfl,rfl,rfl⟩
    change c < 8 at lt
    have choices : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_,rfl,rfl,.nil,rfl⟩
  · intro _ _ _ _ _ _ h; contradiction

private theorem fallbackAgreement : EnvironmentAgreement Examples.fallbackEnv names target := by
  refine ⟨agreement.primitiveLookup,agreement.boolCtorLookup,agreement.natCtorLookup,agreement.stringLookup,
    agreement.stringHead,agreement.natLookup,agreement.typeLookup,?_⟩
  rintro c n p t v decl ⟨rfl,rfl,rfl⟩ eligible
  exact ⟨cv 3,.abbrev,rfl⟩

theorem installed (V : Type _) [ConLeche.SetTheory V] :
    ∃ (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env),
      EnvironmentAgreement Examples.primitiveEnv names env ∧ EnvironmentAgreement Examples.fallbackEnv names env ∧
      Red Examples.fallbackEnv (Primitive.app₂ 3 (.fvar 0 (.const 0 [])) (.natLit 1))
        (.app (.app Examples.fallbackBody (.fvar 0 (.const 0 []))) (.natLit 1)) ∧
      (∀ φ : ConLeche.Name → Nat, ConLeche.Model.Rules.RulesInputs m φ) ∧
      m.M (names.constant 6) [] ≠ m.M (names.constant 7) [] ∧
      Red Examples.primitiveEnv (Primitive.app₂ 3 (.natLit 16777215) (.natLit 1)) (.natLit 16777216) ∧
      Red Examples.primitiveEnv (.app (.const 2 []) (.natLit 1)) (.natLit 2) ∧
      Red Examples.primitiveEnv (Primitive.app₂ 4 (.natLit 1) (.natLit 2)) (.const 6 []) := by
  obtain ⟨mBase,m,hm⟩ := modelWithPackage V
  have zero : m.M (names.constant 6) [] = vnat 0 := by rw [hm]; rfl
  have one : m.M (names.constant 7) [] = vnat 1 := by rw [hm]; rfl
  have off := m.normalize_offBase
  have zp : NatCtorSlot Examples.primitiveEnv false := ⟨1,1,_,rfl,by decide,rfl,rfl,rfl⟩
  have zf : NatCtorSlot Examples.fallbackEnv false := ⟨1,1,_,rfl,by decide,rfl,rfl,rfl⟩
  refine ⟨names,target,m.normalize,agreement,fallbackAgreement,ofRawNatReduction zf Examples.fallbackStep,rulesInputsS_of m.normalize off,?_,
    ofRawNatReduction zp Examples.additionCarries,?_,ofRawNatReduction zp Examples.comparisonFires⟩
  · rw [← m.normalize_agree (names.constant 6) (by decide),← m.normalize_agree (names.constant 7) (by decide),zero,one]
    intro h; exact Nat.zero_ne_one (vnat_inj h)
  · exact .red_nat_succ_lit ⟨[2],by decide⟩ ⟨[1],by decide⟩ ⟨[1],by decide⟩ 2 1 _ _ (.natLit 1)
      (by unfold natBounded; decide) false (by simp) (fun _ => rfl) false (by simp) (fun _ => rfl)
      rfl rfl (by decide) (.nat_add_snoc 0 false false .nat_add_nil rfl)
      rfl ⟨by decide,rfl,rfl,rfl⟩ zp ⟨rfl,rfl⟩

end VLean.CoreSoundness.PrimitiveWitness
