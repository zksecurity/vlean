import Proof.CoreSoundness.AgreementConstruction
import Proof.CoreSoundness.LiteralWitness
import Proof.CoreSoundness.WitnessData.StringDerivations
import ConLeche.SetModel.BasisTypesEq
import ConLeche.Model.Fold

set_option autoImplicit false
namespace VLean.CoreSoundness.StringWitness
open VLean.Core ConLeche.Model ConLeche.SetModel ConLeche.SetTheory ConLeche.Sem
open ConLeche (Env ConstantVal ConstantInfo Name SetTheory EnvWF σ₀ ρ₀ push)

private def names : Names := ⟨fun i => match i with
  | 0 => ConLeche.stringName | 1 => ConLeche.stringOfListName
  | 2 => ConLeche.listNilName | 3 => ConLeche.listConsName
  | 4 => ConLeche.charName | 5 => ConLeche.charOfNatName
  | 6 => ConLeche.natName | 18 => ConLeche.natZeroName | 19 => ConLeche.natSuccName | _ => ConLeche.listName, fun i => .num .anonymous i⟩

private def cv (i : Nat) : ConstantVal :=
  let ps := if i = 2 ∨ i = 3 ∨ i = 7 then [names.levelParam 0] else []
  ⟨names.constant i, ps, term (declarationNames names ps) id (Examples.stringSlotType i)⟩

private def base := (((Env.empty.consC ConLeche.natI).consC ConLeche.natZeroA).consC
  ConLeche.natSuccA).consC ConLeche.natRecA

private def install (env : Env) (i : Nat) := env.consC (.axiomInfo (cv i))

private def target := install (install (install (install (install (install (install base 0) 4) 7) 2) 3) 5) 1

private noncomputable def package {V : Type _} [SetTheory V] (M : Name → List Nat → V)
    (n : Name) (ks : List Nat) : V :=
  if (base.find? n).isSome then M n ks
  else if n = ConLeche.stringName ∨ n = ConLeche.charName then unitSet
  else if n = ConLeche.listName then lamV (univ (ks.headD 0 + 1)) fun _ => unitSet
  else pt

private theorem extend {V : Type _} [SetTheory V] {env : Env} (m : EnvModel V env)
    (c : ConstantVal) (fresh : env.find? c.name = none)
    (shape : ConLeche.litShapeOk (.axiomInfo c) = true)
    (valid : c.type.hasFvar = false ∧ c.type.allLevelParamsDefined c.levelParams = true ∧
      c.type.constsResolve env = true ∧ c.type.looseBVarsBounded 0 = true)
    (off : ConLeche.reservedBasisNames.contains c.name = false ∧ c.name ∉ ConLeche.natOpNames ∧
      c.name ∉ ConLeche.natDivModNames ∧ c.name ∉ ConLeche.reduceOpNames)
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
  obtain ⟨m', hm, _⟩ := harvestCons m (c₀ := ci) (m.M ci.name) fresh wf off.1
    (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h) (same.symm ▸ ty)
    (fun _ _ _ h => nomatch h)
    (reduceOpsS_cons_fresh m.laws.reduce_ops fresh agr (Or.inr off.2.2.2))
    (ownedLawsS_fresh m fresh wf off.2.1 off.2.2.1 (fun _ _ _ _ _ h => nomatch h))
    (consTransport.lfp m fresh wf agr)
  exact ⟨m', hm.trans same⟩


local macro "solvePackageType" : tactic => `(tactic|
  (simp only [WellDenotedTy, WD_forallE, WD_app, WD_const, WD_bvar, WD_sort,
    eval_sort, eval_const, eval_forallE, eval_app, eval_bvar, ConLeche.Level.eval,
    ConLeche.Level.assign, ite_true, List.map_cons, List.map_nil, List.headD_cons, push,
    true_and, *]
   all_goals repeat' first
     | exact True.intro | apply And.intro | intro x hx | assumption
     | exact IsTy_piV | exact IsTy_univ _ | exact unitSet_mem_univ _ | exact pt_mem_unitSet
     | exact IsTy_of_mem_univ (by assumption) | apply lamV_mem | apply pt_mem_piV_of_ty
     | apply appliesTo_lamV | rw [app_lamV (by first | assumption | apply unitSet_mem_univ)]))

private theorem packageTyping {V : Type _} [SetTheory V] (m : EnvModel V base)
    (i : Nat) (member : i ∈ [0,4,7,2,3,5,1]) :
    ConstTy (package m.M) (.axiomInfo (cv i)) := by
  have natType : IsTy (m.M ConLeche.natName []) :=
    IsTy_of_mem_univ ((m.const_ty ConLeche.natName ConLeche.natI rfl [] rfl).2)
  have unitType : IsTy (unitSet : V) := IsTy_of_mem_univ (unitSet_mem_univ 0)
  have charValue : package m.M ConLeche.charName = fun _ => unitSet := by rfl
  have stringValue : package m.M ConLeche.stringName = fun _ => unitSet := by rfl
  have listValue : package m.M ConLeche.listName =
      fun ks => lamV (univ (ks.headD 0 + 1)) fun _ => unitSet := by rfl
  have natValue : package m.M ConLeche.natName = m.M ConLeche.natName := rfl
  have nilValue : package m.M ConLeche.listNilName = fun _ => pt := rfl
  have consValue : package m.M ConLeche.listConsName = fun _ => pt := rfl
  have ofNatValue : package m.M ConLeche.charOfNatName = fun _ => pt := rfl
  have ofListValue : package m.M ConLeche.stringOfListName = fun _ => pt := rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro vs len
  ·
    change vs.length = 0 at len
    obtain rfl : vs = [] := List.length_eq_zero_iff.mp len
    let t : ConLeche.Expr := .sort (.succ .zero)
    let φ := ConLeche.Level.assign [] []
    change WellDenotedTy _ φ σ₀ ρ₀ t ∧ package m.M ConLeche.stringName [] ∈ˢ eval _ φ σ₀ ρ₀ t
    dsimp only [t, φ]
    solvePackageType
  ·
    change vs.length = 0 at len
    obtain rfl : vs = [] := List.length_eq_zero_iff.mp len
    let t : ConLeche.Expr := .sort (.succ .zero)
    let φ := ConLeche.Level.assign [] []
    change WellDenotedTy _ φ σ₀ ρ₀ t ∧ package m.M ConLeche.charName [] ∈ˢ eval _ φ σ₀ ρ₀ t
    dsimp only [t, φ]
    solvePackageType
  ·
    change vs.length = 1 at len
    obtain ⟨k, rfl⟩ := List.length_eq_one_iff.mp len
    let u := names.levelParam 0
    let t : ConLeche.Expr := .forallE (.sort (.succ (.param u))) (.sort (.succ (.param u)))
    let φ := ConLeche.Level.assign [u] [k]
    change WellDenotedTy _ φ σ₀ ρ₀ t ∧ package m.M ConLeche.listName [k] ∈ˢ eval _ φ σ₀ ρ₀ t
    dsimp only [t, φ]
    solvePackageType
  ·
    change vs.length = 1 at len
    obtain ⟨k, rfl⟩ := List.length_eq_one_iff.mp len
    let u := names.levelParam 0
    let t : ConLeche.Expr := .forallE (.sort (.succ (.param u))) (.app (.const ConLeche.listName [.param u]) (.bvar 0))
    let φ := ConLeche.Level.assign [u] [k]
    change WellDenotedTy _ φ σ₀ ρ₀ t ∧ package m.M ConLeche.listNilName [k] ∈ˢ eval _ φ σ₀ ρ₀ t
    dsimp only [t, φ]
    solvePackageType
  ·
    change vs.length = 1 at len
    obtain ⟨k, rfl⟩ := List.length_eq_one_iff.mp len
    let u := names.levelParam 0
    let t : ConLeche.Expr := .forallE (.sort (.succ (.param u))) (.forallE (.bvar 0) (.forallE (.app (.const ConLeche.listName [.param u]) (.bvar 1)) (.app (.const ConLeche.listName [.param u]) (.bvar 2))))
    let φ := ConLeche.Level.assign [u] [k]
    change WellDenotedTy _ φ σ₀ ρ₀ t ∧ package m.M ConLeche.listConsName [k] ∈ˢ eval _ φ σ₀ ρ₀ t
    dsimp only [t, φ]
    solvePackageType
  ·
    change vs.length = 0 at len
    obtain rfl : vs = [] := List.length_eq_zero_iff.mp len
    let t : ConLeche.Expr := .forallE (.const ConLeche.natName []) (.const ConLeche.charName [])
    let φ := ConLeche.Level.assign [] []
    change WellDenotedTy _ φ σ₀ ρ₀ t ∧ package m.M ConLeche.charOfNatName [] ∈ˢ eval _ φ σ₀ ρ₀ t
    dsimp only [t, φ]
    solvePackageType
  ·
    change vs.length = 0 at len
    obtain rfl : vs = [] := List.length_eq_zero_iff.mp len
    let t : ConLeche.Expr := .forallE (.app (.const ConLeche.listName [.zero]) (.const ConLeche.charName [])) (.const ConLeche.stringName [])
    let φ := ConLeche.Level.assign [] []
    change WellDenotedTy _ φ σ₀ ρ₀ t ∧ package m.M ConLeche.stringOfListName [] ∈ˢ eval _ φ σ₀ ρ₀ t
    dsimp only [t, φ]
    solvePackageType


private theorem modeled (V : Type _) [SetTheory V] : Nonempty (EnvModel V target) := by
  obtain ⟨m, _, _⟩ := basisS_natK consTransport (EnvModel.empty (V := V)) (env₂ := base)
    ⟨rfl,rfl,rfl,rfl,rfl⟩
  have ag : AgreeOn base m.M (package m.M) := fun n found => by funext ks; simp [package,found]
  let m₀ := m.agree ag (m.laws.agree m.wf ag)
    fun D hD => LfpOk.transport m.wf ag (fun _ _ hf _ => hf) (m.lfp_ok D hD)
  have h₀ : m₀.M = package m.M := rfl

  obtain ⟨m₁, h₁⟩ := extend m₀ (cv 0) (by decide) (by decide) (by decide) (by decide)
    (by rw [h₀]; exact packageTyping m _ (by decide))
  replace h₁ := h₁.trans h₀
  obtain ⟨m₂, h₂⟩ := extend m₁ (cv 4) (by decide) (by decide) (by decide) (by decide)
    (by rw [h₁]; exact packageTyping m _ (by decide))
  replace h₂ := h₂.trans h₁
  obtain ⟨m₃, h₃⟩ := extend m₂ (cv 7) (by decide) (by decide) (by decide) (by decide)
    (by rw [h₂]; exact packageTyping m _ (by decide))
  replace h₃ := h₃.trans h₂
  obtain ⟨m₄, h₄⟩ := extend m₃ (cv 2) (by decide) (by decide) (by decide) (by decide)
    (by rw [h₃]; exact packageTyping m _ (by decide))
  replace h₄ := h₄.trans h₃
  obtain ⟨m₅, h₅⟩ := extend m₄ (cv 3) (by decide) (by decide) (by decide) (by decide)
    (by rw [h₄]; exact packageTyping m _ (by decide))
  replace h₅ := h₅.trans h₄
  obtain ⟨m₆, h₆⟩ := extend m₅ (cv 5) (by decide) (by decide) (by decide) (by decide)
    (by rw [h₅]; exact packageTyping m _ (by decide))
  replace h₆ := h₆.trans h₅
  obtain ⟨m₇, h₇⟩ := extend m₆ (cv 1) (by decide) (by decide) (by decide) (by decide)
    (by rw [h₆]; exact packageTyping m _ (by decide))
  exact ⟨m₇⟩

private theorem slots {c : Nat} (h : c < 8) :
    c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega

private theorem agrees : EnvironmentAgreement Examples.stringEnv names target := by
  constructor
  · intro c p t k cls _ _; change (0 : Nat) = k at cls; omega
  · intro _ _ _ _ addr; cases addr
  · intro c _ _ flag addr _; dsimp [Examples.stringEnv] at addr; split at addr <;> (try split at addr) <;> first | contradiction | (subst_vars; cases addr; rfl)
  · intro c p t pin decl
    obtain ⟨lt, _, _, _⟩ := decl
    rcases lt with lt | rfl | rfl <;> try contradiction
    rcases slots lt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | cases pin
  · rintro c arity p pin ⟨addr, lt, _, _, _⟩
    rcases lt with lt | rfl | rfl <;> try contradiction
    rcases slots lt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases addr <;> rfl
  · intro c p t pin decl
    change (c == 6) = true at pin
    obtain rfl : c = 6 := by simpa using pin
    rfl
  · rintro c n p t ⟨lt,rfl,rfl,rfl⟩
    rcases lt with lt | rfl | rfl
    · rcases slots lt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_,rfl,rfl,by decide,rfl⟩
    all_goals exact ⟨_,rfl,rfl,by decide,rfl⟩
  · intro _ _ _ _ _ _ h; contradiction

theorem literalSlots : StringSlots Examples.stringEnv :=
  ⟨⟨⟨18,1,_,rfl,by decide,rfl,rfl,rfl⟩,⟨19,1,_,rfl,by decide,rfl,rfl,rfl⟩⟩,
    ⟨1,1,rfl,by decide,rfl,rfl,rfl⟩,⟨2,1,rfl,by decide,rfl,rfl,rfl⟩,
    ⟨3,1,rfl,by decide,rfl,rfl,rfl⟩,⟨5,1,rfl,by decide,rfl,rfl,rfl⟩⟩

theorem stringPackage (V : Type _) [SetTheory V] :
    ∃ (source : Environment) (names : Names) (env : ConLeche.Env) (m : EnvModel V env),
      CoreSoundness.Agreements source RecursorRows.emptyDeclarations names env ∧
      (∀ φ : ConLeche.Name → Nat, Rules.RulesInputs m φ) ∧
      Check source (.strLit "λ") (.const 0 []) ∧
      ∃ arg, DefEq source (.strLit "λ") (.app (.const 1 []) arg) true := by
  obtain ⟨m⟩ := modeled V
  have checked : Check Examples.stringEnv (.strLit "λ") (.const 0 []) :=
    .check_string _ 0 1 _ rfl ⟨by decide,rfl,rfl,rfl⟩ literalSlots ⟨rfl,rfl⟩
  refine ⟨Examples.stringEnv, names, target, m.normalize, emptyAgreement agrees (fun _ _ _ _ h => h.elim) (fun _ => rfl),
    rulesInputsS_of m.normalize m.normalize_offBase, checked, Examples.charCons 'λ' Examples.charNil, ?_⟩
  have chars : StringList Examples.stringEnv "λ" 1 Examples.charNil :=
    .string_list_nil _ 2 4 1 1 rfl ⟨rfl,by decide,rfl,rfl,rfl⟩ ⟨rfl,by decide,rfl,rfl,rfl⟩
  have full : StringList Examples.stringEnv "λ" 0 (Examples.charCons 'λ' Examples.charNil) :=
    .string_list_cons _ 3 4 5 1 1 1 _ _ chars ⟨rfl,by decide,rfl,rfl,rfl⟩
      ⟨rfl,by decide,rfl,rfl,rfl⟩ ⟨rfl,by decide,rfl,rfl,rfl⟩ rfl
  have ofList : stringConstant Examples.stringEnv 1 .ofList 0 1 := ⟨rfl,by decide,rfl,rfl,rfl⟩
  exact .defeq_string _ _ _ _ _ _ true _ (.string_expand _ _ _ _ _ full ofList checked)
    ofList (Or.inl rfl) (fun ne => (ne rfl).elim) ⟨rfl,rfl,Or.inr rfl⟩

end VLean.CoreSoundness.StringWitness
