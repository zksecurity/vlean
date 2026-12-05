import Proof.Families.DirectSyntax

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

theorem DirectField.constructorAt {ann Γ b member l j field}
    (hj : j < member.ctors.length) (h : DirectField ann Γ b member member.ctors[j] l field)
    (np : b.numParams = 0) (n : Names) (inj : Function.Injective n.constant)
    (closed : Closed b.numUniverses member.ctors[j].type) (formerSort : member.former.type = .sort l)
    {E : ConLeche.Env} (m : EnvModel V E)
    {ci : ConLeche.ConstantInfo}
    (former : ci.toConstantVal = member.former.translate n (familyFormals b.numUniverses))
    (mF : EnvModel V (E.consC ci))
    (hit : (E.consC ci).find? (n.constant member.former.index) = some ci)
    (ag : Agreements Γ.1 Γ.2 n E) (agree : AgreeOn E m.M mF.M)
    (off : AgreeOff (E.consC ci) (directBlock b member n l).memberNames m.M mF.M) :
    Nonempty (ConstructorAt (directBlock b member n l) j (E.consC ci) m.M mF.M) := by
  let p := directBlock b member n l
  let ns := declarationNames n p.lps
  let c := member.ctors[j]
  let T := term ns id c.type
  let k := n.constant member.former.index
  let head := ConLeche.Expr.const k (p.lps.map .param)
  let d := BlockData.ofRun m.M p [[]]
  have pc : p.nP = 0 := np
  have atCtor := directBlock.ctorAt (b := b) n l j hj
  change blkCtor p 0 j = _ at atCtor
  have ht : (blkCtor p 0 j).1.type = T := congrArg (fun x => x.1.type) atCtor
  have count : (blkCtor p 0 j).2 = c.numFields := congrArg Prod.snd atCtor
  have headTranslation : term ns id (.const member.former.index (universes b.numUniverses 0)) = head :=
    congrArg (ConLeche.Expr.const k) (rawLevels n b.numUniverses)
  have noVar : (blkCtor p 0 j).1.type.hasFvar = false := ht ▸ translatedNoVars ns _ closed.1
  have headRef : head.constsResolve (E.consC ci) := by
    change ((E.consC ci).find? k).isSome = true
    rw [hit]; rfl
  have headTy (φ : ConLeche.Name → Nat) (ρ : Nat → V) :
      WellDenotedTy mF.M φ ConLeche.σ₀ ρ head := by
    have length : (p.lps.map ConLeche.Level.param).length = ci.toConstantVal.levelParams.length := by
      rw [former,List.length_map]; rfl
    have mem := (mF.const_at hit length φ ConLeche.σ₀ ρ).2
    have atType := congrArg ConLeche.ConstantVal.type former
    change ci.toConstantVal.type = term ns id member.former.type at atType
    rw [formerSort] at atType
    rw [atType] at mem
    change eval mF.M φ ConLeche.σ₀ ρ head ∈ˢ (univ _ : V) at mem
    exact ⟨by simp [head],IsTy_of_mem_univ mem⟩
  have fieldFacts : T.constsResolve (E.consC ci) = true ∧
      (∀ φ, WellDenotedTy mF.M φ ConLeche.σ₀ ConLeche.ρ₀ T) ∧
      ∀ φ, TeleIn (p.resSort.eval φ) (evalTele mF.M φ ConLeche.σ₀ c.numFields ConLeche.ρ₀ T) := by
    cases h with
    | nullary nf shape =>
      have eq : T = head := by change term ns id c.type = head; rw [shape]; exact headTranslation
      exact ⟨eq ▸ headRef,fun φ => eq ▸ headTy φ _,by intro φ; rw [nf]; trivial⟩
    | field domain shifted nf shape cd independent sort bare positive shift =>
      have typed : DirectField ann Γ b member c l (some shifted) :=
        .field domain shifted nf shape cd independent sort bare positive shift
      have eq : T = .forallE (term ns id domain) head := by
        change term ns id c.type = _
        rw [shape]; exact congrArg (ConLeche.Expr.forallE (term ns id domain)) headTranslation
      let X := term ns id domain
      have formed (φ : ConLeche.Name → Nat) : X.constsResolve E = true ∧
          WellDenotedTy m.M φ ConLeche.σ₀ ConLeche.ρ₀ X ∧
          evalS m.M φ X ∈ˢ (univ (p.resSort.eval φ) : V) := by
        obtain ⟨A,ty,_,refs,wd,mem⟩ := typed.formedField n m ag φ
        have same := congrArg (fun e => match e with | Expr.pi A _ => A | _ => .bvar 0) (shape.symm.trans ty)
        cases same
        exact ⟨refs,wd,mem⟩
      refine ⟨?_,?_,?_⟩
      · rw [eq]; exact Bool.and_eq_true_iff.mpr ⟨ConLeche.Expr.constsResolve_mono (formed (fun _ => 0)).1,headRef⟩
      · intro φ; rw [eq]
        obtain ⟨refs,wd,_⟩ := formed φ
        refine ⟨?_,IsTy_piV⟩
        rw [WD_forallE]
        exact ⟨(WD_congr_M agree _ refs).mp wd.1,by rw [← eval_congr_M agree _ refs]; exact wd.2,
          fun x _ => (headTy φ _).1,fun x _ => (headTy φ _).2⟩
      · intro φ; rw [nf,eq]; obtain ⟨refs,_,mem⟩ := formed φ
        refine ⟨?_,fun _ _ => trivial⟩
        rw [← eval_congr_M agree _ refs]
        exact mem
  obtain ⟨syntaxC⟩ := h.constructorSyntax hj np n inj closed
  have refs : (blkCtor p 0 j).1.type.constsResolve (E.consC ci) = true := ht ▸ fieldFacts.1
  change Nonempty (ConstructorAt p j (E.consC ci) m.M mF.M)
  refine ⟨⟨syntaxC,noVar,?_,?_,refs,by rw [ht]; exact fieldFacts.2.1,?_,?_⟩⟩
  · rw [ht]
    apply templateLevels
    change exprLpb c.type ≤ (familyFormals b.numUniverses).length
    simpa [familyFormals] using closed.2.2
  · rw [ht]; apply ConLeche.Expr.looseBVarsBounded_iff.mpr
    rw [boundedTerm,closed.2.1]; exact Nat.le_refl _
  · intro φ
    change TeleEq (teleS mF.M φ p.nP (blkCtor p 0 j).1.type)
      (teleS m.M φ p.nP (blkMem p 0).cvT.type)
    generalize p.nP = k at pc ⊢
    subst k
    exact TeleEq.refl _
  · intro φ ps fit _ hs
    have len : ps.length = p.nP := fit.length_eq
    have empty : ps = [] := List.length_eq_zero_iff.mp (len.trans pc)
    subst ps
    rw [syntaxC.fieldValues off [[]] φ [] hs len noVar refs,ht]
    have sized (k : Nat) (eq : k = c.numFields) :
        TeleIn (p.resSort.eval φ) (evalTele mF.M φ ConLeche.σ₀ k ConLeche.ρ₀ T) := by
      subst k; exact fieldFacts.2.2 φ
    change TeleIn (p.resSort.eval φ)
      (evalTele mF.M φ ConLeche.σ₀ (blkCtor p 0 j).2 (pushList [] ConLeche.ρ₀) (piBody p.nP T))
    simpa only [pc,piBody,pushList] using sized _ count

end VLean.Core.Families
