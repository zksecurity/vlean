import Proof.Families.Formation
import Proof.TermAdmission.CheckedReferences
import ConLeche.Model.Inductives.BlockInstall

set_option autoImplicit false
namespace VLean.Core.Families
open VLean.CoreSoundness
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

private theorem levelsDefined (names : Names) (ps : List ConLeche.Name) (u : Level) (h : lpb u ≤ ps.length) :
    (level (declarationNames names ps) u).allParamsDefined ps = true := by
  induction u <;> simp_all [level, lpb, ConLeche.Level.allParamsDefined, Nat.max_le]
  case param i =>
    have hi : i < ps.length := by omega
    simp [declarationNames, List.getElem?_eq_getElem hi]

theorem templateLevels (names : Names) (ps : List ConLeche.Name) (e : Expr) (h : exprLpb e ≤ ps.length) :
    (term (declarationNames names ps) id e).allLevelParamsDefined ps = true := by
  induction e <;> simp_all [term, exprLpb, ConLeche.Expr.allLevelParamsDefined, Nat.max_le, levelsDefined]
  case const c us =>
    intro u hu
    apply levelsDefined
    induction us with
    | nil => cases hu
    | cons x xs ih =>
      change max (lpb x) _ ≤ _ at h
      rcases List.mem_cons.mp hu with rfl | mem
      · exact (Nat.max_le.mp h).1
      · exact ih ((Nat.max_le.mp h).2) mem

/-- A staged former needs only a value of its declared type. This lets
the constructor checks be read at a candidate, before proving closure
of the least-fixed-point operator. -/
theorem installFormerValue {b : Block} {member : Member} {Γ : Context}
    (formed : ∃ u, HasSort Γ member.former.type u) (closed : Closed b.numUniverses member.former.type)
    (p : ConLeche.BlockShape)
    (names : Names) (cv : ConLeche.ConstantVal)
    (record : cv = ⟨names.constant member.former.index,p.lps,
      term (declarationNames names p.lps) id member.former.type⟩)
    (arity : p.lps.length = b.numUniverses) (declared : (blkMem p 0).declared = cv)
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    (L : List Nat → V)
    (memberAt : ∀ vs, vs.length = p.lps.length →
      L vs ∈ˢ evalS m.M (ConLeche.Level.assign p.lps vs) cv.type)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 (declarationNames names p.lps) env)
    (fresh : env.find? cv.name = none) (ordinary : ConLeche.reservedBasisNames.contains cv.name = false)
    (lit : ConLeche.litGuardNames.contains cv.name = false)
    (op : cv.name ∉ ConLeche.natOpNames) (divmod : cv.name ∉ ConLeche.natDivModNames)
    (off : OffBase env m.M) (cover : LfpCover m []) :
    let caps := ConLeche.blockCapsAt p 0 b.recursive
    let E := env.consC (.indInfo cv caps)
    ∃ m' : EnvModel V E, AgreeOn env m.M m'.M ∧ OffBase E m'.M ∧
      LfpCover m' [cv.name] ∧ m'.M cv.name = L ∧
      E.find? cv.name = some (.indInfo cv caps) ∧ m'.lfpBlocks = m.lfpBlocks := by
  let caps := ConLeche.blockCapsAt p 0 b.recursive
  let c := ConLeche.ConstantInfo.indInfo cv caps
  change env.find? c.name = none at fresh
  change ConLeche.litGuardNames.contains c.name = false at lit
  obtain ⟨sort,formed⟩ := formed
  have res : cv.type.constsResolve env = true := by
    obtain ⟨_,check,_⟩ := formed
    rw [record]
    exact VLean.TermAdmission.closedCheckResolves m ag.environment check closed.1
  have noVar : ∀ (n : Names) (t : Expr), t.fvb = 0 → (term n id t).hasFvar = false := by
    intro n t
    induction t <;> simp_all [Expr.fvb,term,ConLeche.Expr.hasFvar]
  have bounded : (term (declarationNames names p.lps) id member.former.type).looseBVarsBounded 0 = true := by
    apply ConLeche.Expr.looseBVarsBounded_iff.mpr
    rw [boundedTerm,closed.2.1]
    exact Nat.le_refl _
  have defined := templateLevels names p.lps member.former.type (arity.symm ▸ closed.2.2)
  have agree := agreeOn_MWith (M := m.M) L fresh
  have typedLeaf : ConstTy (MWith m.M c.name L) c := by
    apply constTyS_of_rows m fresh res
    intro vs len
    have form : cv.levelParams = p.lps := by rw [record]
    change vs.length = cv.levelParams.length at len
    refine ⟨?_,?_⟩
    · change WellDenotedTy m.M _ _ _ cv.type
      rw [record]
      exact formed.closedDenotation m ag closed _
    · change L vs ∈ˢ evalS m.M (ConLeche.Level.assign cv.levelParams vs) cv.type
      rw [form]
      exact memberAt vs (len.trans (congrArg List.length form))
  have nr : ∀ a b d e f, c ≠ .recInfo a b d e f := fun _ _ _ _ _ h => nomatch h
  have nc : ∀ a b d e, c ≠ .ctorInfo a b d e := fun _ _ _ _ h => nomatch h
  have wf : ConLeche.EnvWF (env.consC c) := by
    apply ConLeche.EnvWF.cons (ConLeche.litShapeOk_of_not_lit lit) m.wf _
      _ (.of_not_ctor nc) (.of_not_rec nr)
    · unfold ConLeche.ConstWF
      exact ⟨by rw [show c.toConstantVal = cv from rfl,record]; exact noVar _ _ closed.1,
        by rw [show c.toConstantVal = cv from rfl,record]; exact defined,
        ConLeche.Expr.constsResolve_mono res,by rw [show c.toConstantVal = cv from rfl,record]; exact bounded,
        (fun _ _ _ h => nomatch h),(fun _ _ _ _ _ h => nomatch h)⟩
    · intro cv' caps' h
      change ConLeche.ConstantInfo.indInfo _ _ = .indInfo cv' caps' at h
      cases h
      change caps.neverZero = true → (ConLeche.formerZ cv).isNever = true
      rw [← declared]
      exact fun yes => (ConLeche.blockCapsAt_neverZero p 0 b.recursive).symm.trans yes
  obtain ⟨m',hM,hB⟩ := harvestCons m L fresh wf ordinary nr nc typedLeaf
    (Defn.of_not_defn fun _ _ _ h => nomatch h)
    (reduceOpsS_cons_fresh m.laws.reduce_ops fresh agree (Or.inl (fun _ h => nomatch h)))
    (ownedLawsS_fresh m fresh wf op divmod nr) (consTransport.lfp m fresh wf agree)
  have head : m'.M cv.name = L := by rw [hM]; apply MWith_self
  refine ⟨m',by rw [hM]; exact agree,by rw [hM]; exact offBase_MWith off L,?_,head,ConLeche.Env.find?_cons_self _ _,hB⟩
  apply cover.cons fresh hB (fun _ hn => nomatch hn) (fun _ _ _ => Or.inr List.mem_cons_self)
    (fun n hn => Or.inr (List.mem_singleton.mp hn))
  intro _ _ _ _ h
  exact nomatch h

theorem installFormer {b : Block} {member : Member} {Γ : Context}
    (formed : ∃ u, HasSort Γ member.former.type u) (closed : Closed b.numUniverses member.former.type)
    (p : ConLeche.BlockShape) (indexSorts : List (List ConLeche.Level)) (present : 0 < p.k)
    (names : Names) (cv : ConLeche.ConstantVal)
    (record : cv = ⟨names.constant member.former.index,p.lps,
      term (declarationNames names p.lps) id member.former.type⟩)
    (arity : p.lps.length = b.numUniverses) (declared : (blkMem p 0).declared = cv)
    (ds : List ConLeche.Expr) (u : ConLeche.Level)
    (tele : (blkMem p 0).cvT.type.stripPis (p.nP + (blkMem p 0).nIdx) = some (ds,.sort u))
    (sameLevel : ∀ φ, u.eval φ = p.resSort.eval φ)
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    (formation : ∀ φ, evalS m.M φ cv.type = evalS m.M φ (blkMem p 0).cvT.type)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 (declarationNames names p.lps) env)
    (fresh : env.find? cv.name = none) (ordinary : ConLeche.reservedBasisNames.contains cv.name = false)
    (lit : ConLeche.litGuardNames.contains cv.name = false)
    (op : cv.name ∉ ConLeche.natOpNames) (divmod : cv.name ∉ ConLeche.natDivModNames)
    (off : OffBase env m.M) (cover : LfpCover m []) :
    let caps := ConLeche.blockCapsAt p 0 b.recursive
    let E := env.consC (.indInfo cv caps)
    ∃ m' : EnvModel V E, AgreeOn env m.M m'.M ∧ OffBase E m'.M ∧
      LfpCover m' [cv.name] ∧ m'.M cv.name = (BlockData.ofRun m.M p indexSorts).formerLeaf 0 ∧
      E.find? cv.name = some (.indInfo cv caps) ∧ m'.lfpBlocks = m.lfpBlocks := by
  let d := BlockData.ofRun m.M p indexSorts
  apply installFormerValue formed closed p names cv record arity declared m (d.formerLeaf 0)
    _ ag fresh ordinary lit op divmod off cover
  intro vs _
  let φ := ConLeche.Level.assign p.lps vs
  have eq := ofStored_former_eval (V := V) (M₀ := m.M) (names := p.memberNames)
    (lps := p.lps) (k := p.k) (nP := p.nP) (resSort := p.resSort)
    (nIdx := fun j => (blkMem p j).nIdx) (formerTy := fun j => (blkMem p j).cvT.type)
    (u := fun j ψ => idxUniv (restrictLv p.lps ψ) (indexSorts.getD j []))
    (nctors := fun j => (blkMem p j).ctors.length) (ctorName := fun j k => (blkCtor p j k).1.name)
    (nF := fun j k => (blkCtor p j k).2) (crest := blkCrest p) (idxArgs := blkIdxArgs p)
    (mm := 0) (by rw [tele]; rfl) (stripPis_snd_eq_piBody _ tele).symm sameLevel φ
  rw [formation,eq]
  exact BlockData.formerLeaf_mem (d := d) present vs (TeleEq.refl _)

end VLean.Core.Families
