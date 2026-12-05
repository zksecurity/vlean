import Proof.Families.ConstructorInputs
import ConLeche.Model.Inductives.BlockInstall

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness Locality VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

structure ConstructorAt (p : ConLeche.BlockShape) (j : Nat) (EF : ConLeche.Env)
    (M₀ MF : ConLeche.Name → List Nat → V) : Type _ extends ConstructorSyntax p 0 j where
  noVar : (blkCtor p 0 j).1.type.hasFvar = false
  levels : (blkCtor p 0 j).1.type.allLevelParamsDefined p.lps = true
  lbr : (blkCtor p 0 j).1.type.looseBVarsBounded 0 = true
  refs : (blkCtor p 0 j).1.type.constsResolve EF = true
  wellTyped : ∀ φ, WellDenotedTy MF φ ConLeche.σ₀ ConLeche.ρ₀ (blkCtor p 0 j).1.type
  parameters : ∀ φ, TeleEq (teleS MF φ p.nP (blkCtor p 0 j).1.type) ((BlockData.ofRun M₀ p [[]]).params φ)
  small : ∀ φ ps, FitsS ((BlockData.ofRun M₀ p [[]]).params φ) ps → (∃ η, p.resSort.eval η ≠ 0) →
    ∀ hs, TeleIn (p.resSort.eval φ) ((BlockData.ofRun M₀ p [[]]).fields φ 0 j ps hs)

theorem ConstructorAt.domainRefs {p : ConLeche.BlockShape} {j : Nat} {EF : ConLeche.Env}
    {M MF : ConLeche.Name → List Nat → V} (row : ConstructorAt p j EF M MF) :
    ∀ a ∈ row.ds, a.constsResolve EF = true := by
  have refs := nestCanonCrest_constsResolve row.refs row.canonical
  have cut := row.crest
  generalize he : blkCrest p 0 j = e at refs cut
  generalize hd : (blkCtor p 0 j).2 = k at cut
  generalize hz : ConLeche.Expr.fvar (p.nP+0) (.sort .zero) = z at cut
  generalize hs : row.ds = ds at cut ⊢
  clear he hd hz hs
  induction k generalizing e ds with
  | zero => obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj cut); simp
  | succ k ih =>
    cases e <;> try contradiction
    case forallE a body =>
      obtain ⟨⟨xs,t⟩,h,r⟩ := Option.map_eq_some_iff.mp cut
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj r
      exact List.forall_mem_cons.mpr ⟨(Bool.and_eq_true_iff.mp refs).1,ih body (Bool.and_eq_true_iff.mp refs).2 xs h⟩

theorem FormerOpening.constructorRows {roles ann Γ b member} (family : PlainMember roles ann Γ b member)
    (o : FormerOpening ann Γ b member) (ctors : o.Certifies roles)
    (fc : Closed b.numUniverses member.former.type) (cc : ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    (n : Names) (inj : Function.Injective n.constant) {E EF : ConLeche.Env} (m : EnvModel V E) (mF : EnvModel V EF)
    (ag : CoreSoundness.Recursive.Agreements Γ.1 Γ.2 n E) (old : CoreSoundness.Recursive.Agreements Γ.1 Γ.2 n EF)
    (staged : let G := withTypes Γ b roles b.formers
      CoreSoundness.Recursive.Agreements G.1 G.2 n EF)
    (agree : AgreeOn E m.M mF.M) (literals : ∀ nm ∈ ConLeche.litGuardNames, m.M nm = mF.M nm)
    (cl : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (off : AgreeOff EF (o.blockShape n).memberNames m.M mF.M)
    (j : Nat) (hj : j < member.ctors.length) : Nonempty (ConstructorAt (o.blockShape n) j EF m.M mF.M) := by
  let p := o.blockShape n
  let c := member.ctors[j]
  let T := (c.toConstant.translate n p.lps).type
  have mem : c ∈ member.ctors := List.getElem_mem ..
  have cnt := o.count
  obtain ⟨pre,mot,mn,er,row⟩ := ctors c mem
  obtain ⟨syntaxC⟩ := family.constructorSyntax n inj (preparedFormer b n member.former.type o.params o.w)
    (preparedLevel b n o.w) cc j hj
  let ns := declarationNames n p.lps
  have atCtor := o.ctorAt n j hj
  have ht : (blkCtor p 0 j).1.type = T := congrArg (fun x => x.1.type) atCtor
  have cfields : (blkCtor p 0 j).2 = c.numFields := congrArg Prod.snd atCtor
  obtain ⟨u,formed⟩ := row.formed
  obtain ⟨_,check,_⟩ := (show HasSort _ _ _ from formed)
  have sg := agreementsAtFormals (Γ := withTypes Γ b roles b.formers) staged p.lps
  have resolved : T.constsResolve EF = true := TermAdmission.closedCheckResolves mF sg.environment check (cc c mem).1
  have noVar : T.hasFvar = false := by
    suffices ∀ e : Expr, e.fvb = 0 → (term ns id e).hasFvar = false from this c.type (cc c mem).1
    intro e; induction e <;> simp_all [Expr.fvb,term,ConLeche.Expr.hasFvar]
  have fit (φ) := row.fixedPointFields family o.shift o.opened o.sameLevel fc (cc c mem) n m mF ag old staged agree literals cl φ
  have arity : p.lps.length = b.numUniverses := by change (familyFormals _).length = _; simp [familyFormals]
  refine ⟨⟨syntaxC,ht ▸ noVar,?_,?_,ht ▸ resolved,?_,?_,?_⟩⟩
  · rw [ht]; exact templateLevels n p.lps _ (arity ▸ (cc c mem).2.2)
  · rw [ht]; apply ConLeche.Expr.looseBVarsBounded_iff.mpr
    change (term ns id c.type).bvarBound ≤ 0
    rw [boundedTerm,(cc c mem).2.1]; exact Nat.le_refl _
  · rw [ht]; exact formed.closedDenotation mF sg (arity ▸ cc c mem)
  · intro φ; rw [ht]; have h := (fit φ).1; rw [cnt] at h; exact h
  · intro φ ps hp positive hs
    have small := (fit φ).2
    rw [cnt] at small
    have len : ps.length = p.nP := hp.length_eq
    have value := syntaxC.fieldValues off [[]] φ ps hs len (ht ▸ noVar) (ht ▸ resolved)
    change (BlockData.ofRun m.M (o.blockShape n) [[]]).fields φ 0 j ps hs = _ at value
    rw [value]
    change TeleIn _ (evalTele _ _ _ (blkCtor p 0 j).2 _ (piBody _ (blkCtor p 0 j).1.type))
    rw [ht,cfields]
    exact small ps hp positive

end VLean.Core.Families
