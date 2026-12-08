import Proof.Families.RecursiveStoredCrest
import Proof.Families.RecursiveFields
import Proof.Families.RecursiveOpening
import Proof.Families.RecursiveFrame
import Proof.Families.IndexedRows

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness Locality VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- One recursive constructor in the model containing its former. Field
smallness is not recorded here: recursive fields read the carrier, so it
is only available at sized candidates. -/
structure RecursiveConstructorAt (p : ConLeche.BlockShape) (j : Nat) (E : ConLeche.Env)
    (M M' : ConLeche.Name → List Nat → V) (isorts : List (List ConLeche.Level))
    extends RecursiveStoredCrest p 0 j where
  noVar : (blkCtor p 0 j).1.type.hasFvar = false
  levels : (blkCtor p 0 j).1.type.allLevelParamsDefined p.lps = true
  lbr : (blkCtor p 0 j).1.type.looseBVarsBounded 0 = true
  refs : (blkCtor p 0 j).1.type.constsResolve E = true
  typed : ∀ φ, WellDenotedTy M' φ ConLeche.σ₀ ConLeche.ρ₀ (blkCtor p 0 j).1.type
  params : ∀ φ, TeleEq (teleS M' φ p.nP (blkCtor p 0 j).1.type) ((BlockData.ofRun M p isorts).params φ)

theorem RecursiveFrame.constructorAt {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member)
    (family : RecursiveMember roles ann Γ b member)
    (opening : Opens ann Γ false 0 o.shifted (o.params ++ o.indices) (o.paramDomains ++ o.indexDomains) o.terminal)
    (fc : Closed b.numUniverses member.former.type) (cc : ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    (n : Names) (inj : Function.Injective n.constant) {E F : ConLeche.Env} (m : EnvModel V E) (mF : EnvModel V F)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (old : CoreSoundness.Agreements Γ.1 Γ.2 n F)
    (staged : let G := withTypes Γ b roles b.formers; CoreSoundness.Agreements G.1 G.2 n F)
    (agree : AgreeOn E m.M mF.M) (literals : ∀ k ∈ ConLeche.litGuardNames, m.M k = mF.M k)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (isorts : List (List ConLeche.Level)) (j : Fin member.ctors.length) :
    Nonempty (RecursiveConstructorAt (o.shape n) j F m.M mF.M isorts) := by
  let c := member.ctors[j]
  let p := o.shape n
  let ns := declarationNames n p.lps
  let T := (c.toConstant.translate n p.lps).type
  have hit := o.ctorAt n j
  have eqT : (blkCtor p 0 j).1.type = T := congrArg (·.1.type) hit
  obtain ⟨minor,flag,_,_,recursive,_,cert⟩ := o.constructors j
  have order : OrderedBinders (o.params ++ .fvar o.motiveDepth o.motiveType :: o.minors) :=
    (orderedOfLocals o.recursor.localOrder).left.left
  have closed := cc c (List.getElem_mem j.isLt)
  obtain ⟨raw⟩ := cert.opening order n inj closed
  obtain ⟨crest⟩ := raw.storedCrest inj o.former.paramCount
    (preparedFormer b n member.former.type (o.params ++ o.indices) o.result) (preparedLevel b n o.result)
    j (List.getElem?_eq_getElem j.isLt)
  have fit (φ) := cert.fixedPointFields family.formed o.former.shift opening o.former.sameLevel fc closed
    n m mF ag old staged agree literals scope φ
  have arity : p.lps.length = b.numUniverses := by change (familyFormals _).length = _; simp [familyFormals]
  have sg := agreementsAtFormals (Γ := withTypes Γ b roles b.formers) staged p.lps
  obtain ⟨u,sort⟩ := cert.formed
  have resolved : T.constsResolve F = true := closedCheckResolves mF sg.environment sort.choose_spec.1 closed.1
  have noVar : T.hasFvar = false := by
    suffices ∀ e : Expr, e.fvb = 0 → (term ns id e).hasFvar = false from this c.type closed.1
    intro e; induction e <;> simp_all [Expr.fvb,term,ConLeche.Expr.hasFvar]
  change RecursiveStoredCrest p 0 j at crest
  refine ⟨⟨crest,eqT ▸ noVar,?_,?_,eqT ▸ resolved,?_,?_⟩⟩
  · rw [eqT]; exact templateLevels n p.lps _ (arity ▸ closed.2.2)
  · rw [eqT]; apply ConLeche.Expr.looseBVarsBounded_iff.mpr
    change (term ns id c.type).bvarBound ≤ 0
    rw [boundedTerm,closed.2.1]; exact Nat.le_refl _
  · rw [eqT]; exact sort.closedDenotation mF sg (arity ▸ closed)
  · intro φ
    rw [eqT]
    have h := (fit φ).1
    rw [o.former.paramCount] at h
    exact h

end VLean.Core.Families
