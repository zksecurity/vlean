import Proof.Families.RecursiveFrame
import Proof.Families.IndexedInstances

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

theorem RecursiveFrame.parameterTypes {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member)
    (family : RecursiveMember roles ann Γ b member)
    (openFormer : Opens ann Γ false 0 o.shifted (o.params ++ o.indices) (o.paramDomains ++ o.indexDomains) o.terminal)
    (closed : Closed b.numUniverses member.former.type) (n : Names) {E : ConLeche.Env} (m : EnvModel V E)
    (ag : Agreements Γ.1 Γ.2 n E) (isorts : List (List ConLeche.Level)) (φ : ConLeche.Name → Nat) :
    TeleTy ((BlockData.ofRun m.M (o.shape n) isorts).toLfp.pars 0 φ) := by
  let ψ := restrictLv (familyFormals b.numUniverses) φ
  let T := preparedFormer b n member.former.type (o.params ++ o.indices) o.result
  have ft := formedShift closed family.formed o.former.shift n m ag ψ
  have read := (openFormer.sharedLocals m (agreementsAtFormals (Γ := Γ) ag b.recFormals) ft).take o.params.length
  rw [List.take_append_length] at read
  have typed := teleTy_of_eq (indexedPreparedParameters (w := o.result) closed family.formed o.former.shift
    openFormer n m ag φ) read.teleTy
  change TeleTy (teleS m.M φ b.numParams T)
  rwa [← o.former.paramCount]

theorem RecursiveFrame.constructorInstance {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member)
    (n : Names) {E : ConLeche.Env} (m : EnvModel V E)
    (M₀ : ConLeche.Name → List Nat → V) (isorts : List (List ConLeche.Level))
    (recorded : (BlockData.ofRun M₀ (o.shape n) isorts).toLfp ∈ m.lfpBlocks)
    (constructors : ∀ j : Fin member.ctors.length, E.find? (n.constant member.ctors[j].index) =
      some (.ctorInfo (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses))
        b.numParams member.ctors[j].numFields (n.constant member.former.index)))
    (j : Fin member.ctors.length) {φ : ConLeche.Name → Nat} {ps fs : List V} {i : V} :
    let D := (BlockData.ofRun M₀ (o.shape n) isorts).toLfp
    FitsS (D.params φ) ps → D.HFits φ ps (D.carrier φ ps) i 0 j fs →
    ∃ (ds raw : List ConLeche.Expr),
      (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type.stripPis
        (b.numParams + member.ctors[j].numFields) = some (ds,
          ConLeche.Expr.mkAppN (.const (n.constant member.former.index) ((familyFormals b.numUniverses).map .param))
            (ConLeche.structPsAt member.ctors[j].numFields b.numParams ++ raw)) ∧
      FitsS (teleS m.M φ (b.numParams + member.ctors[j].numFields)
        (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type) (ps ++ fs) ∧
      ∀ σ, raw.map (eval m.M φ σ (pushList (ps ++ fs) ConLeche.ρ₀)) = projList (D.nIdx 0) i := by
  intro D hp hf
  let cv := member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)
  let parent := n.constant member.former.index
  have hc : 0 < D.k := Nat.zero_lt_succ _
  have ct := o.ctorAt n j
  have nm : D.ctorName 0 j = cv.name := congrArg (·.1.name) ct
  have nf : D.nF 0 j = member.ctors[j].numFields := congrArg Prod.snd ct
  have found : E.find? (D.ctorName 0 j) = some (.ctorInfo cv D.nP (D.nF 0 j) parent) := by
    rw [nm,nf]; exact constructors j
  have read := (m.lfp_ok D recorded).2.2.2.1.2 0 hc j hf.1
  obtain ⟨other,q,look,noVar,_,_⟩ := read
  obtain rfl := (ConLeche.ConstantInfo.ctorInfo.inj (Option.some.inj (look.symm.trans found))).1
  obtain ⟨stored,p,k,key,get,ds,raw,strip⟩ := (m.lfp_ok D recorded).2.2.2.2.1.2 0 hc j hf.1
  obtain ⟨rfl,rfl,rfl,_⟩ := ConLeche.ConstantInfo.ctorInfo.inj (Option.some.inj (get.symm.trans found))
  have stripSome : (cv.type.stripPis (D.nP + D.nF 0 j)).isSome = true := by rw [strip]; rfl
  have fits := storedConstructorFit m (D := D) recorded hc found stripSome hp hf
  have values := constructorIndexValues m (D := D) recorded hc found noVar strip hp hf
  rw [nf] at strip fits
  exact ⟨ds,raw,strip,fits,values⟩

end VLean.Core.Families
