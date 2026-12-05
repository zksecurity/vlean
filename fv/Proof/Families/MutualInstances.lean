import Proof.Families.MutualFormerBounds
import Proof.Families.MutualFrame
import Proof.Families.MutualCandidateTelescope
import Proof.Families.IndexedInstances

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- Every member's normalized parameter telescope is a telescope of types.
Later members read their shared parameters from the first former. -/
theorem MutualFamily.parameterTypes {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (fixed : withColumns Γ b roles = Γ)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    {n : Names} {E : ConLeche.Env} (m : EnvModel V E) (ag : Agreements Γ.1 Γ.2 n E)
    (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    (isorts : List (List ConLeche.Level)) (i : Fin b.members.length) (φ : ConLeche.Name → Nat) :
    TeleTy ((BlockData.ofRun m.M (family.shape n) isorts).toLfp.pars i φ) := by
  let ψ := restrictLv (familyFormals b.numUniverses) φ
  let ml := family.memberLayout i
  let xs := L.params ++ ml.indices
  have check := (family.memberAt i).former
  have mem := List.getElem_mem i.isLt
  obtain ⟨opening,_,_⟩ := family.replay fixed closed m ag owners scope fresh noRole i
  obtain ⟨context,locals⟩ := family.parameterEvidence fixed closed m ag owners scope fresh noRole
  have prior : BinderContext (declarationNames n b.recFormals) emptyWorld
      (xs.take (if i.val = 0 then 0 else L.params.length)) := by
    split
    · trivial
    · simpa only [xs,List.take_append_length] using context
  have eq := indexedPreparedParametersShared (w := ml.result) (closed _ mem) (family.formed _ mem) check.shift
    opening n m ag φ prior (locals ψ)
  have typed := teleTy_of_eq eq (locals ψ).teleTy
  change TeleTy (teleS m.M φ b.numParams (blkMem (family.shape n) i).cvT.type)
  rw [(family.shape_member n i).1,← family.paramsCount]
  exact typed

/-- A fitting constructor of member `i` read back from the recorded block:
its stored result spine, its full telescope fit, and its result indices. -/
theorem MutualFamily.constructorInstance {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (n : Names) {E : ConLeche.Env} (m : EnvModel V E)
    (M₀ : ConLeche.Name → List Nat → V) (isorts : List (List ConLeche.Level))
    (recorded : (BlockData.ofRun M₀ (family.shape n) isorts).toLfp ∈ m.lfpBlocks)
    (constructors : ∀ (i : Fin b.members.length) (j : Fin b.members[i].ctors.length),
      E.find? (n.constant b.members[i].ctors[j].index) =
        some (.ctorInfo (b.members[i].ctors[j].toConstant.translate n (familyFormals b.numUniverses))
          b.numParams b.members[i].ctors[j].numFields (n.constant b.members[i].former.index)))
    (i : Fin b.members.length) (j : Fin b.members[i].ctors.length)
    {φ : ConLeche.Name → Nat} {ps fs : List V} {x : V} :
    let D := (BlockData.ofRun M₀ (family.shape n) isorts).toLfp
    FitsS (D.params φ) ps → D.HFits φ ps (D.carrier φ ps) x i j fs →
    ∃ (ds raw : List ConLeche.Expr),
      (b.members[i].ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type.stripPis
        (b.numParams + b.members[i].ctors[j].numFields) = some (ds,
          ConLeche.Expr.mkAppN (.const (n.constant b.members[i].former.index) ((familyFormals b.numUniverses).map .param))
            (ConLeche.structPsAt b.members[i].ctors[j].numFields b.numParams ++ raw)) ∧
      FitsS (teleS m.M φ (b.numParams + b.members[i].ctors[j].numFields)
        (b.members[i].ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type) (ps ++ fs) ∧
      ∀ σ, raw.map (eval m.M φ σ (pushList (ps ++ fs) ConLeche.ρ₀)) = projList (D.nIdx i) x := by
  intro D hp hf
  let cv := b.members[i].ctors[j].toConstant.translate n (familyFormals b.numUniverses)
  let parent := n.constant b.members[i].former.index
  have hc : i.val < D.k := by change i.val < (family.shape n).k; rw [family.shape_k]; exact i.isLt
  have ct : blkCtor (family.shape n) i j = (cv,b.members[i].ctors[j].numFields) :=
    mutualBlock_ctorAt b n (family.normalized n) (family.shape n).resSort i j
  have nm : D.ctorName i j = cv.name := congrArg (·.1.name) ct
  have nf : D.nF i j = b.members[i].ctors[j].numFields := congrArg Prod.snd ct
  have found : E.find? (D.ctorName i j) = some (.ctorInfo cv D.nP (D.nF i j) parent) := by
    rw [nm,nf]; exact constructors i j
  have read := (m.lfp_ok D recorded).2.2.2.1.2 i hc j hf.1
  obtain ⟨other,q,look,noVar,_,_⟩ := read
  obtain rfl := (ConLeche.ConstantInfo.ctorInfo.inj (Option.some.inj (look.symm.trans found))).1
  obtain ⟨stored,p,k,key,get,ds,raw,strip⟩ := (m.lfp_ok D recorded).2.2.2.2.1.2 i hc j hf.1
  obtain ⟨rfl,rfl,rfl,_⟩ := ConLeche.ConstantInfo.ctorInfo.inj (Option.some.inj (get.symm.trans found))
  have memberName : D.member i = parent := by
    change (family.shape n).memberNames.getD i .anonymous = _
    rw [show (family.shape n).memberNames = blockFormerNames b n from mutualBlock_memberNames _ _ _ _]
    simp [blockFormerNames,List.getD_eq_getElem?_getD,parent]
  have levels : cv.levelParams = D.lps := by
    change familyFormals b.numUniverses = (family.shape n).lps
    rw [family.shape_lps]
  rw [memberName,levels] at strip
  have stripSome : (cv.type.stripPis (D.nP + D.nF i j)).isSome = true := by rw [strip]; rfl
  have fits := storedConstructorFit m (D := D) recorded hc found stripSome hp hf
  have values := constructorIndexValues m (D := D) recorded hc found noVar strip hp hf
  rw [nf,← levels] at strip
  rw [nf] at fits
  exact ⟨ds,raw,strip,fits,values⟩

end VLean.Core.Families
