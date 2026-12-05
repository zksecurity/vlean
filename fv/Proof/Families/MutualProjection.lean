import Proof.Families.MutualProjectionSmall
import Proof.Families.MutualNormalization
import Proof.Families.RecursiveProjection

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- A visible return sort of any member's stored former evaluates to the
block's recorded universe. Members may write different but equivalent
levels; only the semantic equality is used. -/
theorem MutualFamily.visibleResult {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (fixed : withColumns Γ b roles = Γ)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    {V : Type _} [ConLeche.SetTheory V] {n E} (model : EnvModel V E)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    (i : Fin b.members.length) {u : ConLeche.Level}
    (vis : ConLeche.formerResSort (b.members[i].former.translate n (familyFormals b.numUniverses)).type = some u) :
    ∀ φ, u.eval φ = (family.shape n).resSort.eval φ := by
  obtain ⟨ds,strip,_,visible⟩ := family.normalize fixed closed model ag owners scope fresh noRole i
  have same := visible (by simpa [ConLeche.formerDefHeaded] using congrArg Option.isSome vis)
  rw [same] at vis
  have tail := ConLeche.piResult_of_stripPis_sort _ strip
  have eq : preparedLevel b n (family.memberLayout i).result = u := by
    change (match (family.normalized n i).piResult with | .sort s => some s | _ => none) = some u at vis
    rw [tail] at vis; exact Option.some.inj vis
  intro φ
  rw [← eq]
  exact family.resultLevel n i φ

/-- Install the projection table of member `i` when it has no indices and
exactly one constructor, at the recorded fixed point of any index sorts. -/
theorem MutualFamily.installProjection {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (n : Names) (i : Fin b.members.length) (indexFree : b.members[i].numIndices = 0)
    {ctor : Constructor} (one : b.members[i].ctors = [ctor])
    (visible : ∀ u, ConLeche.formerResSort (b.members[i].former.translate n (familyFormals b.numUniverses)).type = some u →
      ∀ φ, u.eval φ = (family.shape n).resSort.eval φ)
    {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    (M : ConLeche.Name → List Nat → V) (isorts : List (List ConLeche.Level))
    (recorded : (BlockData.ofRun M (family.shape n) isorts).toLfp ∈ m.lfpBlocks)
    (found : E.find? (n.constant b.members[i].former.index) = some
      (.indInfo (b.members[i].former.translate n (familyFormals b.numUniverses))
        (ConLeche.blockCapsAt (family.shape n) i b.recursive)))
    (constructor : E.find? (n.constant ctor.index) = some (.ctorInfo
      (ctor.toConstant.translate n (familyFormals b.numUniverses)) b.numParams ctor.numFields
      (n.constant b.members[i].former.index)))
    (plain : ConLeche.reservedBasisNames.contains (n.constant b.members[i].former.index) = false)
    (plainCtor : ConLeche.reservedBasisNames.contains (n.constant ctor.index) = false)
    (formerLeaf : m.M (n.constant b.members[i].former.index) = (BlockData.ofRun M (family.shape n) isorts).formerLeaf i)
    (ctorLeaf : m.M (n.constant ctor.index) = ctorLeafAt (BlockData.ofRun M (family.shape n) isorts) i 0)
    (fitsPars : let d := BlockData.ofRun M (family.shape n) isorts
      ∀ ψ ts, FitsS (d.params ψ) ts → FitsS (d.pars i ψ) ts)
    (small : let d := BlockData.ofRun M (family.shape n) isorts
      (∃ η, d.w η ≠ 0) → ∀ φ ps, FitsS (d.params φ) ps → d.w φ = 0 →
        TeleIn 0 (d.fields φ i 0 ps (d.toLfp.holes φ ps (d.toLfp.carrier φ ps)))) :
    let p := family.shape n
    ∃ t : ConLeche.ProjTable, (blkMem p i).structCtor? = some (ctor.toConstant.translate n p.lps,ctor.numFields) ∧
      t.structName = n.constant b.members[i].former.index ∧ t.ctor = n.constant ctor.index ∧
      t.levelParams = p.lps ∧ t.numParams = b.numParams ∧ t.numFields = ctor.numFields ∧
      ConLeche.structProjBodies t.structName t.numParams t.numFields
        (ctor.toConstant.translate n p.lps).type = some t.bodies ∧
      ∃ out : EnvModel V (E.pushDelta [] [t]), out.M = m.M ∧ out.lfpBlocks = m.lfpBlocks := by
  intro p
  let d := BlockData.ofRun M p isorts
  have lpsEq : p.lps = familyFormals b.numUniverses := family.shape_lps n
  let cv := b.members[i].former.translate n (familyFormals b.numUniverses)
  let ct := ctor.toConstant.translate n (familyFormals b.numUniverses)
  let caps := ConLeche.blockCapsAt p i b.recursive
  let ms := blkMem p i
  have memAt : ms = _ := mutualBlock_memberAt b n (family.normalized n) p.resSort i
  have ctors : ms.ctors = [(ct,ctor.numFields)] := by
    rw [memAt]; simp only [one]; rfl
  have nIdx : ms.nIdx = 0 := by rw [memAt]; exact indexFree
  have count : d.nctors i = 1 := by
    change ms.ctors.length = 1; rw [ctors]; rfl
  have present : i.val < d.k := by change i.val < p.k; rw [family.shape_k]; exact i.isLt
  have hitC : blkCtor p i 0 = (ct,ctor.numFields) := by
    change ms.ctors.getD 0 _ = _; rw [ctors]; rfl
  have cname : d.toLfp.ctorName i 0 = ct.name := congrArg (fun x => x.1.name) hitC
  have memberName : d.toLfp.member i = cv.name := by
    change (family.shape n).memberNames.getD i .anonymous = _
    rw [show (family.shape n).memberNames = blockFormerNames b n from mutualBlock_memberNames _ _ _ _]
    simp [blockFormerNames,List.getD_eq_getElem?_getD,cv]; rfl
  have hit : E.find? ct.name = some (.ctorInfo ct b.numParams ctor.numFields cv.name) := constructor
  have ctorCaps := (m.lfp_ok _ recorded).2.2.2.2.1.2 i present 0 (by change 0 < d.nctors i; omega)
  obtain ⟨entry,np,nf,parent,lookup,ds,args,shape⟩ := ctorCaps
  rw [cname,hit] at lookup
  obtain ⟨rfl,rfl,rfl,rfl⟩ := ConLeche.ConstantInfo.ctorInfo.inj (Option.some.inj lookup)
  have st : (ct.type.stripPis (b.numParams + ctor.numFields)).isSome := by rw [shape]; rfl
  obtain ⟨bs,bodies⟩ := projectionBodiesOfSpine cv.name _ _ _ st
  let t : ConLeche.ProjTable := ⟨cv.name,p.lps,b.numParams,ct.name,ctor.numFields,bs⟩
  have fcount : d.nF i 0 = ctor.numFields := congrArg Prod.snd hitC
  have foundD : E.find? (d.toLfp.ctorName i 0) = some (.ctorInfo ct d.nP (d.nF i 0) cv.name) := by
    rw [cname,fcount]; exact hit
  have stD : (ct.type.stripPis (d.nP + d.nF i 0)).isSome = true := by rw [fcount]; exact st
  have foundM : E.find? (d.toLfp.member i) = some (.indInfo cv caps) := by rw [memberName]; exact found
  have instances := TermAdmission.recordedStructure m (d := d) recorded present count nIdx t cv ct caps
    foundM hit rfl fcount rfl lpsEq.symm (fun vs => congrFun formerLeaf.symm vs)
    (fun vs len => by change d.ctorLeaf i 0 vs = m.M (n.constant ctor.index) vs; rw [ctorLeaf]; exact (ite_eq_left len).symm)
    fitsPars
    (fun ψ ys len => recordedCtorTelescope m recorded present (by change 0 < d.nctors i; omega) foundD stD ψ ys len)
    (fun u hu => visible u hu)
    (fun nz ψ ps fits zero => zero ▸ small nz ψ ps fits zero)
  obtain ⟨out,same,blocks,_⟩ := TermAdmission.installStructureTable m t cv ct caps found hit lpsEq.symm lpsEq.symm
    plain plainCtor st bodies instances
  refine ⟨t,?_,rfl,rfl,rfl,rfl,rfl,?_,out,same,blocks⟩
  · have sc : ms.structCtor? = some (ct,ctor.numFields) := by
      unfold ConLeche.MemberShape.structCtor?; rw [ctors]; simp [nIdx]
    rw [lpsEq]; exact sc
  · rw [lpsEq]; exact bodies

end VLean.Core.Families
