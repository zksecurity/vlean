import Proof.Families.RecursiveInstallationFacts
import Proof.Families.FinishTables
import ConLeche.Model.Inductives.CtorCrest
import ConLeche.Model.Inductives.GenFitRun
import ConLeche.Model.Rules.OpenKit

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- A recorded constructor's stored telescope fits exactly the block's
parameters followed by its fields at the carrier's holes. -/
theorem recordedCtorTelescope {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    {D : LfpDatum V} (recorded : D ∈ m.lfpBlocks) {c j : Nat} (hc : c < D.k) (hj : j < D.nctors c)
    {cv : ConLeche.ConstantVal} {parent : ConLeche.Name}
    (found : E.find? (D.ctorName c j) = some (.ctorInfo cv D.nP (D.nF c j) parent))
    (strip : (cv.type.stripPis (D.nP + D.nF c j)).isSome = true)
    (ψ : ConLeche.Name → Nat) (ys : List V) (len : ys.length = D.nP + D.nF c j) :
    FitsS (teleS m.M ψ ys.length cv.type) ys ↔ FitsS (D.params ψ) (ys.take D.nP) ∧
      FitsS (D.fields ψ c j (ys.take D.nP) (D.holes ψ (ys.take D.nP) (D.carrier ψ (ys.take D.nP))))
        (ys.drop D.nP) := by
  have short : (cv.type.stripPis D.nP).isSome = true :=
    ConLeche.Model.Rules.stripPis_mono strip (Nat.le_add_right ..)
  rw [len]
  change FitsS (evalTele m.M ψ ConLeche.σ₀ (D.nP + D.nF c j) ConLeche.ρ₀ cv.type) ys ↔ _
  constructor
  · intro fit
    obtain ⟨pre,post⟩ := fitsS_evalTele_split D.nP (D.nF c j) ConLeche.ρ₀ ys short fit
    have params := (m.lfp_ok D recorded).2.2.2.2.2.1 c hc j hj cv parent found ψ _ pre
    have read := (ctor_reads_carrier m recorded hc hj found strip params ConLeche.σ₀).1
    exact ⟨params,read.fitsS_iff.mp post⟩
  · rintro ⟨params,fields⟩
    obtain ⟨other,q,look,_,_,pars,_⟩ := (m.lfp_ok D recorded).2.2.2.1.2 c hc j hj
    obtain ⟨rfl,_⟩ := by
      have eq := ConLeche.ConstantInfo.ctorInfo.inj (Option.some.inj (look.symm.trans found))
      exact And.intro eq.1 eq.2.2.2
    have read := (ctor_reads_carrier m recorded hc hj found strip params ConLeche.σ₀).1
    have joined := fitsS_evalTele_join D.nP (D.nF c j) ConLeche.ρ₀ (ys.take D.nP) (ys.drop D.nP) short
      (by rw [List.length_take,len]; omega) (pars ψ _ params short) (read.fitsS_iff.mpr fields)
    rwa [List.take_append_drop] at joined

/-- The visible return sort of the stored recursive former is the
recorded universe of the fixed point. -/
theorem RecursiveFrame.visibleResult {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member) (n : Names)
    (closed : Closed b.numUniverses member.former.type) {u : ConLeche.Level}
    (vis : ConLeche.formerResSort (member.former.translate n (familyFormals b.numUniverses)).type = some u) :
    ∀ φ, u.eval φ = (o.shape n).resSort.eval φ := by
  let ps := familyFormals b.numUniverses
  let T := (member.former.translate n ps).type
  obtain ⟨ds,strip⟩ := visibleFormer o.former.shift o.former.telescope o.former.resultSort n
    (Option.isSome_iff_exists.mpr ⟨u,vis⟩)
  change T.stripPis (o.params ++ o.indices).length = some (ds,.sort (level (declarationNames n b.recFormals) o.result))
    at strip
  have tail : T.piResult = .sort (level (declarationNames n b.recFormals) o.result) :=
    ConLeche.piResult_of_stripPis_sort _ strip
  have eq : level (declarationNames n b.recFormals) o.result = u := by
    change (match T.piResult with | .sort s => some s | _ => none) = some u at vis
    rw [tail] at vis; exact Option.some.inj vis
  have levels : T.allLevelParamsDefined ps = true :=
    templateLevels n ps _ (by simpa [ps,familyFormals] using closed.2.2)
  have bounded := piBody_allLevelParamsDefined (o.params ++ o.indices).length levels
  rw [← stripPis_snd_eq_piBody _ strip,eq] at bounded
  intro φ
  change u.eval φ = (formalLevel ps _).eval φ
  rw [formalLevel_eval,eq]
  apply ConLeche.Level.eval_ext (show u.allParamsDefined ps = true from bounded)
  intro k hk; simp [restrictLv,hk]

/-- Install the projection table of a one-constructor recursive family
without indices, at the recorded fixed point of any index sorts. -/
theorem RecursiveFrame.installProjection {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member)
    (n : Names) (indexFree : member.numIndices = 0) {ctor : Constructor} (one : member.ctors = [ctor])
    (closed : Closed b.numUniverses member.former.type)
    {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    (M : ConLeche.Name → List Nat → V) (isorts : List (List ConLeche.Level))
    (recorded : (BlockData.ofRun M (o.shape n) isorts).toLfp ∈ m.lfpBlocks)
    (found : E.find? (n.constant member.former.index) = some (o.formerInfo n))
    (constructor : E.find? (n.constant ctor.index) = some (singleCtor (o.shape n) 0))
    (plain : ConLeche.reservedBasisNames.contains (n.constant member.former.index) = false)
    (plainCtor : ConLeche.reservedBasisNames.contains (n.constant ctor.index) = false)
    (formerLeaf : m.M (n.constant member.former.index) = (BlockData.ofRun M (o.shape n) isorts).formerLeaf 0)
    (ctorLeaf : m.M (n.constant ctor.index) = ctorLeafAt (BlockData.ofRun M (o.shape n) isorts) 0 0)
    (small : let d := BlockData.ofRun M (o.shape n) isorts
      (∃ η, d.w η ≠ 0) → ∀ φ ps, FitsS (d.params φ) ps → d.w φ = 0 →
        TeleIn 0 (d.fields φ 0 0 ps (d.toLfp.holes φ ps (d.toLfp.carrier φ ps)))) :
    let p := o.shape n
    ∃ t : ConLeche.ProjTable, ConLeche.blockTables p p.members = some [t] ∧
      t.structName = n.constant member.former.index ∧ t.ctor = n.constant ctor.index ∧
      t.levelParams = p.lps ∧ t.numParams = b.numParams ∧ t.numFields = ctor.numFields ∧
      ConLeche.structProjBodies t.structName t.numParams t.numFields
        (ctor.toConstant.translate n p.lps).type = some t.bodies ∧
      ∃ out : EnvModel V (E.pushDelta [] [t]), out.M = m.M ∧ out.lfpBlocks = m.lfpBlocks := by
  intro p
  let d := BlockData.ofRun M p isorts
  let cv := member.former.translate n p.lps
  let ct := ctor.toConstant.translate n p.lps
  let caps := ConLeche.blockCapsAt p 0 b.recursive
  let ms := blkMem p 0
  have oneMember : p.members = [ms] := rfl
  have ctors : ms.ctors = [(ct,ctor.numFields)] := by
    change (member.ctors.map _) = _; rw [one]; rfl
  have count : d.nctors 0 = 1 := by
    change ms.ctors.length = 1; rw [ctors]; rfl
  have present : 0 < d.k := Nat.zero_lt_succ _
  have hitC : blkCtor p 0 0 = (ct,ctor.numFields) := by
    change ms.ctors.getD 0 _ = _; rw [ctors]; rfl
  have cname : d.toLfp.ctorName 0 0 = n.constant ctor.index := congrArg (fun x => x.1.name) hitC
  have hit : E.find? ct.name = some (.ctorInfo ct b.numParams ctor.numFields cv.name) := by
    change E.find? ct.name = some (.ctorInfo (blkCtor p 0 0).1 b.numParams (blkCtor p 0 0).2 cv.name) at constructor
    rw [hitC] at constructor; exact constructor
  have ctorCaps := (m.lfp_ok _ recorded).2.2.2.2.1.2 0 present 0 (by change 0 < d.nctors 0; omega)
  obtain ⟨entry,np,nf,parent,lookup,ds,args,shape⟩ := ctorCaps
  change d.toLfp.ctorName 0 0 = ct.name at cname
  rw [cname,hit] at lookup
  obtain ⟨rfl,rfl,rfl,rfl⟩ := ConLeche.ConstantInfo.ctorInfo.inj (Option.some.inj lookup)
  have st : (ct.type.stripPis (b.numParams + ctor.numFields)).isSome := by rw [shape]; rfl
  obtain ⟨bs,bodies⟩ := projectionBodiesOfSpine cv.name _ _ _ st
  let t : ConLeche.ProjTable := ⟨cv.name,p.lps,b.numParams,ct.name,ctor.numFields,bs⟩
  have fcount : d.nF 0 0 = ctor.numFields := congrArg Prod.snd hitC
  have idx : d.nIdx 0 = 0 := indexFree
  have foundD : E.find? (d.toLfp.ctorName 0 0) = some (.ctorInfo ct d.nP (d.nF 0 0) cv.name) := by
    rw [show d.toLfp.ctorName 0 0 = ct.name from cname,fcount]; exact hit
  have stD : (ct.type.stripPis (d.nP + d.nF 0 0)).isSome = true := by rw [fcount]; exact st
  have instances := TermAdmission.recordedStructure m (d := d) recorded present count idx t cv ct caps
    found hit rfl fcount rfl rfl (fun vs => congrFun formerLeaf.symm vs)
    (fun vs len => by change d.ctorLeaf 0 0 vs = m.M (n.constant ctor.index) vs; rw [ctorLeaf]; exact (ite_eq_left len).symm)
    (fun ψ ts h => h)
    (fun ψ ys len => recordedCtorTelescope m recorded present (by change 0 < d.nctors 0; omega) foundD stD ψ ys len)
    (fun _ hu => o.visibleResult n closed hu)
    (fun nz ψ ps fits zero => zero ▸ small nz ψ ps fits zero)
  obtain ⟨out,same,blocks,_⟩ := TermAdmission.installStructureTable m t cv ct caps found hit rfl rfl
    plain plainCtor st bodies instances
  refine ⟨t,?_,rfl,rfl,rfl,rfl,rfl,bodies,out,same,blocks⟩
  have noIdx : ms.nIdx = 0 := indexFree
  simp only [oneMember,ConLeche.blockTables,ConLeche.MemberShape.structCtor?,ctors,noIdx,beq_self_eq_true,
    ite_true,Option.map_some]
  change ((ConLeche.structProjBodies cv.name b.numParams ctor.numFields ct.type).bind _) = _
  rw [bodies]; rfl

/-- Install the table of a one-constructor index-free recursive family,
and leave every other family's environment unchanged. -/
theorem RecursiveFrame.finishTables {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member) (n : Names)
    (closed : Closed b.numUniverses member.former.type)
    {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    (M : ConLeche.Name → List Nat → V) (isorts : List (List ConLeche.Level))
    (recorded : (BlockData.ofRun M (o.shape n) isorts).toLfp ∈ m.lfpBlocks)
    (cover : LfpCover m [])
    (found : E.find? (n.constant member.former.index) = some (o.formerInfo n))
    (constructor : ∀ j : Fin member.ctors.length, E.find? (n.constant member.ctors[j].index) = some (.ctorInfo
      (member.ctors[j].translate n (familyFormals b.numUniverses)) b.numParams member.ctors[j].numFields
      (n.constant member.former.index)))
    (plain : ConLeche.reservedBasisNames.contains (n.constant member.former.index) = false)
    (plainCtor : ∀ c ∈ member.ctors, ConLeche.reservedBasisNames.contains (n.constant c.index) = false)
    (formerLeaf : m.M (n.constant member.former.index) = (BlockData.ofRun M (o.shape n) isorts).formerLeaf 0)
    (ctorLeaf : ∀ j : Fin member.ctors.length, m.M (n.constant member.ctors[j].index) =
      ctorLeafAt (BlockData.ofRun M (o.shape n) isorts) 0 j)
    (small : let d := BlockData.ofRun M (o.shape n) isorts
      (∃ η, d.w η ≠ 0) → ∀ φ ps, FitsS (d.params φ) ps → d.w φ = 0 → ∀ j, j < member.ctors.length →
        TeleIn 0 (d.fields φ 0 j ps (d.toLfp.holes φ ps (d.toLfp.carrier φ ps)))) :
    ∃ (F : ConLeche.Env) (out : EnvModel V F), F.consts = E.consts ∧ out.M = m.M ∧
      out.lfpBlocks = m.lfpBlocks ∧ LfpCover out [] ∧
      (member.numIndices = 0 → HasStructureTable n F b member) ∧
      ∀ k, k ≠ n.constant member.former.index → F.findTable? k = E.findTable? k := by
  by_cases single : member.numIndices = 0 ∧ ∃ c, member.ctors = [c]
  · obtain ⟨indexFree,c,one⟩ := single
    let j : Fin member.ctors.length := ⟨0,by simp [one]⟩
    have eq : member.ctors[j] = c := by simp [one,j]
    have hit := constructor j
    have leaf := ctorLeaf j
    rw [eq] at hit leaf
    have shape : singleCtor (o.shape n) 0 = .ctorInfo (c.translate n (familyFormals b.numUniverses))
        b.numParams c.numFields (n.constant member.former.index) := by
      unfold singleCtor
      rw [o.ctorAt n j,show member.ctors[j] = c from eq]; rfl
    obtain ⟨t,_,parent,ctor,lps,np,nf,bodies,out,same,blocks⟩ := o.installProjection n indexFree one closed
      m M isorts recorded found (shape ▸ hit) plain (plainCtor c (by simp [one])) formerLeaf leaf
      (fun nz φ ps fits zero => small nz φ ps fits zero 0 (by simp [one]))
    refine ⟨_,out,rfl,same,blocks,cover.ext blocks (fun _ _ h => h) (fun _ _ _ h hn _ => ⟨h,hn⟩)
      (fun _ h => Or.inl h) (fun _ _ _ _ => rfl),?_,?_⟩
    · intro _ other otherOne
      obtain rfl : c = other := List.singleton_inj.mp (one.symm.trans otherOne)
      refine ⟨t,?_,parent,ctor,np,nf,lps,?_⟩
      · simp [ConLeche.Env.findTable?,ConLeche.Env.pushDelta,found,parent]
      · exact bodies
    · intro k ne
      simp [ConLeche.Env.findTable?,ConLeche.Env.pushDelta,parent,Ne.symm ne]
  · refine ⟨_,m,rfl,rfl,rfl,cover,fun indexFree c h => False.elim (single ⟨indexFree,c,h⟩),fun _ _ => rfl⟩

end VLean.Core.Families
