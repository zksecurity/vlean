import Proof.Families.CarrierStage
import Proof.Families.RecordedStructure

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

-- The closed constructor telescope supplies the raw domains substituted by
-- con-leche to form the projection bodies.
private theorem projectionFields (parent : ConLeche.Name) (k : Nat) (i : Nat) (vs : List ConLeche.Expr)
    (e : ConLeche.Expr) (strip : (e.stripPis k).isSome = true) :
    ∃ bs, ConLeche.structProjBodiesGo parent vs k i e = some bs := by
  induction k generalizing i vs e with
  | zero => exact ⟨[],rfl⟩
  | succ k ih =>
    cases e <;> try contradiction
    case forallE a body =>
      have next : (body.stripPis k).isSome := by simpa [ConLeche.Expr.stripPis] using strip
      obtain ⟨bs,bsEq⟩ := ih (i+1) (ConLeche.structProjArgP parent i :: vs) body next
      exact ⟨a.instantiateLift vs :: bs,by simp [ConLeche.structProjBodiesGo,bsEq]⟩

theorem projectionBodiesOfSpine (parent : ConLeche.Name) (np nf : Nat) (e : ConLeche.Expr)
    (strip : (e.stripPis (np+nf)).isSome) : ∃ bs, ConLeche.structProjBodies parent np nf e = some bs := by
  obtain ⟨pars,fields⟩ := stripPis_add_isSome np nf strip
  obtain ⟨⟨ds,B⟩,split⟩ := Option.isSome_iff_exists.mp pars
  rw [← stripPis_snd_eq_piBody _ split] at fields
  obtain ⟨bs,h⟩ := projectionFields parent nf 0 (ConLeche.structProjPs np).reverse B fields
  exact ⟨bs.toArray,by simp [ConLeche.structProjBodies,split,h]⟩

-- The family construction stores the declared former itself whenever its
-- return sort is visible. This identifies the projection guard's universe
-- with the recorded fixed point at every assignment.
theorem FormerOpening.visibleResult {ann Γ b member} (o : FormerOpening ann Γ b member) (n : Names)
    (closed : Closed b.numUniverses member.former.type) {u : ConLeche.Level}
    (vis : ConLeche.formerResSort (member.former.translate n (familyFormals b.numUniverses)).type = some u) :
    ∀ φ, u.eval φ = (o.blockShape n).resSort.eval φ := by
  let ps := familyFormals b.numUniverses
  let T := (member.former.translate n ps).type
  obtain ⟨ds,strip⟩ := visibleFormer o.shift o.opened o.result n (Option.isSome_iff_exists.mpr ⟨u,vis⟩)
  change T.stripPis o.params.length = some (ds,.sort (level (declarationNames n b.recFormals) o.w)) at strip
  have tail : T.piResult = .sort (level (declarationNames n b.recFormals) o.w) :=
    ConLeche.piResult_of_stripPis_sort _ strip
  have eq : level (declarationNames n b.recFormals) o.w = u := by
    change (match T.piResult with | .sort s => some s | _ => none) = some u at vis
    rw [tail] at vis; exact Option.some.inj vis
  have levels : T.allLevelParamsDefined ps = true :=
    templateLevels n ps _ (by simpa [ps,familyFormals] using closed.2.2)
  have bounded := piBody_allLevelParamsDefined o.params.length levels
  rw [← stripPis_snd_eq_piBody _ strip,eq] at bounded
  intro φ
  change u.eval φ = (formalLevel ps _).eval φ
  rw [formalLevel_eval,eq]
  apply ConLeche.Level.eval_ext (show u.allParamsDefined ps = true from bounded)
  intro k hk; simp [restrictLv,hk]

/-- The projection body only reads the fields at the installed carrier.
Its special bound is used at a zero instance of a not-always-zero sort. -/
structure ProjectionRead {V : Type _} [ConLeche.SetTheory V] (M M' : ConLeche.Name → List Nat → V)
    (p : ConLeche.BlockShape) (j : Nat) : Prop where
  fits : let d := BlockData.ofRun M p [[]]
    let ct := blkCtor p 0 j
    ∀ φ ys, ys.length = p.nP + ct.2 →
      (FitsS (teleS M' φ ys.length ct.1.type) ys ↔ FitsS (d.params φ) (ys.take p.nP) ∧
        FitsS (d.fields φ 0 j (ys.take p.nP) (d.toLfp.holes φ (ys.take p.nP)
          (d.toLfp.carrier φ (ys.take p.nP)))) (ys.drop p.nP))
  small : let d := BlockData.ofRun M p [[]]
    (∃ η, d.w η ≠ 0) → ∀ φ ps, FitsS (d.params φ) ps → d.w φ = 0 →
      TeleIn 0 (d.fields φ 0 j ps (d.toLfp.holes φ ps (d.toLfp.carrier φ ps)))

theorem CarrierRead.toProjectionRead {V : Type _} [ConLeche.SetTheory V]
    {M M' : ConLeche.Name → List Nat → V} {p : ConLeche.BlockShape} {j : Nat}
    (read : CarrierRead M M' p j) : ProjectionRead M M' p j :=
  ⟨read.fits,fun h φ ps hp hz => hz ▸ read.small h φ ps hp _⟩

/-- Install the projection table of a one-constructor family at both grades.
Its bodies are read off the constructor's Pi binders; the Prop guard uses
the recorded former and the constructor telescope at the selected universe. -/
theorem FormerOpening.installProjection {ann Γ b member} (o : FormerOpening ann Γ b member)
    (n : Names) (indexFree : member.numIndices = 0) {ctor : Constructor} (one : member.ctors = [ctor])
    (closed : Closed b.numUniverses member.former.type)
    {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    (M : ConLeche.Name → List Nat → V)
    (recorded : (BlockData.ofRun M (o.blockShape n) [[]]).toLfp ∈ m.lfpBlocks)
    (found : E.find? (n.constant member.former.index) = some (formerInfo o n))
    (constructor : E.find? (n.constant ctor.index) = some (singleCtor (o.blockShape n) 0))
    (plain : ConLeche.reservedBasisNames.contains (n.constant member.former.index) = false)
    (plainCtor : ConLeche.reservedBasisNames.contains (n.constant ctor.index) = false)
    (formerLeaf : m.M (n.constant member.former.index) = (BlockData.ofRun M (o.blockShape n) [[]]).formerLeaf 0)
    (ctorLeaf : m.M (n.constant ctor.index) = ctorLeafAt (BlockData.ofRun M (o.blockShape n) [[]]) 0 0)
    (read : ProjectionRead M m.M (o.blockShape n) 0) :
    let p := o.blockShape n
    ∃ t : ConLeche.ProjTable, ConLeche.blockTables p p.members = some [t] ∧
      t.structName = n.constant member.former.index ∧ t.ctor = n.constant ctor.index ∧
      t.levelParams = p.lps ∧ t.numParams = b.numParams ∧ t.numFields = ctor.numFields ∧
      ConLeche.structProjBodies t.structName t.numParams t.numFields
        (ctor.toConstant.translate n p.lps).type = some t.bodies ∧
      ∃ out : EnvModel V (E.pushDelta [] [t]), out.M = m.M ∧ out.lfpBlocks = m.lfpBlocks := by
  intro p
  let d := BlockData.ofRun M p [[]]
  let cv := member.former.translate n p.lps
  let ct := ctor.toConstant.translate n p.lps
  let caps := ConLeche.blockCapsAt p 0 b.recursive
  let ms := blkMem p 0
  have oneMember : p.members = [ms] := rfl
  have count : d.nctors 0 = 1 := (o.countCtors n).trans (by rw [one]; rfl)
  have present : 0 < d.k := Nat.zero_lt_succ _
  have ctors : ms.ctors = [(ct,ctor.numFields)] := by
    change (member.ctors.map _) = _; rw [one]; rfl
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
  have instances := TermAdmission.recordedStructure m (d := d) recorded present count idx t cv ct caps
    found hit rfl fcount rfl rfl (fun vs => congrFun formerLeaf.symm vs)
    (fun vs len => by change d.ctorLeaf 0 0 vs = m.M (n.constant ctor.index) vs; rw [ctorLeaf]; exact (if_pos len).symm)
    (fun ψ ts h => h)
    (fun ψ ys len => by
      have fits := read.fits ψ ys len
      change FitsS (teleS m.M ψ ys.length (blkCtor p 0 0).1.type) ys ↔ _ at fits
      rw [hitC] at fits; exact fits)
    (fun _ hu => o.visibleResult n closed hu) read.small
  obtain ⟨out,same,blocks,_⟩ := TermAdmission.installStructureTable m t cv ct caps found hit rfl rfl
    plain plainCtor st bodies instances
  refine ⟨t,?_,rfl,rfl,rfl,rfl,rfl,bodies,out,same,blocks⟩
  have noIdx : ms.nIdx = 0 := indexFree
  simp only [oneMember,ConLeche.blockTables,ConLeche.MemberShape.structCtor?,ctors,noIdx,beq_self_eq_true,
    ite_true,Option.bind_some,Option.map_some]
  change ((ConLeche.structProjBodies cv.name b.numParams ctor.numFields ct.type).bind _) = _
  rw [bodies]; rfl

end VLean.Core.Families
