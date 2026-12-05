import Proof.Families.StoredProjection
import Proof.Families.StoredField
import Proof.Families.CarrierAgreements

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel

/-- The table that cores can read for this member and the constructor
telescope that gives each of its dependent projection bodies. -/
def HasStructureTable (n : Names) (E : ConLeche.Env) (b : Block) (member : Member) : Prop :=
  ∀ c, member.ctors = [c] → ∃ t, E.findTable? (n.constant member.former.index) = some t ∧
    t.structName = n.constant member.former.index ∧ t.ctor = n.constant c.index ∧
    t.numParams = b.numParams ∧ t.numFields = c.numFields ∧ t.levelParams = familyFormals b.numUniverses ∧
    ConLeche.structProjBodies t.structName t.numParams t.numFields
      (c.translate n (familyFormals b.numUniverses)).type = some t.bodies

theorem CarrierRead.afterCons {ann Γ b member} {o : FormerOpening ann Γ b member} {n : Names}
    {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V} {E F : ConLeche.Env}
    (m : EnvModel V E) (out : EnvModel V F) (agree : AgreeOn E m.M out.M)
    (j : Fin member.ctors.length) (read : CarrierRead M m.M (o.blockShape n) j)
    (found : E.find? (n.constant member.ctors[j].index) = some (.ctorInfo
      (member.ctors[j].translate n (familyFormals b.numUniverses)) b.numParams member.ctors[j].numFields
      (n.constant member.former.index))) : CarrierRead M out.M (o.blockShape n) j := by
  refine ⟨?_,read.small⟩
  intro d ct ψ ys size
  have refs : ct.1.type.constsResolve E = true := by
    change (blkCtor _ 0 _).1.type.constsResolve E = true
    rw [o.ctorAt n j j.isLt]; exact (m.wf.consts _ (ConLeche.Env.find?_mem found)).2.2.1
  unfold teleS
  rw [← evalTele_congr_M agree _ ConLeche.ρ₀ refs]
  exact read.fits ψ ys size

theorem FormerOpening.finishTablesFromCarrier {ann Γ b member} (o : FormerOpening ann Γ b member) (n : Names)
    (indexFree : member.numIndices = 0) (closed : Closed b.numUniverses member.former.type)
    {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    (M : ConLeche.Name → List Nat → V)
    (recorded : (BlockData.ofRun M (o.blockShape n) [[]]).toLfp ∈ m.lfpBlocks)
    (cover : LfpCover m [])
    (found : E.find? (n.constant member.former.index) = some (formerInfo o n))
    (constructor : ∀ j : Fin member.ctors.length, E.find? (n.constant member.ctors[j].index) = some (.ctorInfo
      (member.ctors[j].translate n (familyFormals b.numUniverses)) b.numParams member.ctors[j].numFields
      (n.constant member.former.index)))
    (plain : ConLeche.reservedBasisNames.contains (n.constant member.former.index) = false)
    (plainCtor : ∀ c ∈ member.ctors, ConLeche.reservedBasisNames.contains (n.constant c.index) = false)
    (formerLeaf : m.M (n.constant member.former.index) = (BlockData.ofRun M (o.blockShape n) [[]]).formerLeaf 0)
    (ctorLeaf : ∀ j : Fin member.ctors.length, m.M (n.constant member.ctors[j].index) =
      ctorLeafAt (BlockData.ofRun M (o.blockShape n) [[]]) 0 j)
    (read : ∀ j : Fin member.ctors.length, ProjectionRead M m.M (o.blockShape n) j) :
    ∃ (F : ConLeche.Env) (out : EnvModel V F), F.consts = E.consts ∧ out.M = m.M ∧
      out.lfpBlocks = m.lfpBlocks ∧ LfpCover out [] ∧ HasStructureTable n F b member ∧
      ∀ k, k ≠ n.constant member.former.index → F.findTable? k = E.findTable? k := by
  by_cases single : ∃ c, member.ctors = [c]
  · obtain ⟨c,one⟩ := single
    let j : Fin member.ctors.length := ⟨0,by simp [one]⟩
    have eq : member.ctors[j] = c := by simp [one,j]
    have hit := constructor j
    have leaf := ctorLeaf j
    rw [eq] at hit leaf
    have shape : singleCtor (o.blockShape n) 0 = .ctorInfo (c.translate n (familyFormals b.numUniverses))
        b.numParams c.numFields (n.constant member.former.index) := by
      unfold singleCtor
      rw [o.ctorAt n 0 j.isLt,show member.ctors[0]'j.isLt = c from eq]; rfl
    obtain ⟨t,_,parent,ctor,lps,np,nf,bodies,out,same,blocks⟩ := o.installProjection n indexFree one closed
      m M recorded found (shape ▸ hit) plain (plainCtor c (by simp [one])) formerLeaf leaf (read j)
    refine ⟨_,out,rfl,same,blocks,cover.ext blocks (fun _ _ h => h) (fun _ _ _ h hn _ => ⟨h,hn⟩)
      (fun _ h => Or.inl h) (fun _ _ _ _ => rfl),?_,?_⟩
    · intro other otherOne
      obtain rfl : c = other := List.singleton_inj.mp (one.symm.trans otherOne)
      refine ⟨t,?_,parent,ctor,np,nf,lps,?_⟩
      · simp [ConLeche.Env.findTable?,ConLeche.Env.pushDelta,found,parent]
      · exact bodies
    · intro k ne
      simp [ConLeche.Env.findTable?,ConLeche.Env.pushDelta,parent,Ne.symm ne]
  · exact ⟨_,m,rfl,rfl,rfl,cover,fun c h => False.elim (single ⟨c,h⟩),fun _ _ => rfl⟩

theorem FormerOpening.finishTables {ann Γ b member} (o : FormerOpening ann Γ b member) (n : Names)
    (indexFree : member.numIndices = 0) (closed : Closed b.numUniverses member.former.type)
    {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    (M : ConLeche.Name → List Nat → V)
    (recorded : (BlockData.ofRun M (o.blockShape n) [[]]).toLfp ∈ m.lfpBlocks)
    (cover : LfpCover m [])
    (found : E.find? (n.constant member.former.index) = some (formerInfo o n))
    (constructor : ∀ j : Fin member.ctors.length, E.find? (n.constant member.ctors[j].index) = some (.ctorInfo
      (member.ctors[j].translate n (familyFormals b.numUniverses)) b.numParams member.ctors[j].numFields
      (n.constant member.former.index)))
    (plain : ConLeche.reservedBasisNames.contains (n.constant member.former.index) = false)
    (plainCtor : ∀ c ∈ member.ctors, ConLeche.reservedBasisNames.contains (n.constant c.index) = false)
    (formerLeaf : m.M (n.constant member.former.index) = (BlockData.ofRun M (o.blockShape n) [[]]).formerLeaf 0)
    (ctorLeaf : ∀ j : Fin member.ctors.length, m.M (n.constant member.ctors[j].index) =
      ctorLeafAt (BlockData.ofRun M (o.blockShape n) [[]]) 0 j)
    (read : ∀ j : Fin member.ctors.length, CarrierRead M m.M (o.blockShape n) j) :
    ∃ (F : ConLeche.Env) (out : EnvModel V F), F.consts = E.consts ∧ out.M = m.M ∧
      out.lfpBlocks = m.lfpBlocks ∧ LfpCover out [] ∧ HasStructureTable n F b member ∧
      ∀ k, k ≠ n.constant member.former.index → F.findTable? k = E.findTable? k := by
  exact o.finishTablesFromCarrier n indexFree closed m M recorded cover found constructor plain plainCtor
    formerLeaf ctorLeaf (fun j => (read j).toProjectionRead)

end VLean.Core.Families
