import Proof.Families.RecursiveProjection

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower

/-- Add a projection table without changing the recursive declarations or
any interpretation, retaining the observations needed by publication. -/
theorem RecursiveInstallation.finish {roles ann Γ b member} {o : RecursiveFrame roles ann Γ b member}
    {n : Names} {E R : ConLeche.Env} (inst : RecursiveInstallation o n E R)
    (closed : Closed b.numUniverses member.former.type)
    {V : Type _} [ConLeche.SetTheory V] (m : EnvModel V R)
    (M : ConLeche.Name → List Nat → V) (isorts : List (List ConLeche.Level))
    (recorded : (BlockData.ofRun M (o.shape n) isorts).toLfp ∈ m.lfpBlocks)
    (cover : LfpCover m [])
    (fresh : E.find? (n.constant member.former.index) = none)
    (plain : ConLeche.reservedBasisNames.contains (n.constant member.former.index) = false)
    (plainCtor : ∀ c ∈ member.ctors, ConLeche.reservedBasisNames.contains (n.constant c.index) = false)
    (formerLeaf : m.M (n.constant member.former.index) = (BlockData.ofRun M (o.shape n) isorts).formerLeaf 0)
    (ctorLeaf : ∀ j : Fin member.ctors.length, m.M (n.constant member.ctors[j].index) =
      ctorLeafAt (BlockData.ofRun M (o.shape n) isorts) 0 j)
    (small : let d := BlockData.ofRun M (o.shape n) isorts
      (∃ η, d.w η ≠ 0) → ∀ φ ps, FitsS (d.params φ) ps → d.w φ = 0 → ∀ j, j < member.ctors.length →
        TeleIn 0 (d.fields φ 0 j ps (d.toLfp.holes φ ps (d.toLfp.carrier φ ps)))) :
    ∃ (F : ConLeche.Env) (out : EnvModel V F), RecursiveInstallation o n E F ∧
      (member.numIndices = 0 → HasStructureTable n F b member) ∧
      out.M = m.M ∧ out.lfpBlocks = m.lfpBlocks ∧ LfpCover out [] := by
  obtain ⟨F,out,records,same,blocks,cov,tables,keep⟩ :=
    o.finishTables n closed m M isorts recorded cover inst.former inst.constructor plain plainCtor formerLeaf ctorLeaf small
  have lookup (k : ConLeche.Name) : F.find? k = R.find? k := by
    unfold ConLeche.Env.find?
    rw [records]
  have tablesOld (k : ConLeche.Name) (hit : (E.find? k).isSome = true) : F.findTable? k = E.findTable? k := by
    have different : k ≠ n.constant member.former.index := by
      intro eq
      rw [eq,fresh] at hit
      contradiction
    exact (keep k different).trans (inst.tables k hit)
  exact ⟨F,out,⟨records.trans inst.records,
    (fun k ci hit => (lookup k).trans (inst.previous k ci hit)),tablesOld,
    (lookup _).trans inst.former,(fun j => (lookup _).trans (inst.constructor j)),(lookup _).trans inst.recursor⟩,
    tables,same,blocks,cov⟩

end VLean.Core.Families
