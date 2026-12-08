import Proof.Families.RecursiveFrame
import Proof.Families.NormalizedFormer

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem

/-- The same former construction uses the whole parameter and index
telescope. Index universes enter the datum separately from the result
universe, and are justified at the fixed point's closure step. -/
theorem RecursiveMember.installFormer {roles ann Γ b member}
    (family : RecursiveMember roles ann Γ b member) (closed : Closed b.numUniverses member.former.type)
    {shifted terminal : Expr} {locals domains : List Expr} {w : Level}
    (count : locals.length = b.numParams + member.numIndices)
    (shift : LInst member.former.type (universes b.numUniverses b.large.toNat) shifted)
    (opening : Opens ann Γ false 0 shifted locals domains terminal) (sort : Reduces Γ terminal (.sort w))
    (indexSorts : List (List ConLeche.Level))
    (n : Names) {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    (fresh : E.find? (n.constant member.former.index) = none)
    (ordinary : ConLeche.reservedBasisNames.contains (n.constant member.former.index) = false)
    (literal : ConLeche.litGuardNames.contains (n.constant member.former.index) = false)
    (operation : ConLeche.natOpName (n.constant member.former.index) = false)
    (off : OffBase E m.M) (cover : LfpCover m []) :
    let cv := member.former.translate n (familyFormals b.numUniverses)
    let normalized := preparedFormer b n member.former.type locals w
    let level := preparedLevel b n w
    let p := singleBlock b member n normalized level
    let F := E.consC (.indInfo cv (ConLeche.blockCapsAt p 0 b.recursive))
    ∃ (out : EnvModel V F) (ds : List ConLeche.Expr),
      normalized.stripPis (b.numParams + member.numIndices) = some (ds,.sort level) ∧
      (∀ φ, evalS m.M φ cv.type = evalS m.M φ normalized) ∧
      (ConLeche.formerDefHeaded cv = false → cv.type = normalized) ∧
      AgreeOn E m.M out.M ∧ OffBase F out.M ∧ LfpCover out [cv.name] ∧
      out.M cv.name = (BlockData.ofRun m.M p indexSorts).formerLeaf 0 ∧ out.lfpBlocks = m.lfpBlocks := by
  intro cv normalized level p F
  obtain ⟨ds,spine,read,raw⟩ := normalizeFormer count family.formed closed shift opening sort n m ag
  have arity : p.lps.length = b.numUniverses := by change (familyFormals _).length = _; simp [familyFormals]
  obtain ⟨out,agree,offF,cov,value,_,blocks⟩ :=
    VLean.Core.Families.installFormer family.formed closed p indexSorts (Nat.zero_lt_succ 0)
      n cv rfl arity rfl ds level spine (fun _ => rfl) m read (agreementsAtFormals (Γ := Γ) ag p.lps)
      fresh ordinary literal (ConLeche.not_mem_natOpNames_of operation).1
      (ConLeche.not_mem_natOpNames_of operation).2 off cover
  exact ⟨out,ds,spine,read,raw,agree,offF,cov,value,blocks⟩

end VLean.Core.Families
