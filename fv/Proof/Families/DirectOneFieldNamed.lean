import Proof.Families.DirectShapeProof
import Proof.Families.Constructor

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness

private theorem lamPrefixTwo {X Y R body rhs : Expr}
    (h : LamPrefix (.pi X (.pi Y R)) rhs 2 body) : rhs = .lam X (.lam Y body) := by
  cases h with
  | lam_prefix_step _ _ _ _ _ next =>
    cases next with
    | lam_prefix_step _ _ _ _ _ stop =>
      cases stop
      rfl

/-- Translated output of the one-field direct row at an ordinary Type-valued
family with no parameters or universe parameters. The scope lift of the
constructor field follows from the actual row's universe instantiation. -/
theorem DirectMember.oneFieldNamed {roles ann Γ b m c} (family : DirectMember roles ann Γ b m)
    (n : Names) (ctors : m.ctors = [c]) (univ : b.numUniverses = 0)
    (former : term (declarationNames n (familyFormals b.numUniverses)) id m.former.type =
      .sort (.succ .zero)) {A : ConLeche.Expr}
    (ctor : term (declarationNames n (familyFormals b.numUniverses)) id c.type =
      .forallE A (.const (n.constant m.former.index) [])) :
    let F := ConLeche.Expr.const (n.constant m.former.index) []
    let C := ConLeche.Expr.const (n.constant c.index) []
    let M := ConLeche.Expr.forallE F (.sort (.param motiveFormal))
    let S := ConLeche.Expr.forallE A (.app (.bvar 1) (.app C (.bvar 0)))
    b.large = true ∧ m.isK = false ∧ c.numFields = 1 ∧
      (m.recursor.translate n b.recFormals).type =
        .forallE M (.forallE S (.forallE F (.app (.bvar 2) (.bvar 0)))) ∧
      term (declarationNames n b.recFormals) id c.rhs =
        .lam M (.lam S (.lam A (.app (.bvar 1) (.bvar 0)))) := by
  intro F C M S
  obtain ⟨l,minors,raw,elim,rec,rows⟩ := family.shape
  rw [raw] at former
  have lg : b.large = true ∧ m.isK = false := by
    rcases elim with ⟨_,large,key⟩ | ⟨zero,_,_⟩
    · exact ⟨large,key⟩
    · have h := zeroEval (declarationNames n (familyFormals b.numUniverses)) (fun _ => 0) zero
      change ConLeche.Expr.sort (level (declarationNames n (familyFormals b.numUniverses)) l) = _ at former
      rw [ConLeche.Expr.sort.inj former] at h
      contradiction
  obtain ⟨minor,hm⟩ := List.length_eq_one_iff.mp (rec.minorCount.trans (by simp [ctors]))
  obtain ⟨field,form,ty,rhs⟩ := (rows 0 c minor (by simp [ctors]) (by simp [hm])).shape
  cases form with
  | nullary count rawCtor =>
    rw [rawCtor] at ctor
    contradiction
  | field domain shifted count rawCtor closed independent formed bare pos shiftedDomain =>
    have code : term (declarationNames n (familyFormals b.numUniverses)) id domain = A := by
      rw [rawCtor] at ctor
      exact (ConLeche.Expr.forallE.inj ctor).1
    have readField := (translatedShift b n id shiftedDomain).trans code
    have rt := rec.typeShape
    rw [hm,ty] at rt
    simp only [directMotive,directResult,directMajor,directMinor,univ,universes,List.range_zero,List.map_nil,
      List.foldr_cons,List.foldr_nil,List.length_singleton,ctors,lg.1,Bool.toNat_true,ite_true] at rt
    rw [rt,ctors] at rhs
    have body : c.rhs =
        .lam (.pi (.const m.former.index []) (.sort (.param 0)))
          (.lam (.pi shifted (.app (.bvar 1) (.app (.const c.index []) (.bvar 0))))
            (.lam shifted (.app (.bvar 1) (.bvar 0)))) := lamPrefixTwo rhs
    refine ⟨lg.1,lg.2,count,?_,?_⟩
    · change term (declarationNames n b.recFormals) id m.recursor.type = _
      rw [rt]
      simp only [term,readField,List.map_nil]
      simp [declarationNames,Block.recFormals,lg.1,univ,level,F,C,M,S]
    · rw [body]
      simp only [term,readField,List.map_nil]
      simp [declarationNames,Block.recFormals,lg.1,univ,level,F,C,M,S]

end VLean.Core.Families
