/- Authentication pins the former and empty constructor list. Both source
routes for empty families determine the canonical False eliminator. -/
import Proof.Families.EmptyAdmission
import Proof.Families.NamedReplay
import Proof.TermAdmission.NamedTemplate

set_option autoImplicit false
namespace VLean.TermAdmission.FalseReplay
open Core Core.Admission Core.Families CoreSoundness
open ConLeche (falseName)

structure Identity (b : Block) (m : Member) : Prop where
  arity : b.numUniverses = 0
  params : b.numParams = 0
  ctors : m.ctors = []
  type : m.former.type = .sort .zero

theorem identity {b : Block} {m : Member} {prior : List Declaration} (one : b.members = [m])
    (key : m.former.name = falseName) (matched : Reserved.blockMatches (canonical prior) b = true) :
    Identity b m := by
  let iden : Reserved.FamilyIdentity := ⟨[],0,(falseName,.sort .zero),[]⟩
  have lookup : (Reserved.familyRecord falseName).orElse (fun _ => Reserved.generatedFamilies.lookup falseName) =
      some iden := rfl
  simp only [Reserved.blockMatches,one,key,lookup,iden,Reserved.matchesType,Id.run_pure,List.length_nil,
    Bool.and_eq_true,beq_iff_eq] at matched
  have len : m.ctors = [] := List.length_eq_zero_iff.mp matched.1.2.symm
  have termType := matched.1.1.2.2
  have source : m.former.type = .sort .zero := by
    apply NamedTemplate.readBack (index := fun _ => none)
      (fun i => if i = m.former.index then some falseName else canonical prior i) 0
    · intro _ _ impossible
      contradiction
    · simp only [familyFormals,List.range_zero,List.map_nil]
      rw [termType]
      rfl
  exact ⟨matched.1.1.2.1.2,matched.1.1.1.symm,len,source⟩

private theorem indexEmpty {b : Block} {m : Member} {roles : Roles} {ann : Nat → Option Nat}
    {Γ Δ : Context} (step : FamilyStep roles ann Γ b Δ) (one : b.members = [m])
    (idn : Identity b m) :
    IndexedMember roles ann (withColumns Γ b roles) b m ∧ m.recursor.name = m.former.name.str "rec" := by
  cases step with
  | nonrecursive m' shape _ _ recName =>
    have eq : m' = m := List.singleton_inj.mp (shape.single.symm.trans one)
    subst m'
    exact ⟨shape,recName⟩
  | empty m' shape _ _ recName =>
    have eq : m' = m := List.singleton_inj.mp (shape.single.symm.trans one)
    subst m'
    refine ⟨shape.toIndexed ann ?_,recName⟩
    rw [idn.arity,idn.type]
    exact ⟨rfl,rfl,by decide⟩
  | recursive m' shape =>
    have eq : m' = m := List.singleton_inj.mp (shape.single.symm.trans one)
    subst m'
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,flags,_,_,_,_,count,flag,_,_⟩ := shape.shape
    have empty : flags = [] := List.length_eq_zero_iff.mp (by simpa [idn.ctors] using count)
    rw [empty,shape.recursive] at flag
    contradiction
  | direct m' shape =>
    have eq : m' = m := List.singleton_inj.mp (shape.single.symm.trans one)
    subst m'
    have h := shape.nonempty
    rw [idn.ctors] at h
    contradiction
  | directRecursive m' shape =>
    have eq : m' = m := List.singleton_inj.mp (shape.single.symm.trans one)
    subst m'
    have h := shape.nonempty
    rw [idn.ctors] at h
    contradiction
  | «mutual» _ shape =>
    have h := shape.several
    rw [one] at h
    simp at h

def eliminator (parent : ConLeche.Name) (u : ConLeche.Name) : ConLeche.Expr :=
  let f := ConLeche.Expr.const parent []
  .forallE (.forallE f (.sort (.param u))) (.forallE f (.app (.bvar 1) (.bvar 0)))

private theorem closeNil {A B : Expr} (close : ClosePi Abs A [] B) : B = A := by
  generalize eq : ([] : List Expr) = xs at close
  cases close with
  | close_pi_nil => rfl
  | close_pi_snoc => simp at eq

/-- The two empty-family admission routes give the same named eliminator. -/
theorem shape {b : Block} {m : Member} {roles : Roles} {ann : Nat → Option Nat} {Γ Δ : Context}
    (step : FamilyStep roles ann Γ b Δ) (one : b.members = [m]) (idn : Identity b m)
    (n : Names) (closed : m.recursor.type.fvb = 0) :
    m.recursor.name = m.former.name.str "rec" ∧ b.recursive = false ∧ b.large = true ∧
      m.numIndices = 0 ∧ m.isK = false ∧
      (m.recursor.translate n b.recFormals).type = eliminator (n.constant m.former.index) motiveFormal := by
  obtain ⟨indexed,rname⟩ := indexEmpty step one idn
  obtain ⟨a⟩ := indexed.frame
  have large : b.large = true := by simpa [idn.ctors] using a.eliminates.large
  have noK : m.isK = false := by simpa [idn.ctors] using a.eliminates.isK
  have hs : PiTail m.former.type 0 (.sort .zero) := idn.type ▸ .pi_tail_nil _
  have indices : m.numIndices = 0 := by
    have size := indexed.binderCount hs
    simpa [idn.params] using size
  have ps : a.params = [] := List.length_eq_zero_iff.mp (a.former.paramCount.trans idn.params)
  have ix : a.indices = [] := List.length_eq_zero_iff.mp (a.former.indexCount.trans indices)
  have mn : a.minors = [] := List.length_eq_zero_iff.mp (by simpa [idn.ctors] using a.minorCount)
  obtain ⟨r,ri,_,_,md,ma,_⟩ := a.positioned n
  let ns := declarationNames n b.recFormals
  have mpos : r a.motiveDepth = 0 := md.trans idn.params
  have apos : r a.majorDepth = 1 := by
    simpa [IndexedFrame.prefixVars,ps,mn,indices] using ma
  have mtype : a.motiveType = .pi a.majorType (.sort (.param 0)) := by
    have h := a.recursor.motiveShape
    rw [ix] at h
    simpa only [IndexedFrame.majorType,ix,large,Bool.true_eq,ite_true] using closeNil h
  refine ⟨rname,indexed.nonrecursive,large,indices,noK,?_⟩
  have read := a.readRecursorType n r ri closed
  change _ = _ at read
  rw [read]
  simp [NamedReplay.closePis,IndexedFrame.prefixVars,IndexedFrame.motive,IndexedFrame.major,
    IndexedFrame.majorType,ps,mn,ix,idn.arity,large,eliminator,mtype,mpos,apos,
    universes,apps,term,level,declarationNames,Block.recFormals,familyFormals,ConLeche.Expr.abstract1,ConLeche.Expr.mkAppN]

end VLean.TermAdmission.FalseReplay
