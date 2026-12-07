import Proof.TermAdmission.ListReplayShape

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.StructuralShape
open Core Core.Admission Core.Families CoreSoundness
open ReservedListShape (linstConstParam)
open NaturalGeneral (closePiRaw closeLamRaw)

/-- A level that is zero is zero under every assignment. -/
theorem valueOfIsZero {u : Level} (h : u.isZero = true) (ρ : Nat → Nat) : value ρ u = 0 := by
  induction u with
  | zero => rfl
  | param => simp [Level.isZero] at h
  | succ => simp [Level.isZero] at h
  | max a b iha ihb =>
    simp only [Level.isZero,Bool.and_eq_true] at h
    simp [value,iha h.1,ihb h.2]
  | imax a b iha ihb =>
    simp only [Level.isZero] at h
    simp [value,ihb h]

/-- A parameter agrees with no zero level. -/
theorem notZeroOfParam {k : Nat} {l : Level} (same : BlockLevel (.param k) l) : l.isZero = false := by
  cases hz : l.isZero with
  | false => rfl
  | true =>
    have h := BlockLevel.eval same ⟨fun _ => .anonymous,fun i => .num .anonymous i⟩ (fun _ => 1)
    rw [readLevel,readLevel,valueOfIsZero hz] at h
    simp [value] at h

theorem linstSortParam {w : Level} {out : Expr} (h : LInst (.sort (.param 0)) [w] out) :
    out = .sort w := by
  cases h with
  | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
  | linst_sort _ v _ _ subst => rw [ReservedListShape.linstParam subst]

def punitRecAt (f c : Nat) : Expr :=
  .pi (.pi (.const f [.param 1]) (.sort (.param 0)))
    (.pi (.app (.bvar 0) (.const c [.param 1])) (.pi (.const f [.param 1]) (.app (.bvar 2) (.bvar 0))))

def punitRhsAt (f c : Nat) : Expr :=
  .lam (.pi (.const f [.param 1]) (.sort (.param 0)))
    (.lam (.app (.bvar 0) (.const c [.param 1])) (.bvar 0))


theorem punitShape {roles : Roles} {ann : Nat → Option Nat} {before : Context} {b : Block} {m : Member}
    {c : Constructor}
    (family : IndexedMember roles ann before b m) (ctors : m.ctors = [c])
    (hu : b.numUniverses = 1) (hp : b.numParams = 0)
    (former : m.former.type = .sort (.param 0)) (ctorType : c.type = .const m.former.index [.param 0]) :
    b.large = true ∧ m.numIndices = 0 ∧ m.isK = false ∧ c.numFields = 0 ∧
      m.recursor.type = punitRecAt m.former.index c.index ∧ c.rhs = punitRhsAt m.former.index c.index := by
  obtain ⟨result,l,ps,is,pds,ids,minors,motiveDepth,majorDepth,shifted,terminal,motiveType,erasure,
    opening,elim,nm,ne,constructors,rec⟩ := family.shape
  have uni : universes b.numUniverses b.large.toNat = [.param b.large.toNat] := by
    simp [universes,hu]
  have shift := opening.shift
  rw [former,uni] at shift
  have shiftEq := linstSortParam shift
  have tele := opening.telescope
  rw [shiftEq] at tele
  obtain ⟨hxs,_,_⟩ := NaturalGeneral.opensSort tele
  obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp hxs
  have numIdx : m.numIndices = 0 := by simpa using opening.indexCount.symm
  have one : m.ctors.length = 1 := by rw [ctors]; rfl
  obtain ⟨x,rfl⟩ : ∃ a, minors = [a] := List.length_eq_one_iff.mp (nm.trans one)
  obtain ⟨e,rfl⟩ : ∃ a, erasure = [a] := List.length_eq_one_iff.mp (ne.trans one)
  have cert := constructors 0 c x e (by simp [ctors]) rfl rfl
  obtain ⟨_,shC,fieldsC,pdsC,domsC,riC,minorDepth,minorType,sortsC,openC,fsorts,minorC,_⟩ := cert
  have shiftC := openC.shift
  rw [ctorType,uni] at shiftC
  have shEqC := linstConstParam shiftC
  have teleC := openC.telescope
  rw [shEqC] at teleC
  obtain ⟨hxsC,_,_⟩ := NaturalGeneral.opensConstRaw teleC
  have fieldsNeq : fieldsC = [] := by simpa using hxsC
  subst fieldsNeq
  have numFields : c.numFields = 0 := by simpa using openC.fieldCount.symm
  have erased : e = true := by
    have := fsorts.visible
    simpa using this
  have large : b.large = true := by
    rw [elim.large]; simp [ctors,erased]
  have resultEq : result = .param b.large.toNat := by
    have r := opening.resultSort
    rw [(NaturalGeneral.opensSort tele).2.2] at r
    rcases r with r | r
    · exact (Expr.sort.inj r).symm
    · exact (Core.Examples.Inversion.noSort r).elim
  have isK : m.isK = false := by
    rw [elim.isK,notZeroOfParam (resultEq ▸ opening.sameLevel)]
    rfl
  have k : b.large.toNat = 1 := by simp [large]
  have uni1 : universes b.numUniverses b.large.toNat = [.param 1] := by simp [universes,hu,k]
  simp only [uni1] at rec
  have motEq : motiveType = .pi (.const m.former.index [.param 1]) (.sort (.param 0)) := by
    have h := NaturalGeneral.ClosePi.raw rec.motiveShape
    simpa [closePiRaw,apps,uni1,large] using h
  subst motEq
  have mnTypeEq := NaturalGeneral.ClosePi.raw minorC.typeShape
  have rhsRaw := NaturalGeneral.CloseLam.raw minorC.equationBody
  have mEq := minorC.localExpr
  subst mEq
  have riCeq : riC = [] := List.eq_nil_of_length_eq_zero (openC.indexCount.trans numIdx)
  subst riCeq
  simp only [uni1] at mnTypeEq
  have mnTypeEq' : minorType = .app (.fvar motiveDepth
      (.pi (.const m.former.index [.param 1]) (.sort (.param 0)))) (.const c.index [.param 1]) := by
    rw [mnTypeEq]; rfl
  subst mnTypeEq'
  have order := rec.localOrder
  obtain ⟨_,_,e1,o1,_,order⟩ := NaturalGeneral.LocalsAfter.snoc (p := [_,_]) order
  obtain ⟨_,_,e2,o2,_,_⟩ := NaturalGeneral.LocalsAfter.snoc (p := [_]) order
  cases e1; cases e2
  simp only [arrayFvb,Expr.fvb,List.foldr_cons,List.foldr_nil] at o1 o2
  have h1 : motiveDepth ≠ minorDepth := by omega
  have h2 : motiveDepth ≠ majorDepth := by omega
  have h3 : minorDepth ≠ majorDepth := by omega
  refine ⟨large,numIdx,isK,numFields,?_,?_⟩
  · have raw := NaturalGeneral.ClosePi.raw rec.typeShape
    rw [raw]
    simp [closePiRaw,apps,abstractLocal,punitRecAt,h1,h2,h3,Ne.symm h1,Ne.symm h2,Ne.symm h3]
  · rw [rhsRaw]
    simp [closeLamRaw,apps,abstractLocal,punitRhsAt,h1,Ne.symm h1]

end VLean.TermAdmission.StructuralShape
