import Proof.TermAdmission.NaturalGeneralSyntax
import Proof.Families.NaturalExample
import Proof.Families.NormalizedFormer
import Proof.Families.DeterministicOpening

set_option autoImplicit false
namespace VLean.TermAdmission.NaturalGeneral
open Core Core.Families CoreSoundness

/-! Nat's recursor type and equations at arbitrary constant indices. At
indices 0, 1, 2 and 3 they are the reference terms of `Example.Natural`. -/
section Reference
variable (f z s r : Nat)

def motTypeAt : Expr := .pi (.const f []) (.sort (.param 0))
def zTypeAt : Expr := .app (.bvar 0) (.const z [])
def sTypeAt : Expr := directRecursiveMinor (.const f []) (.const s []) 1
def recTypeAt : Expr :=
  .pi (motTypeAt f) (.pi (zTypeAt z) (.pi (sTypeAt f s) (.pi (.const f []) (.app (.bvar 3) (.bvar 0)))))
def zeroRhsAt : Expr := .lam (motTypeAt f) (.lam (zTypeAt z) (.lam (sTypeAt f s) (.bvar 1)))
def succRhsAt : Expr := .lam (motTypeAt f) (.lam (zTypeAt z) (.lam (sTypeAt f s)
  (directRecursiveBody (.const f []) (.const r [.param 0]) 2 1)))

end Reference

theorem recTypeAtReference : recTypeAt 0 1 2 = Example.Natural.recType := rfl
theorem zeroRhsAtReference : zeroRhsAt 0 1 2 = Example.Natural.zeroCtor.rhs := rfl
theorem succRhsAtReference : succRhsAt 0 1 2 3 = Example.Natural.succCtor.rhs := rfl

private theorem positiveAtZero (u : Level) : positive u = decide (0 < value (fun _ => 0) u) := by
  induction u with
  | zero => rfl
  | param => rfl
  | succ a ih => simp [positive,value]
  | max a b ih kh =>
    have eq : 0 < max (value (fun _ => 0) a) (value (fun _ => 0) b) ↔
      0 < value (fun _ => 0) a ∨ 0 < value (fun _ => 0) b := by omega
    simp [positive,value,ih,kh,eq,Bool.decide_or]
  | imax a b ih kh =>
    by_cases zero : value (fun _ => 0) b = 0
    · simp [positive,value,kh,zero]
    · have h : 0 < value (fun _ => 0) b := Nat.pos_of_ne_zero zero
      have pos : 0 < max (value (fun _ => 0) a) (value (fun _ => 0) b) := by omega
      simp [positive,value,kh,zero,h,pos]

/-- The general recursive arm on a block with Nat's raw structural identity
fixes large elimination, the K flag, the field counts, the recursor type and
the ordered equations. The former has no stored value, so its constant
cannot reduce in the staged contexts. -/
theorem naturalShape {roles : Roles} {ann : Nat → Option Nat} {before : Context} {b : Block} {m : Member}
    (family : RecursiveMember roles ann before b m)
    (universesZero : b.numUniverses = 0)
    (former : m.former.type = .sort (.succ .zero))
    {zero succ : Constructor} (ctors : m.ctors = [zero,succ])
    (zeroType : zero.type = .const m.former.index [])
    (succType : succ.type = .pi (.const m.former.index []) (.const m.former.index []))
    (noValue : ∀ v q, ¬ before.1.constValue m.former.index v q) :
    b.large = true ∧ m.isK = false ∧ m.numIndices = 0 ∧ zero.numFields = 0 ∧ succ.numFields = 1 ∧
      m.recursor.type = recTypeAt m.former.index zero.index succ.index ∧
      zero.rhs = zeroRhsAt m.former.index zero.index succ.index ∧
      succ.rhs = succRhsAt m.former.index zero.index succ.index m.recursor.index := by
  obtain ⟨result,l,ps,is,pds,ids,minors,motiveDepth,majorDepth,shifted,terminal,motiveType,erasure,recursion,
    opening,elim,nm,ne,nr,_,constructors,rec⟩ := family.shape
  let ΓF := withTypes before b roles b.formers
  have stuck : ∀ out, ¬ Core.Red ΓF.1 ΓF.2 (.const m.former.index []) out :=
    fun _ => noConstRed (Γ := ΓF) noValue
  have none : universes b.numUniverses b.large.toNat = [] := by simp [universes,universesZero]
  have fam : recursiveFamily b m = .const m.former.index [] := by simp [recursiveFamily,none]
  -- The former opens nothing and ends at Sort 1.
  have sh := opening.shift
  rw [former] at sh
  rw [linstSuccZero sh] at opening
  obtain ⟨bound,_,rfl⟩ := opensSort opening.telescope
  obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp bound
  have indices : m.numIndices = 0 := opening.indexCount.symm
  have resultEq : result = .succ .zero := by
    rcases opening.resultSort with h | h
    · exact (Expr.sort.inj h).symm
    · exact (Core.Examples.Inversion.noSort h).elim
  subst resultEq
  have val : value (fun _ => 0) l = 1 := by
    have h := BlockLevel.eval opening.sameLevel Example.Natural.names (fun _ => 0)
    rw [readLevel,readLevel] at h
    simpa [value] using h.symm
  have large : b.large = true := by
    rw [elim.large,positiveAtZero,val]
    rfl
  have isK : m.isK = false := by
    rw [elim.isK,ctors]
    simp
  -- Two minors, in constructor order.
  rw [ctors] at nm ne nr
  rcases minors with _ | ⟨mz,_ | ⟨ms,_ | ⟨_,_⟩⟩⟩ <;> simp at nm
  rcases erasure with _ | ⟨ez,_ | ⟨es,_ | ⟨_,_⟩⟩⟩ <;> simp at ne
  rcases recursion with _ | ⟨rz,_ | ⟨rs,_ | ⟨_,_⟩⟩⟩ <;> simp at nr
  have cz := constructors 0 zero mz ez rz (by simp [ctors]) rfl rfl rfl
  have cs := constructors 1 succ ms es rs (by simp [ctors]) rfl rfl rfl
  clear constructors
  -- The motive and the major premise.
  have motiveEq : motiveType = .pi (.const m.former.index []) (.sort (.param 0)) := by
    have h := ClosePi.raw rec.motiveShape
    simpa [closePiRaw,apps,fam,large] using h
  subst motiveEq
  -- Zero: no fields, so no hypotheses or calls.
  obtain ⟨_,shZ,fieldsZ,pdsZ,domsZ,riZ,hypsZ,callsZ,walkedZ,rfZ,mzDepth,mzType,sortsZ,
    openZ,_,fieldsRZ,_,minorZ,_⟩ := cz
  have shiftZ := openZ.shift
  rw [zeroType] at shiftZ
  have telZ := openZ.telescope
  rw [linstConst shiftZ] at telZ
  obtain ⟨fz,_,ez⟩ := opensConstRaw telZ
  simp only [List.nil_append] at fz ez
  subst fz
  obtain ⟨rfl,_⟩ := appsConst ez
  have zeroFields : zero.numFields = 0 := openZ.fieldCount.symm
  obtain ⟨rfl,rfl⟩ := RecursiveFields.noFields fieldsRZ
  have mzEq := minorZ.localExpr
  subst mzEq
  have mzTypeEq := ClosePi.raw minorZ.typeShape
  simp [closePiRaw,apps,none] at mzTypeEq
  subst mzTypeEq
  have zeroRhs := CloseLam.raw minorZ.equationBody
  -- Succ: one recursive field.
  obtain ⟨_,shS,fieldsS,pdsS,domsS,riS,hypsS,callsS,walkedS,rfS,msDepth,msType,sortsS,
    openS,_,fieldsRS,_,minorS,_⟩ := cs
  have shiftS := openS.shift
  rw [succType] at shiftS
  have telS := openS.telescope
  rw [linstConstPi shiftS] at telS
  obtain ⟨x,fs,ds,es⟩ := opensArrow telS (by simp [fam,none]; exact appsNotPi rfl _)
  simp only [List.nil_append] at fs es
  subst fs
  obtain ⟨rfl,_⟩ := appsConst (by simpa [fam] using es)
  have succFields : succ.numFields = 1 := openS.fieldCount.symm
  have domsEq : domsS = [.const m.former.index []] := by
    have count := openS.paramCount
    simp at count
    subst count
    simpa using ds
  subst domsEq
  obtain ⟨hd,rfl,rfl⟩ := RecursiveFields.arrow fam stuck fieldsRS
  have msEq := minorS.localExpr
  subst msEq
  have msTypeEq := ClosePi.raw minorS.typeShape
  have succRhs := CloseLam.raw minorS.equationBody
  have recType := ClosePi.raw rec.typeShape
  have order := rec.localOrder
  have fieldOrder := openS.fieldOrder
  have hypOrder := minorS.orderedHyps
  subst msTypeEq
  simp only [List.nil_append,List.append_nil] at order fieldOrder hypOrder recType zeroRhs succRhs
  obtain ⟨_,_,e1,o1,_,order⟩ := LocalsAfter.snoc (p := [_,_,_]) order
  obtain ⟨_,_,e2,o2,_,order⟩ := LocalsAfter.snoc (p := [_,_]) order
  obtain ⟨_,_,e3,o3,_,_⟩ := LocalsAfter.snoc (p := [_]) order
  obtain ⟨_,_,e4,_,o4,_⟩ := LocalsAfter.snoc (p := []) fieldOrder
  obtain ⟨_,_,e5,_,o5,_⟩ := LocalsAfter.snoc (p := []) hypOrder
  cases e1; cases e2; cases e3; cases e4; cases e5
  simp only [arrayFvb,Expr.fvb,List.foldr_cons,List.foldr_nil] at o1 o2 o3 o4 o5
  have a1 : motiveDepth ≠ mzDepth := by omega
  have a2 : motiveDepth ≠ msDepth := by omega
  have a3 : motiveDepth ≠ majorDepth := by omega
  have a4 : mzDepth ≠ msDepth := by omega
  have a5 : mzDepth ≠ majorDepth := by omega
  have a6 : msDepth ≠ majorDepth := by omega
  have a7 : motiveDepth ≠ x := by omega
  have a8 : mzDepth ≠ x := by omega
  have a9 : msDepth ≠ x := by omega
  have a10 : motiveDepth ≠ hd := by omega
  have a11 : x ≠ hd := by omega
  have a12 : mzDepth ≠ hd := by omega
  have a13 : msDepth ≠ hd := by omega
  have levels : universes (b.numUniverses + b.large.toNat) 0 = [.param 0] := by
    simp [universes,universesZero,large]
  refine ⟨large,isK,indices,zeroFields,succFields,?_,?_,?_⟩
  · rw [recType]
    simp [closePiRaw,abstractLocal,apps,fam,none,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,
      Ne.symm a1,Ne.symm a2,Ne.symm a3,Ne.symm a4,Ne.symm a5,Ne.symm a6,Ne.symm a7,Ne.symm a8,
      Ne.symm a9,Ne.symm a10,Ne.symm a11,Ne.symm a12,Ne.symm a13,recTypeAt,motTypeAt,zTypeAt,sTypeAt,
      directRecursiveMinor]
  · rw [zeroRhs]
    simp [closeLamRaw,closePiRaw,abstractLocal,apps,fam,none,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,
      Ne.symm a1,Ne.symm a2,Ne.symm a3,Ne.symm a4,Ne.symm a5,Ne.symm a6,Ne.symm a7,Ne.symm a8,
      Ne.symm a9,Ne.symm a10,Ne.symm a11,Ne.symm a12,Ne.symm a13,zeroRhsAt,motTypeAt,zTypeAt,sTypeAt,
      directRecursiveMinor]
  · rw [succRhs]
    simp [closeLamRaw,closePiRaw,abstractLocal,apps,fam,none,levels,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,
      Ne.symm a1,Ne.symm a2,Ne.symm a3,Ne.symm a4,Ne.symm a5,Ne.symm a6,Ne.symm a7,Ne.symm a8,
      Ne.symm a9,Ne.symm a10,Ne.symm a11,Ne.symm a12,Ne.symm a13,succRhsAt,motTypeAt,zTypeAt,sTypeAt,
      directRecursiveMinor,directRecursiveBody,List.range_succ]

end VLean.TermAdmission.NaturalGeneral
