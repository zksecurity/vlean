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


/-! PProd -/

theorem lgetPair {a b u : Level} {i : Nat} (h : LGet [a,b] i u) : (i = 0 ∧ u = a) ∨ (i = 1 ∧ u = b) := by
  have := lookupLevel h
  rcases i with _ | _ | i
  · simp at this; exact .inl ⟨rfl,this.symm⟩
  · simp at this; exact .inr ⟨rfl,this.symm⟩
  · simp at this

theorem linstParam0 {a b u : Level} (h : LInstL (.param 0) [a,b] u) : u = a := by
  cases h with
  | linstl_skip _ _ closed => simp [lpb] at closed
  | linstl_param _ _ _ lookup =>
    rcases lgetPair lookup with ⟨_,rfl⟩ | ⟨h,_⟩
    · rfl
    · cases h

theorem linstParam1 {a b u : Level} (h : LInstL (.param 1) [a,b] u) : u = b := by
  cases h with
  | linstl_skip _ _ closed => simp [lpb] at closed
  | linstl_param _ _ _ lookup =>
    rcases lgetPair lookup with ⟨h,_⟩ | ⟨_,rfl⟩
    · cases h
    · rfl

theorem linstOne {us : List Level} {u : Level} (h : LInstL (.succ .zero) us u) : u = .succ .zero := by
  cases h with
  | linstl_skip => rfl
  | linstl_succ _ a' _ child =>
    cases child with
    | linstl_skip => rfl
    | linstl_zero => rfl

theorem linstMax {a b u : Level}
    (h : LInstL (.max (.max (.succ .zero) (.param 0)) (.param 1)) [a,b] u) :
    u = .max (.max (.succ .zero) a) b := by
  cases h with
  | linstl_skip _ _ closed => simp [lpb] at closed
  | linstl_max _ _ a' b' _ left right =>
    rw [linstParam1 right]
    cases left with
    | linstl_skip _ _ closed => simp [lpb] at closed
    | linstl_max _ _ a'' b'' _ l2 r2 => rw [linstOne l2,linstParam0 r2]

theorem linstaOne {a b : Level} {ws : List Level} (h : LInstA [.param 0] [a,b] ws) : ws = [a] := by
  generalize e : [Level.param 0] = vs at h
  cases h with
  | linsta_nil => simp at e
  | linsta_snoc p q _ u v pre entry =>
    obtain ⟨rfl,hu⟩ := ReservedListShape.snocInj (show p ++ [u] = [] ++ [Level.param 0] from e.symm)
    subst hu
    rw [NaturalGeneral.linstaNil pre,linstParam0 entry]; rfl

theorem linstPair {a b : Level} {ws : List Level} (h : LInstA [.param 0,.param 1] [a,b] ws) : ws = [a,b] := by
  generalize e : [Level.param 0,Level.param 1] = vs at h
  cases h with
  | linsta_nil => simp at e
  | linsta_snoc p q _ u v pre entry =>
    obtain ⟨rfl,rfl⟩ := ReservedListShape.snocInj (show p ++ [u] = [Level.param 0] ++ [Level.param 1] from e.symm)
    rw [linstaOne pre,linstParam1 entry]; rfl

theorem linstConstPair {c : Nat} {a b : Level} {out : Expr} (h : LInst (.const c [.param 0,.param 1]) [a,b] out) :
    out = .const c [a,b] := by
  cases h with
  | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
  | linst_const _ _ ws _ _ subst => rw [linstPair subst]

theorem linstSortParam1 {a b : Level} {out : Expr} (h : LInst (.sort (.param 1)) [a,b] out) : out = .sort b := by
  cases h with
  | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
  | linst_sort _ v _ _ subst => rw [linstParam1 subst]

theorem linstSortParam0 {a b : Level} {out : Expr} (h : LInst (.sort (.param 0)) [a,b] out) : out = .sort a := by
  cases h with
  | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
  | linst_sort _ v _ _ subst => rw [linstParam0 subst]

theorem linstSortMax {a b : Level} {out : Expr}
    (h : LInst (.sort (.max (.max (.succ .zero) (.param 0)) (.param 1))) [a,b] out) :
    out = .sort (.max (.max (.succ .zero) a) b) := by
  cases h with
  | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
  | linst_sort _ v _ _ subst => rw [linstMax subst]


def pprodFormer : Expr :=
  .pi (.sort (.param 0)) (.pi (.sort (.param 1)) (.sort (.max (.max (.succ .zero) (.param 0)) (.param 1))))

def pprodCtor (f : Nat) : Expr :=
  .pi (.sort (.param 0)) (.pi (.sort (.param 1)) (.pi (.bvar 1) (.pi (.bvar 1)
    (.app (.app (.const f [.param 0,.param 1]) (.bvar 3)) (.bvar 2)))))

theorem linstPProdFormer {a b : Level} {out : Expr} (h : LInst pprodFormer [a,b] out) :
    out = .pi (.sort a) (.pi (.sort b) (.sort (.max (.max (.succ .zero) a) b))) := by
  cases h with
  | linst_skip _ _ _ params => simp [pprodFormer,exprLpb,lpb] at params
  | linst_pi _ _ _ _ _ _ x y =>
    rw [linstSortParam0 x]
    cases y with
    | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
    | linst_pi _ _ _ _ _ _ x2 y2 => rw [linstSortParam1 x2,linstSortMax y2]

theorem linstPProdCtor {f : Nat} {a b : Level} {out : Expr} (h : LInst (pprodCtor f) [a,b] out) :
    out = .pi (.sort a) (.pi (.sort b) (.pi (.bvar 1) (.pi (.bvar 1)
      (.app (.app (.const f [a,b]) (.bvar 3)) (.bvar 2))))) := by
  cases h with
  | linst_skip _ _ _ params => simp [pprodCtor,exprLpb,lpb] at params
  | linst_pi _ _ _ _ _ _ x y =>
    rw [linstSortParam0 x]
    cases y with
    | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
    | linst_pi _ _ _ _ _ _ x2 y2 =>
      rw [linstSortParam1 x2]
      cases y2 with
      | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
      | linst_pi _ _ _ _ _ _ x3 y3 =>
        rw [ReservedListShape.linstBvar x3]
        cases y3 with
        | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
        | linst_pi _ _ _ _ _ _ x4 y4 =>
          rw [ReservedListShape.linstBvar x4]
          cases y4 with
          | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
          | linst_app _ _ _ _ _ _ u v =>
            rw [ReservedListShape.linstBvar v]
            cases u with
            | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
            | linst_app _ _ _ _ _ _ u2 v2 =>
              rw [linstConstPair u2,ReservedListShape.linstBvar v2]


open ReservedListShape (noPiRed stripsSort stripsFvar instPlug) in
theorem opensPair {ann : Nat → Option Nat} {Γ : Context} {a1 a2 s r : Level} {xs ds : List Expr} {z : Expr}
    (h : Opens ann Γ false 0 (.pi (.sort a1) (.pi (.sort a2) (.sort s))) xs ds z)
    (reach : Reduces Γ z (.sort r)) :
    ∃ d1 d2, xs = [.fvar d1 (.sort a1),.fvar d2 (.sort a2)] ∧ ds = [.sort a1,.sort a2] ∧ z = .sort s := by
  cases h with
  | nil =>
    rcases reach with h | h
    · cases h
    · exact (noPiRed h).elim
  | pi head stripped _ _ _ _ _ inst tail =>
    rcases head with h | ⟨_,red⟩
    · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
      rw [stripsSort (stripped rfl)] at inst ⊢
      rw [instPlug inst] at tail
      simp only [Core.Families.Example.plug] at tail
      cases tail with
      | nil =>
        rcases reach with h | h
        · cases h
        · exact (noPiRed h).elim
      | pi head2 stripped2 _ _ _ _ _ inst2 tail2 =>
        rcases head2 with h | ⟨_,red⟩
        · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
          rw [stripsSort (stripped2 rfl)] at inst2 ⊢
          rw [instPlug inst2] at tail2
          obtain ⟨rfl,rfl,rfl⟩ := NaturalGeneral.opensSort tail2
          exact ⟨_,_,rfl,rfl,rfl⟩
        · exact (noPiRed red).elim
    · exact (noPiRed red).elim

open ReservedListShape (stripsFvar instPlug) in
theorem opensMk {ann : Nat → Option Nat} {Γ : Context} {f : Nat} {a b : Level} {xs ds : List Expr} {z : Expr}
    (h : Opens ann Γ true 2 (.pi (.sort a) (.pi (.sort b) (.pi (.bvar 1) (.pi (.bvar 1)
      (.app (.app (.const f [a,b]) (.bvar 3)) (.bvar 2)))))) xs ds z) (ends : z.isPi = false) :
    ∃ d1 X1 d2 X2 d3 d4, xs = [.fvar d1 X1,.fvar d2 X2,.fvar d3 (.fvar d1 X1),.fvar d4 (.fvar d2 X2)] ∧
      ds = [.sort a,.sort b,.fvar d1 X1,.fvar d2 X2] ∧
      z = .app (.app (.const f [a,b]) (.fvar d1 X1)) (.fvar d2 X2) := by
  cases h with
  | pi head stripped annotation _ _ _ _ inst tail =>
    rcases head with h | ⟨bad,_⟩
    · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
      rw [instPlug inst] at tail
      simp [Core.Families.Example.plug] at tail
      cases tail with
      | pi head2 stripped2 _ _ _ _ _ inst2 tail2 =>
        rcases head2 with h | ⟨bad,_⟩
        · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
          rw [instPlug inst2] at tail2
          simp [Core.Families.Example.plug] at tail2
          cases tail2 with
          | nil => simp [Expr.isPi] at ends
          | pi head3 stripped3 _ _ _ _ _ inst3 tail3 =>
            rcases head3 with h | ⟨bad,_⟩
            · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
              rw [stripsFvar (stripped3 rfl)] at inst3 ⊢
              rw [instPlug inst3] at tail3
              simp [Core.Families.Example.plug] at tail3
              cases tail3 with
              | nil => simp [Expr.isPi] at ends
              | pi head4 stripped4 _ _ _ _ _ inst4 tail4 =>
                rcases head4 with h | ⟨bad,_⟩
                · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
                  rw [stripsFvar (stripped4 rfl)] at inst4 ⊢
                  rw [instPlug inst4] at tail4
                  simp [Core.Families.Example.plug] at tail4
                  cases tail4 with
                  | nil => exact ⟨_,_,_,_,_,_,rfl,rfl,rfl⟩
                  | pi head5 =>
                    rcases head5 with h | ⟨bad,_⟩
                    · cases h
                    · cases bad
                · cases bad
            · cases bad
        · cases bad
    · cases bad


def pprodMot (f : Nat) : Expr :=
  .pi (.app (.app (.const f [.param 1,.param 2]) (.bvar 1)) (.bvar 0)) (.sort (.param 0))
def pprodMin (c : Nat) : Expr :=
  .pi (.bvar 2) (.pi (.bvar 2) (.app (.bvar 2)
    (.app (.app (.app (.app (.const c [.param 1,.param 2]) (.bvar 4)) (.bvar 3)) (.bvar 1)) (.bvar 0))))
def pprodMaj (f : Nat) : Expr := .app (.app (.const f [.param 1,.param 2]) (.bvar 3)) (.bvar 2)

/-- The PProd recursor type at arbitrary indices. -/
def pprodRecAt (f c : Nat) : Expr :=
  .pi (.sort (.param 1)) (.pi (.sort (.param 2)) (.pi (pprodMot f) (.pi (pprodMin c)
    (.pi (pprodMaj f) (.app (.bvar 2) (.bvar 0))))))

/-- The PProd.mk equation at arbitrary indices. -/
def pprodRhsAt (f c : Nat) : Expr :=
  .lam (.sort (.param 1)) (.lam (.sort (.param 2)) (.lam (pprodMot f) (.lam (pprodMin c)
    (.lam (.bvar 3) (.lam (.bvar 3) (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)))))))

def aP (dA : Nat) : Expr := .fvar dA (.sort (.param 1))
def bP (dB : Nat) : Expr := .fvar dB (.sort (.param 2))
def motP (f dA dB mD : Nat) : Expr :=
  .fvar mD (.pi (.app (.app (.const f [.param 1,.param 2]) (aP dA)) (bP dB)) (.sort (.param 0)))
def faP (dA hA : Nat) : Expr := .fvar hA (aP dA)
def fbP (dB hB : Nat) : Expr := .fvar hB (bP dB)
def minTy (f c dA dB mD hA hB : Nat) : Expr :=
  closePiRaw [faP dA hA,fbP dB hB]
    (.app (motP f dA dB mD) (.app (.app (.app (.app (.const c [.param 1,.param 2]) (aP dA)) (bP dB))
      (faP dA hA)) (fbP dB hB)))
def minP (f c dA dB mD nD hA hB : Nat) : Expr := .fvar nD (minTy f c dA dB mD hA hB)
def majP (f dA dB jD : Nat) : Expr :=
  .fvar jD (.app (.app (.const f [.param 1,.param 2]) (aP dA)) (bP dB))

theorem pprodRecClose (f c dA dB mD nD jD hA hB : Nat)
    (h1 : dA < dB) (h2 : dB < mD) (h3 : mD < nD) (h4 : nD < jD) (h5 : nD < hA) (h6 : hA < hB) :
    closePiRaw [aP dA,bP dB,motP f dA dB mD,minP f c dA dB mD nD hA hB,majP f dA dB jD]
      (.app (motP f dA dB mD) (majP f dA dB jD)) = pprodRecAt f c := by
  have e1 : dA ≠ dB := by omega
  have e2 : dA ≠ mD := by omega
  have e3 : dA ≠ nD := by omega
  have e4 : dA ≠ jD := by omega
  have e5 : dB ≠ mD := by omega
  have e6 : dB ≠ nD := by omega
  have e7 : dB ≠ jD := by omega
  have e8 : mD ≠ nD := by omega
  have e9 : mD ≠ jD := by omega
  have e10 : nD ≠ jD := by omega
  have e11 : dA ≠ hA := by omega
  have e12 : dA ≠ hB := by omega
  have e13 : dB ≠ hA := by omega
  have e14 : dB ≠ hB := by omega
  have e15 : mD ≠ hA := by omega
  have e16 : mD ≠ hB := by omega
  have e17 : hA ≠ hB := by omega
  simp [closePiRaw,abstractLocal,aP,bP,motP,minP,minTy,faP,fbP,majP,apps,pprodRecAt,pprodMot,pprodMin,pprodMaj,
    e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,
    Ne.symm e1,Ne.symm e2,Ne.symm e3,Ne.symm e4,Ne.symm e5,Ne.symm e6,Ne.symm e7,Ne.symm e8,Ne.symm e9,
    Ne.symm e10,Ne.symm e11,Ne.symm e12,Ne.symm e13,Ne.symm e14,Ne.symm e15,Ne.symm e16,Ne.symm e17]

theorem pprodRhsClose (f c dA dB mD nD hA hB : Nat)
    (h1 : dA < dB) (h2 : dB < mD) (h3 : mD < nD) (h5 : nD < hA) (h6 : hA < hB) :
    closeLamRaw [aP dA,bP dB,motP f dA dB mD,minP f c dA dB mD nD hA hB,faP dA hA,fbP dB hB]
      (.app (.app (minP f c dA dB mD nD hA hB) (faP dA hA)) (fbP dB hB)) = pprodRhsAt f c := by
  have e1 : dA ≠ dB := by omega
  have e2 : dA ≠ mD := by omega
  have e3 : dA ≠ nD := by omega
  have e5 : dB ≠ mD := by omega
  have e6 : dB ≠ nD := by omega
  have e8 : mD ≠ nD := by omega
  have e11 : dA ≠ hA := by omega
  have e12 : dA ≠ hB := by omega
  have e13 : dB ≠ hA := by omega
  have e14 : dB ≠ hB := by omega
  have e15 : mD ≠ hA := by omega
  have e16 : mD ≠ hB := by omega
  have e17 : hA ≠ hB := by omega
  have e18 : nD ≠ hB := by omega
  have e19 : nD ≠ hA := by omega
  simp [closeLamRaw,closePiRaw,abstractLocal,aP,bP,motP,minP,minTy,faP,fbP,apps,pprodRhsAt,pprodMot,pprodMin,
    e1,e2,e3,e5,e6,e8,e11,e12,e13,e14,e15,e16,e17,e18,
    Ne.symm e1,Ne.symm e2,Ne.symm e3,Ne.symm e5,Ne.symm e6,Ne.symm e8,Ne.symm e11,Ne.symm e12,Ne.symm e13,
    Ne.symm e14,Ne.symm e15,Ne.symm e16,Ne.symm e17,Ne.symm e18,e19,Ne.symm e19]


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

/-- A block level that agrees with a level of positive value is positive. -/
theorem positiveOfValue {r l : Level} (same : BlockLevel r l) (h : 0 < value (fun _ => 0) r) :
    positive l = true := by
  have e := BlockLevel.eval same ⟨fun _ => .anonymous,fun _ => .anonymous⟩ (fun _ => 0)
  rw [readLevel,readLevel] at e
  rw [positiveAtZero]
  simp only [decide_eq_true_eq]
  omega

theorem pprodShape {roles : Roles} {ann : Nat → Option Nat} {before : Context} {b : Block} {m : Member}
    {c : Constructor}
    (family : IndexedMember roles ann before b m) (ctors : m.ctors = [c])
    (hu : b.numUniverses = 2) (hp : b.numParams = 2)
    (former : m.former.type = pprodFormer) (ctorType : c.type = pprodCtor m.former.index) :
    b.large = true ∧ m.numIndices = 0 ∧ m.isK = false ∧ c.numFields = 2 ∧
      m.recursor.type = pprodRecAt m.former.index c.index ∧ c.rhs = pprodRhsAt m.former.index c.index := by
  obtain ⟨result,l,ps,is,pds,ids,minors,motiveDepth,majorDepth,shifted,terminal,motiveType,erasure,
    opening,elim,nm,ne,constructors,rec⟩ := family.shape
  have uni : universes b.numUniverses b.large.toNat = [.param b.large.toNat,.param (b.large.toNat+1)] := by
    rw [hu]; rfl
  have shift := opening.shift
  rw [former,uni] at shift
  have shiftEq := linstPProdFormer shift
  have tele := opening.telescope
  rw [shiftEq] at tele
  obtain ⟨dA,dB,hxs,_,hterm⟩ := opensPair tele opening.resultSort
  have indices : is = [] := by
    have len := congrArg List.length hxs
    simp only [List.length_append,opening.paramCount,hp] at len
    exact List.eq_nil_of_length_eq_zero (by simpa using len)
  subst indices
  have resultEq : result = .max (.max (.succ .zero) (.param b.large.toNat)) (.param (b.large.toNat+1)) := by
    have r := opening.resultSort
    rw [hterm] at r
    rcases r with r | r
    · exact (Expr.sort.inj r).symm
    · exact (Core.Examples.Inversion.noSort r).elim
  have large : b.large = true := by
    rw [elim.large]
    have pos : positive l = true := positiveOfValue (resultEq ▸ opening.sameLevel) (by simp [value])
    simp [pos]
  have k : b.large.toNat = 1 := by simp [large]
  have hps : ps = [.fvar dA (.sort (.param 1)),.fvar dB (.sort (.param 2))] := by
    rw [k] at hxs
    simpa using hxs
  subst hps
  have uni1 : universes b.numUniverses b.large.toNat = [.param 1,.param 2] := by rw [uni,k]
  simp only [uni1] at rec constructors
  have numIdx : m.numIndices = 0 := by simpa using opening.indexCount.symm
  have motEq : motiveType = .pi (.app (.app (.const m.former.index [.param 1,.param 2])
      (.fvar dA (.sort (.param 1)))) (.fvar dB (.sort (.param 2)))) (.sort (.param 0)) := by
    have h := NaturalGeneral.ClosePi.raw rec.motiveShape
    simpa [closePiRaw,apps,uni1,large] using h
  subst motEq
  have one : m.ctors.length = 1 := by rw [ctors]; rfl
  obtain ⟨x,rfl⟩ : ∃ a, minors = [a] := List.length_eq_one_iff.mp (nm.trans one)
  obtain ⟨e,rfl⟩ : ∃ a, erasure = [a] := List.length_eq_one_iff.mp (ne.trans one)
  have cert := constructors 0 c x e (by simp [ctors]) rfl rfl
  obtain ⟨_,shC,fieldsC,pdsC,domsC,riC,minorDepth,minorType,sortsC,openC,fsorts,minorC,_⟩ := cert
  have shiftC := openC.shift
  rw [ctorType,uni1] at shiftC
  have shEqC := linstPProdCtor shiftC
  have teleC := openC.telescope
  rw [shEqC] at teleC
  obtain ⟨d1,X1,d2,X2,d3,d4,hxsC,hdsC,hzC⟩ := opensMk teleC (appsNotPi rfl _)
  simp only [List.cons_append,List.nil_append,List.cons.injEq,Expr.fvar.injEq] at hxsC
  obtain ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,hf⟩ := hxsC
  subst hf
  have numFields : c.numFields = 2 := by simpa using openC.fieldCount.symm
  have riCeq : riC = [] := List.eq_nil_of_length_eq_zero (openC.indexCount.trans numIdx)
  subst riCeq
  have isK : m.isK = false := by
    rw [elim.isK]; simp [ctors,numFields]
  have mnTypeEq := NaturalGeneral.ClosePi.raw minorC.typeShape
  have rhsRaw := NaturalGeneral.CloseLam.raw minorC.equationBody
  have mEq := minorC.localExpr
  subst mEq
  simp only [uni1] at mnTypeEq
  have mnTypeEq' : minorType = minTy m.former.index c.index dA dB motiveDepth d3 d4 := by
    rw [mnTypeEq]; rfl
  subst mnTypeEq'
  have order : LocalsAfter [aP dA,bP dB,motP m.former.index dA dB motiveDepth,
      minP m.former.index c.index dA dB motiveDepth minorDepth d3 d4,
      majP m.former.index dA dB majorDepth] 0 := rec.localOrder
  obtain ⟨_,_,e1,o1,_,order⟩ := NaturalGeneral.LocalsAfter.snoc (p := [aP dA,bP dB,
      motP m.former.index dA dB motiveDepth,
      minP m.former.index c.index dA dB motiveDepth minorDepth d3 d4]) order
  obtain ⟨_,_,e2,o2,_,order⟩ := NaturalGeneral.LocalsAfter.snoc (p := [aP dA,bP dB,
      motP m.former.index dA dB motiveDepth]) order
  obtain ⟨_,_,e3,o3,_,order⟩ := NaturalGeneral.LocalsAfter.snoc (p := [aP dA,bP dB]) order
  obtain ⟨_,_,e4,o4,_,order⟩ := NaturalGeneral.LocalsAfter.snoc (p := [aP dA]) order
  have fieldOrder : LocalsAfter [faP dA d3,fbP dB d4]
      (arrayFvb [aP dA,bP dB,motP m.former.index dA dB motiveDepth,
        minP m.former.index c.index dA dB motiveDepth minorDepth d3 d4]) := openC.fieldOrder
  obtain ⟨_,_,e5,o5,l5,fieldOrder⟩ := NaturalGeneral.LocalsAfter.snoc (p := [faP dA d3]) fieldOrder
  obtain ⟨_,_,e6,o6,l6,_⟩ := NaturalGeneral.LocalsAfter.snoc (p := []) fieldOrder
  cases e1; cases e2; cases e3; cases e4; cases e5; cases e6
  simp only [arrayFvb,Expr.fvb,List.foldr_cons,List.foldr_nil,aP,bP,motP,minP,majP,faP,fbP]
    at o1 o2 o3 o4 o5 l5 o6 l6
  have h1 : dA < dB := by omega
  have h2 : dB < motiveDepth := by omega
  have h3 : motiveDepth < minorDepth := by omega
  have h4 : minorDepth < majorDepth := by omega
  have h5 : minorDepth < d3 := by omega
  have h6 : d3 < d4 := by omega
  refine ⟨large,numIdx,isK,numFields,?_,?_⟩
  · have raw := NaturalGeneral.ClosePi.raw rec.typeShape
    rw [raw]
    exact pprodRecClose _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6
  · rw [rhsRaw]
    exact pprodRhsClose _ _ _ _ _ _ _ _ h1 h2 h3 h5 h6


/-- The PUnit block admitted by any family arm. -/
theorem punitOfStep {roles : Roles} {ann : Nat → Option Nat} {before after : Context} {b : Block}
    {m : Member} {c : Constructor}
    (step : FamilyStep roles ann before b after) (one : b.members = [m]) (plain : b.recursive = false)
    (ctors : m.ctors = [c]) (hu : b.numUniverses = 1) (hp : b.numParams = 0)
    (former : m.former.type = .sort (.param 0)) (ctorType : c.type = .const m.former.index [.param 0]) :
    m.recursor.name = .str m.former.name "rec" ∧
      b.large = true ∧ m.numIndices = 0 ∧ m.isK = false ∧ c.numFields = 0 ∧
      m.recursor.type = punitRecAt m.former.index c.index ∧ c.rhs = punitRhsAt m.former.index c.index := by
  cases step with
  | nonrecursive m' family _ _ recName _ _ =>
    obtain rfl : m' = m := List.singleton_inj.mp (family.single.symm.trans one)
    exact ⟨recName,punitShape family ctors hu hp former ctorType⟩
  | recursive m' family => exact Bool.noConfusion (family.recursive.symm.trans plain)
  | directRecursive m' family => exact Bool.noConfusion (family.recursive.symm.trans plain)
  | «mutual» _ family =>
    have := family.several
    rw [one] at this
    simp at this
  | empty m' family =>
    obtain rfl : m' = m := List.singleton_inj.mp (family.single.symm.trans one)
    have := family.noConstructors
    rw [ctors] at this
    cases this
  | direct m' family =>
    obtain rfl : m' = m := List.singleton_inj.mp (family.single.symm.trans one)
    obtain ⟨l,_,sort,elim,_⟩ := family.shape
    rw [former] at sort
    obtain rfl := (Expr.sort.inj sort)
    rcases elim with ⟨pos,_⟩ | ⟨zero,_⟩
    · cases pos
    · cases zero

/-- The PProd block admitted by any family arm. -/
theorem pprodOfStep {roles : Roles} {ann : Nat → Option Nat} {before after : Context} {b : Block}
    {m : Member} {c : Constructor}
    (step : FamilyStep roles ann before b after) (one : b.members = [m]) (plain : b.recursive = false)
    (ctors : m.ctors = [c]) (hu : b.numUniverses = 2) (hp : b.numParams = 2)
    (former : m.former.type = pprodFormer) (ctorType : c.type = pprodCtor m.former.index) :
    m.recursor.name = .str m.former.name "rec" ∧
      b.large = true ∧ m.numIndices = 0 ∧ m.isK = false ∧ c.numFields = 2 ∧
      m.recursor.type = pprodRecAt m.former.index c.index ∧ c.rhs = pprodRhsAt m.former.index c.index := by
  cases step with
  | nonrecursive m' family _ _ recName _ _ =>
    obtain rfl : m' = m := List.singleton_inj.mp (family.single.symm.trans one)
    exact ⟨recName,pprodShape family ctors hu hp former ctorType⟩
  | recursive m' family => exact Bool.noConfusion (family.recursive.symm.trans plain)
  | directRecursive m' family => exact Bool.noConfusion (family.recursive.symm.trans plain)
  | «mutual» _ family =>
    have := family.several
    rw [one] at this
    simp at this
  | empty m' family =>
    obtain rfl : m' = m := List.singleton_inj.mp (family.single.symm.trans one)
    have := family.noConstructors
    rw [ctors] at this
    cases this
  | direct m' family =>
    have := family.noParams
    rw [hp] at this
    exact absurd this (by decide)


/-! OfNat -/

def ofNatFormer (nt : Nat) : Expr :=
  .pi (.sort (.succ (.param 0))) (.pi (.const nt []) (.sort (.succ (.param 0))))

def ofNatCtor (nt f : Nat) : Expr :=
  .pi (.sort (.succ (.param 0))) (.pi (.const nt []) (.pi (.bvar 1)
    (.app (.app (.const f [.param 0]) (.bvar 2)) (.bvar 1))))

theorem linstOfNatFormer {nt : Nat} {w : Level} {out : Expr} (h : LInst (ofNatFormer nt) [w] out) :
    out = .pi (.sort (.succ w)) (.pi (.const nt []) (.sort (.succ w))) := by
  cases h with
  | linst_skip _ _ _ params => simp [ofNatFormer,exprLpb,lpb] at params
  | linst_pi _ _ _ _ _ _ x y =>
    rw [ReservedListShape.linstSortSucc x]
    cases y with
    | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
    | linst_pi _ _ _ _ _ _ x2 y2 =>
      rw [NaturalGeneral.linstConst x2,ReservedListShape.linstSortSucc y2]

theorem linstOfNatCtor {nt f : Nat} {w : Level} {out : Expr} (h : LInst (ofNatCtor nt f) [w] out) :
    out = .pi (.sort (.succ w)) (.pi (.const nt []) (.pi (.bvar 1)
      (.app (.app (.const f [w]) (.bvar 2)) (.bvar 1)))) := by
  cases h with
  | linst_skip _ _ _ params => simp [ofNatCtor,exprLpb,lpb] at params
  | linst_pi _ _ _ _ _ _ x y =>
    rw [ReservedListShape.linstSortSucc x]
    cases y with
    | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
    | linst_pi _ _ _ _ _ _ x2 y2 =>
      rw [NaturalGeneral.linstConst x2]
      cases y2 with
      | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
      | linst_pi _ _ _ _ _ _ x3 y3 =>
        rw [ReservedListShape.linstBvar x3]
        cases y3 with
        | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
        | linst_app _ _ _ _ _ _ u v =>
          rw [ReservedListShape.linstBvar v]
          cases u with
          | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
          | linst_app _ _ _ _ _ _ u2 v2 =>
            rw [ReservedListShape.linstConstParam u2,ReservedListShape.linstBvar v2]

open ReservedListShape (noPiRed stripsSort instPlug) in
theorem opensOfNatFormer {ann : Nat → Option Nat} {Γ : Context} {nt : Nat} {a s r : Level}
    {xs ds : List Expr} {z : Expr}
    (h : Opens ann Γ false 0 (.pi (.sort a) (.pi (.const nt []) (.sort s))) xs ds z)
    (reach : Reduces Γ z (.sort r)) :
    ∃ d1 d2, xs = [.fvar d1 (.sort a),.fvar d2 (.const nt [])] ∧ ds = [.sort a,.const nt []] ∧
      z = .sort s := by
  cases h with
  | nil =>
    rcases reach with h | h
    · cases h
    · exact (noPiRed h).elim
  | pi head stripped _ _ _ _ _ inst tail =>
    rcases head with h | ⟨_,red⟩
    · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
      rw [stripsSort (stripped rfl)] at inst ⊢
      rw [instPlug inst] at tail
      simp only [Core.Families.Example.plug] at tail
      cases tail with
      | nil =>
        rcases reach with h | h
        · cases h
        · exact (noPiRed h).elim
      | pi head2 stripped2 _ _ _ _ _ inst2 tail2 =>
        rcases head2 with h | ⟨_,red⟩
        · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
          rw [NaturalGeneral.stripsConst (stripped2 rfl)] at inst2 ⊢
          rw [instPlug inst2] at tail2
          obtain ⟨rfl,rfl,rfl⟩ := NaturalGeneral.opensSort tail2
          exact ⟨_,_,rfl,rfl,rfl⟩
        · exact (noPiRed red).elim
    · exact (noPiRed red).elim

open ReservedListShape (stripsFvar instPlug) in
theorem opensOfNatMk {ann : Nat → Option Nat} {Γ : Context} {nt f : Nat} {w : Level}
    {xs ds : List Expr} {z : Expr}
    (h : Opens ann Γ true 2 (.pi (.sort (.succ w)) (.pi (.const nt []) (.pi (.bvar 1)
      (.app (.app (.const f [w]) (.bvar 2)) (.bvar 1))))) xs ds z) (ends : z.isPi = false) :
    ∃ d1 X1 d2 X2 d3, xs = [.fvar d1 X1,.fvar d2 X2,.fvar d3 (.fvar d1 X1)] ∧
      ds = [.sort (.succ w),.const nt [],.fvar d1 X1] ∧
      z = .app (.app (.const f [w]) (.fvar d1 X1)) (.fvar d2 X2) := by
  cases h with
  | pi head stripped annotation _ _ _ _ inst tail =>
    rcases head with h | ⟨bad,_⟩
    · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
      rw [instPlug inst] at tail
      simp [Core.Families.Example.plug] at tail
      cases tail with
      | pi head2 stripped2 _ _ _ _ _ inst2 tail2 =>
        rcases head2 with h | ⟨bad,_⟩
        · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
          rw [instPlug inst2] at tail2
          simp [Core.Families.Example.plug] at tail2
          cases tail2 with
          | nil => simp [Expr.isPi] at ends
          | pi head3 stripped3 _ _ _ _ _ inst3 tail3 =>
            rcases head3 with h | ⟨bad,_⟩
            · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
              rw [stripsFvar (stripped3 rfl)] at inst3 ⊢
              rw [instPlug inst3] at tail3
              simp [Core.Families.Example.plug] at tail3
              cases tail3 with
              | nil => exact ⟨_,_,_,_,_,rfl,rfl,rfl⟩
              | pi head4 =>
                rcases head4 with h | ⟨bad,_⟩
                · cases h
                · cases bad
            · cases bad
        · cases bad
    · cases bad


def ofNatMot (f : Nat) : Expr :=
  .pi (.app (.app (.const f [.param 1]) (.bvar 1)) (.bvar 0)) (.sort (.param 0))
def ofNatMin (c : Nat) : Expr :=
  .pi (.bvar 2) (.app (.bvar 1) (.app (.app (.app (.const c [.param 1]) (.bvar 3)) (.bvar 2)) (.bvar 0)))
def ofNatMaj (f : Nat) : Expr := .app (.app (.const f [.param 1]) (.bvar 3)) (.bvar 2)

/-- The OfNat recursor type at arbitrary indices; `nt` is the index of Nat. -/
def ofNatRecAt (nt f c : Nat) : Expr :=
  .pi (.sort (.succ (.param 1))) (.pi (.const nt []) (.pi (ofNatMot f) (.pi (ofNatMin c)
    (.pi (ofNatMaj f) (.app (.bvar 2) (.bvar 0))))))

/-- The OfNat.mk equation at arbitrary indices. -/
def ofNatRhsAt (nt f c : Nat) : Expr :=
  .lam (.sort (.succ (.param 1))) (.lam (.const nt []) (.lam (ofNatMot f) (.lam (ofNatMin c)
    (.lam (.bvar 3) (.app (.bvar 1) (.bvar 0))))))

def aO (dA : Nat) : Expr := .fvar dA (.sort (.succ (.param 1)))
def nO (nt dN : Nat) : Expr := .fvar dN (.const nt [])
def motO (nt f dA dN mD : Nat) : Expr :=
  .fvar mD (.pi (.app (.app (.const f [.param 1]) (aO dA)) (nO nt dN)) (.sort (.param 0)))
def fO (dA hA : Nat) : Expr := .fvar hA (aO dA)
def minTyO (nt f c dA dN mD hA : Nat) : Expr :=
  closePiRaw [fO dA hA]
    (.app (motO nt f dA dN mD) (.app (.app (.app (.const c [.param 1]) (aO dA)) (nO nt dN)) (fO dA hA)))
def minO (nt f c dA dN mD nD hA : Nat) : Expr := .fvar nD (minTyO nt f c dA dN mD hA)
def majO (nt f dA dN jD : Nat) : Expr :=
  .fvar jD (.app (.app (.const f [.param 1]) (aO dA)) (nO nt dN))

theorem ofNatRecClose (nt f c dA dN mD nD jD hA : Nat)
    (h1 : dA < dN) (h2 : dN < mD) (h3 : mD < nD) (h4 : nD < jD) (h5 : nD < hA) :
    closePiRaw [aO dA,nO nt dN,motO nt f dA dN mD,minO nt f c dA dN mD nD hA,majO nt f dA dN jD]
      (.app (motO nt f dA dN mD) (majO nt f dA dN jD)) = ofNatRecAt nt f c := by
  have e1 : dA ≠ dN := by omega
  have e2 : dA ≠ mD := by omega
  have e3 : dA ≠ nD := by omega
  have e4 : dA ≠ jD := by omega
  have e5 : dN ≠ mD := by omega
  have e6 : dN ≠ nD := by omega
  have e7 : dN ≠ jD := by omega
  have e8 : mD ≠ nD := by omega
  have e9 : mD ≠ jD := by omega
  have e10 : nD ≠ jD := by omega
  have e11 : dA ≠ hA := by omega
  have e12 : dN ≠ hA := by omega
  have e13 : mD ≠ hA := by omega
  simp [closePiRaw,abstractLocal,aO,nO,motO,minO,minTyO,fO,majO,apps,ofNatRecAt,ofNatMot,ofNatMin,ofNatMaj,
    e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,
    Ne.symm e1,Ne.symm e2,Ne.symm e3,Ne.symm e4,Ne.symm e5,Ne.symm e6,Ne.symm e7,Ne.symm e8,Ne.symm e9,
    Ne.symm e10,Ne.symm e11,Ne.symm e12,Ne.symm e13]

theorem ofNatRhsClose (nt f c dA dN mD nD hA : Nat)
    (h1 : dA < dN) (h2 : dN < mD) (h3 : mD < nD) (h5 : nD < hA) :
    closeLamRaw [aO dA,nO nt dN,motO nt f dA dN mD,minO nt f c dA dN mD nD hA,fO dA hA]
      (.app (minO nt f c dA dN mD nD hA) (fO dA hA)) = ofNatRhsAt nt f c := by
  have e1 : dA ≠ dN := by omega
  have e2 : dA ≠ mD := by omega
  have e3 : dA ≠ nD := by omega
  have e5 : dN ≠ mD := by omega
  have e6 : dN ≠ nD := by omega
  have e8 : mD ≠ nD := by omega
  have e11 : dA ≠ hA := by omega
  have e12 : dN ≠ hA := by omega
  have e13 : mD ≠ hA := by omega
  have e14 : nD ≠ hA := by omega
  simp [closeLamRaw,closePiRaw,abstractLocal,aO,nO,motO,minO,minTyO,fO,apps,ofNatRhsAt,ofNatMot,ofNatMin,
    e1,e2,e3,e5,e6,e8,e11,e12,e13,e14,
    Ne.symm e1,Ne.symm e2,Ne.symm e3,Ne.symm e5,Ne.symm e6,Ne.symm e8,Ne.symm e11,Ne.symm e12,Ne.symm e13,
    Ne.symm e14]

theorem ofNatShape {roles : Roles} {ann : Nat → Option Nat} {before : Context} {b : Block} {m : Member}
    {c : Constructor} {nt : Nat}
    (family : IndexedMember roles ann before b m) (ctors : m.ctors = [c])
    (hu : b.numUniverses = 1) (hp : b.numParams = 2)
    (former : m.former.type = ofNatFormer nt) (ctorType : c.type = ofNatCtor nt m.former.index) :
    b.large = true ∧ m.numIndices = 0 ∧ m.isK = false ∧ c.numFields = 1 ∧
      m.recursor.type = ofNatRecAt nt m.former.index c.index ∧
      c.rhs = ofNatRhsAt nt m.former.index c.index := by
  obtain ⟨result,l,ps,is,pds,ids,minors,motiveDepth,majorDepth,shifted,terminal,motiveType,erasure,
    opening,elim,nm,ne,constructors,rec⟩ := family.shape
  have uni : universes b.numUniverses b.large.toNat = [.param b.large.toNat] := by
    simp [universes,hu]
  have shift := opening.shift
  rw [former,uni] at shift
  have shiftEq := linstOfNatFormer shift
  have tele := opening.telescope
  rw [shiftEq] at tele
  obtain ⟨dA,dN,hxs,_,hterm⟩ := opensOfNatFormer tele opening.resultSort
  have indices : is = [] := by
    have len := congrArg List.length hxs
    simp only [List.length_append,opening.paramCount,hp] at len
    exact List.eq_nil_of_length_eq_zero (by simpa using len)
  subst indices
  have resultEq : result = .succ (.param b.large.toNat) := by
    have r := opening.resultSort
    rw [hterm] at r
    rcases r with r | r
    · exact (Expr.sort.inj r).symm
    · exact (Core.Examples.Inversion.noSort r).elim
  have large : b.large = true := by
    rw [elim.large]
    have pos : positive l = true := ReservedListShape.positiveOfSucc (resultEq ▸ opening.sameLevel)
    simp [pos]
  have k : b.large.toNat = 1 := by simp [large]
  have hps : ps = [.fvar dA (.sort (.succ (.param 1))),.fvar dN (.const nt [])] := by
    rw [k] at hxs
    simpa using hxs
  subst hps
  have uni1 : universes b.numUniverses b.large.toNat = [.param 1] := by rw [uni,k]
  simp only [uni1] at rec constructors
  have numIdx : m.numIndices = 0 := by simpa using opening.indexCount.symm
  have motEq : motiveType = .pi (.app (.app (.const m.former.index [.param 1])
      (.fvar dA (.sort (.succ (.param 1))))) (.fvar dN (.const nt []))) (.sort (.param 0)) := by
    have h := NaturalGeneral.ClosePi.raw rec.motiveShape
    simpa [closePiRaw,apps,uni1,large] using h
  subst motEq
  have one : m.ctors.length = 1 := by rw [ctors]; rfl
  obtain ⟨x,rfl⟩ : ∃ a, minors = [a] := List.length_eq_one_iff.mp (nm.trans one)
  obtain ⟨e,rfl⟩ : ∃ a, erasure = [a] := List.length_eq_one_iff.mp (ne.trans one)
  have cert := constructors 0 c x e (by simp [ctors]) rfl rfl
  obtain ⟨_,shC,fieldsC,pdsC,domsC,riC,minorDepth,minorType,sortsC,openC,fsorts,minorC,_⟩ := cert
  have shiftC := openC.shift
  rw [ctorType,uni1] at shiftC
  have shEqC := linstOfNatCtor shiftC
  have teleC := openC.telescope
  rw [shEqC] at teleC
  obtain ⟨d1,X1,d2,X2,d3,hxsC,hdsC,hzC⟩ := opensOfNatMk teleC (appsNotPi rfl _)
  simp only [List.cons_append,List.nil_append,List.cons.injEq,Expr.fvar.injEq] at hxsC
  obtain ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,hf⟩ := hxsC
  subst hf
  have numFields : c.numFields = 1 := by simpa using openC.fieldCount.symm
  have riCeq : riC = [] := List.eq_nil_of_length_eq_zero (openC.indexCount.trans numIdx)
  subst riCeq
  have isK : m.isK = false := by
    rw [elim.isK]; simp [ctors,numFields]
  have mnTypeEq := NaturalGeneral.ClosePi.raw minorC.typeShape
  have rhsRaw := NaturalGeneral.CloseLam.raw minorC.equationBody
  have mEq := minorC.localExpr
  subst mEq
  simp only [uni1] at mnTypeEq
  have mnTypeEq' : minorType = minTyO nt m.former.index c.index dA dN motiveDepth d3 := by
    rw [mnTypeEq]; rfl
  subst mnTypeEq'
  have order : LocalsAfter [aO dA,nO nt dN,motO nt m.former.index dA dN motiveDepth,
      minO nt m.former.index c.index dA dN motiveDepth minorDepth d3,
      majO nt m.former.index dA dN majorDepth] 0 := rec.localOrder
  obtain ⟨_,_,e1,o1,_,order⟩ := NaturalGeneral.LocalsAfter.snoc (p := [aO dA,nO nt dN,
      motO nt m.former.index dA dN motiveDepth,
      minO nt m.former.index c.index dA dN motiveDepth minorDepth d3]) order
  obtain ⟨_,_,e2,o2,_,order⟩ := NaturalGeneral.LocalsAfter.snoc (p := [aO dA,nO nt dN,
      motO nt m.former.index dA dN motiveDepth]) order
  obtain ⟨_,_,e3,o3,_,order⟩ := NaturalGeneral.LocalsAfter.snoc (p := [aO dA,nO nt dN]) order
  obtain ⟨_,_,e4,o4,_,order⟩ := NaturalGeneral.LocalsAfter.snoc (p := [aO dA]) order
  have fieldOrder : LocalsAfter [fO dA d3]
      (arrayFvb [aO dA,nO nt dN,motO nt m.former.index dA dN motiveDepth,
        minO nt m.former.index c.index dA dN motiveDepth minorDepth d3]) := openC.fieldOrder
  obtain ⟨_,_,e5,o5,l5,_⟩ := NaturalGeneral.LocalsAfter.snoc (p := []) fieldOrder
  cases e1; cases e2; cases e3; cases e4; cases e5
  simp only [arrayFvb,Expr.fvb,List.foldr_cons,List.foldr_nil,aO,nO,motO,minO,majO,fO]
    at o1 o2 o3 o4 o5 l5
  have h1 : dA < dN := by omega
  have h2 : dN < motiveDepth := by omega
  have h3 : motiveDepth < minorDepth := by omega
  have h4 : minorDepth < majorDepth := by omega
  have h5 : minorDepth < d3 := by omega
  refine ⟨large,numIdx,isK,numFields,?_,?_⟩
  · have raw := NaturalGeneral.ClosePi.raw rec.typeShape
    rw [raw]
    exact ofNatRecClose _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
  · rw [rhsRaw]
    exact ofNatRhsClose _ _ _ _ _ _ _ _ h1 h2 h3 h5

/-- The OfNat block admitted by any family arm. -/
theorem ofNatOfStep {roles : Roles} {ann : Nat → Option Nat} {before after : Context} {b : Block}
    {m : Member} {c : Constructor} {nt : Nat}
    (step : FamilyStep roles ann before b after) (one : b.members = [m]) (plain : b.recursive = false)
    (ctors : m.ctors = [c]) (hu : b.numUniverses = 1) (hp : b.numParams = 2)
    (former : m.former.type = ofNatFormer nt) (ctorType : c.type = ofNatCtor nt m.former.index) :
    m.recursor.name = .str m.former.name "rec" ∧
      b.large = true ∧ m.numIndices = 0 ∧ m.isK = false ∧ c.numFields = 1 ∧
      m.recursor.type = ofNatRecAt nt m.former.index c.index ∧
      c.rhs = ofNatRhsAt nt m.former.index c.index := by
  cases step with
  | nonrecursive m' family _ _ recName _ _ =>
    obtain rfl : m' = m := List.singleton_inj.mp (family.single.symm.trans one)
    exact ⟨recName,ofNatShape family ctors hu hp former ctorType⟩
  | recursive m' family => exact Bool.noConfusion (family.recursive.symm.trans plain)
  | directRecursive m' family => exact Bool.noConfusion (family.recursive.symm.trans plain)
  | «mutual» _ family =>
    have := family.several
    rw [one] at this
    simp at this
  | empty m' family =>
    obtain rfl : m' = m := List.singleton_inj.mp (family.single.symm.trans one)
    have := family.noConstructors
    rw [ctors] at this
    cases this
  | direct m' family =>
    have := family.noParams
    rw [hp] at this
    exact absurd this (by decide)


/-! The recursive arm cannot certify these blocks: no field mentions the family. -/

theorem recFieldsFlag {ann : Nat → Option Nat} {ΓF : Context} {b : Block} {m : Member}
    {params : List Expr} {minDepth : Nat} {motive recApplied : Expr}
    {fields domains hs cs ws rs : List Expr} {flag : Bool}
    (h : RecursiveFields ann ΓF b m params minDepth motive recApplied fields domains hs cs ws rs flag)
    (locals : ∀ d ∈ domains, ∃ a t, d = .fvar a t) : flag = false := by
  induction h with
  | nil => rfl
  | plain fields domains hyps calls walked rfs x domain wasRec step absent ih =>
    exact ih (fun d hd => locals d (List.mem_append_left _ hd))
  | erased fields domains hyps calls walked rfs args argDomains x domain terminal cursor wasRec step view absent ih =>
    obtain ⟨a,t,eq⟩ := locals domain (List.mem_append_right _ (List.mem_singleton_self _))
    rw [eq] at view
    exact (ReservedListShape.occursFvar view.occurs).elim
  | recursive fields domains hyps calls walked rfs args argDomains indices x domain terminal cursor hypType call hypDepth
      wasRec step view target result hyp recur ih =>
    obtain ⟨a,t,eq⟩ := locals domain (List.mem_append_right _ (List.mem_singleton_self _))
    rw [eq] at view
    exact (ReservedListShape.occursFvar view.occurs).elim

theorem punitFlag {roles : Roles} {ann : Nat → Option Nat} {before : Context} {b : Block} {m : Member}
    {c : Constructor}
    (family : RecursiveMember roles ann before b m) (ctors : m.ctors = [c])
    (hu : b.numUniverses = 1) (hp : b.numParams = 0)
    (former : m.former.type = .sort (.param 0)) (ctorType : c.type = .const m.former.index [.param 0]) :
    b.recursive = false := by
  obtain ⟨result,l,ps,is,pds,ids,minors,motiveDepth,majorDepth,shifted,terminal,motiveType,erasure,recursion,
    opening,elim,nm,ne,nr,hrec,constructors,rec⟩ := family.shape
  have uni : universes b.numUniverses b.large.toNat = [.param b.large.toNat] := by
    simp [universes,hu]
  have shift := opening.shift
  rw [former,uni] at shift
  have tele := opening.telescope
  rw [linstSortParam shift] at tele
  obtain ⟨hxs,_,_⟩ := NaturalGeneral.opensSort tele
  obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp hxs
  have one : m.ctors.length = 1 := by rw [ctors]; rfl
  obtain ⟨x,rfl⟩ : ∃ a, minors = [a] := List.length_eq_one_iff.mp (nm.trans one)
  obtain ⟨e,rfl⟩ : ∃ a, erasure = [a] := List.length_eq_one_iff.mp (ne.trans one)
  obtain ⟨r,rfl⟩ : ∃ a, recursion = [a] := List.length_eq_one_iff.mp (nr.trans one)
  have cert := constructors 0 c x e r (by simp [ctors]) rfl rfl rfl
  obtain ⟨_,shC,fieldsC,pdsC,domsC,riC,hypsC,callsC,walkedC,rfC,minorDepth,minorType,sortsC,openC,_,fieldsRC,_,_⟩ := cert
  have shiftC := openC.shift
  rw [ctorType,uni] at shiftC
  have teleC := openC.telescope
  rw [linstConstParam shiftC] at teleC
  obtain ⟨hxsC,hdsC,_⟩ := NaturalGeneral.opensConstRaw teleC
  have fieldsNeq : fieldsC = [] := by simpa using hxsC
  subst fieldsNeq
  have domsNeq : domsC = [] := (by simpa using hdsC : pdsC = [] ∧ domsC = []).2
  subst domsNeq
  have flag := recFieldsFlag fieldsRC (by simp)
  rw [hrec]
  simp [flag]


theorem pprodFlag {roles : Roles} {ann : Nat → Option Nat} {before : Context} {b : Block} {m : Member}
    {c : Constructor}
    (family : RecursiveMember roles ann before b m) (ctors : m.ctors = [c])
    (hu : b.numUniverses = 2) (hp : b.numParams = 2)
    (former : m.former.type = pprodFormer) (ctorType : c.type = pprodCtor m.former.index) :
    b.recursive = false := by
  obtain ⟨result,l,ps,is,pds,ids,minors,motiveDepth,majorDepth,shifted,terminal,motiveType,erasure,recursion,
    opening,elim,nm,ne,nr,hrec,constructors,rec⟩ := family.shape
  have uni : universes b.numUniverses b.large.toNat = [.param b.large.toNat,.param (b.large.toNat+1)] := by
    rw [hu]; rfl
  have shift := opening.shift
  rw [former,uni] at shift
  have tele := opening.telescope
  rw [linstPProdFormer shift] at tele
  obtain ⟨dA,dB,hxs,_,hterm⟩ := opensPair tele opening.resultSort
  have indices : is = [] := by
    have len := congrArg List.length hxs
    simp only [List.length_append,opening.paramCount,hp] at len
    exact List.eq_nil_of_length_eq_zero (by simpa using len)
  subst indices
  have hps : ps = [.fvar dA (.sort (.param b.large.toNat)),.fvar dB (.sort (.param (b.large.toNat+1)))] := by
    simpa using hxs
  subst hps
  have one : m.ctors.length = 1 := by rw [ctors]; rfl
  obtain ⟨x,rfl⟩ : ∃ a, minors = [a] := List.length_eq_one_iff.mp (nm.trans one)
  obtain ⟨e,rfl⟩ : ∃ a, erasure = [a] := List.length_eq_one_iff.mp (ne.trans one)
  obtain ⟨r,rfl⟩ : ∃ a, recursion = [a] := List.length_eq_one_iff.mp (nr.trans one)
  have cert := constructors 0 c x e r (by simp [ctors]) rfl rfl rfl
  obtain ⟨_,shC,fieldsC,pdsC,domsC,riC,hypsC,callsC,walkedC,rfC,minorDepth,minorType,sortsC,openC,_,fieldsRC,_,_⟩ := cert
  have shiftC := openC.shift
  rw [ctorType,uni] at shiftC
  have teleC := openC.telescope
  rw [linstPProdCtor shiftC] at teleC
  obtain ⟨d1,X1,d2,X2,d3,d4,hxsC,hdsC,_⟩ := opensMk teleC (appsNotPi rfl _)
  have len2 : pdsC.length = 2 := openC.paramCount
  obtain ⟨p1,p2,rfl⟩ : ∃ p1 p2, pdsC = [p1,p2] := by
    match pdsC, len2 with
    | [a,b], _ => exact ⟨a,b,rfl⟩
  simp only [List.cons_append,List.nil_append,List.cons.injEq] at hdsC
  obtain ⟨_,_,hd⟩ := hdsC
  subst hd
  have flag := recFieldsFlag fieldsRC (by
    intro d hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
    rcases hd with rfl | rfl <;> exact ⟨_,_,rfl⟩)
  rw [hrec]
  simp [flag]


theorem ofNatFlag {roles : Roles} {ann : Nat → Option Nat} {before : Context} {b : Block} {m : Member}
    {c : Constructor} {nt : Nat}
    (family : RecursiveMember roles ann before b m) (ctors : m.ctors = [c])
    (hu : b.numUniverses = 1) (hp : b.numParams = 2)
    (former : m.former.type = ofNatFormer nt) (ctorType : c.type = ofNatCtor nt m.former.index) :
    b.recursive = false := by
  obtain ⟨result,l,ps,is,pds,ids,minors,motiveDepth,majorDepth,shifted,terminal,motiveType,erasure,recursion,
    opening,elim,nm,ne,nr,hrec,constructors,rec⟩ := family.shape
  have uni : universes b.numUniverses b.large.toNat = [.param b.large.toNat] := by
    simp [universes,hu]
  have shift := opening.shift
  rw [former,uni] at shift
  have tele := opening.telescope
  rw [linstOfNatFormer shift] at tele
  obtain ⟨dA,dN,hxs,_,hterm⟩ := opensOfNatFormer tele opening.resultSort
  have indices : is = [] := by
    have len := congrArg List.length hxs
    simp only [List.length_append,opening.paramCount,hp] at len
    exact List.eq_nil_of_length_eq_zero (by simpa using len)
  subst indices
  have hps : ps = [.fvar dA (.sort (.succ (.param b.large.toNat))),.fvar dN (.const nt [])] := by
    simpa using hxs
  subst hps
  have one : m.ctors.length = 1 := by rw [ctors]; rfl
  obtain ⟨x,rfl⟩ : ∃ a, minors = [a] := List.length_eq_one_iff.mp (nm.trans one)
  obtain ⟨e,rfl⟩ : ∃ a, erasure = [a] := List.length_eq_one_iff.mp (ne.trans one)
  obtain ⟨r,rfl⟩ : ∃ a, recursion = [a] := List.length_eq_one_iff.mp (nr.trans one)
  have cert := constructors 0 c x e r (by simp [ctors]) rfl rfl rfl
  obtain ⟨_,shC,fieldsC,pdsC,domsC,riC,hypsC,callsC,walkedC,rfC,minorDepth,minorType,sortsC,openC,_,fieldsRC,_,_⟩ := cert
  have shiftC := openC.shift
  rw [ctorType,uni] at shiftC
  have teleC := openC.telescope
  rw [linstOfNatCtor shiftC] at teleC
  obtain ⟨d1,X1,d2,X2,d3,hxsC,hdsC,_⟩ := opensOfNatMk teleC (appsNotPi rfl _)
  have len2 : pdsC.length = 2 := openC.paramCount
  obtain ⟨p1,p2,rfl⟩ : ∃ p1 p2, pdsC = [p1,p2] := by
    match pdsC, len2 with
    | [a,b], _ => exact ⟨a,b,rfl⟩
  simp only [List.cons_append,List.nil_append,List.cons.injEq] at hdsC
  obtain ⟨_,_,hd⟩ := hdsC
  subst hd
  have flag := recFieldsFlag fieldsRC (by
    intro d hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
    rcases hd with rfl | rfl <;> exact ⟨_,_,rfl⟩)
  rw [hrec]
  simp [flag]

/-- The PUnit block admitted by any family arm is nonrecursive. -/
theorem punitNonrecursive {roles : Roles} {ann : Nat → Option Nat} {before after : Context} {b : Block}
    {m : Member} {c : Constructor}
    (step : FamilyStep roles ann before b after) (one : b.members = [m])
    (ctors : m.ctors = [c]) (hu : b.numUniverses = 1) (hp : b.numParams = 0)
    (former : m.former.type = .sort (.param 0)) (ctorType : c.type = .const m.former.index [.param 0]) :
    b.recursive = false := by
  cases step with
  | nonrecursive m' family => exact family.nonrecursive
  | empty m' family => exact family.nonrecursive
  | direct m' family => exact family.nonrecursive
  | recursive m' family =>
    obtain rfl : m' = m := List.singleton_inj.mp (family.single.symm.trans one)
    exact punitFlag family ctors hu hp former ctorType
  | directRecursive m' family =>
    obtain rfl : m' = m := List.singleton_inj.mp (family.single.symm.trans one)
    obtain ⟨l,_,_,sort,pz,_⟩ := family.shape
    rw [former] at sort
    obtain rfl := (Expr.sort.inj sort)
    rcases pz with ⟨pos,_⟩ | ⟨zero,_⟩
    · cases pos
    · cases zero
  | «mutual» _ family =>
    have := family.several
    rw [one] at this
    simp at this

/-- The PProd block admitted by any family arm is nonrecursive. -/
theorem pprodNonrecursive {roles : Roles} {ann : Nat → Option Nat} {before after : Context} {b : Block}
    {m : Member} {c : Constructor}
    (step : FamilyStep roles ann before b after) (one : b.members = [m])
    (ctors : m.ctors = [c]) (hu : b.numUniverses = 2) (hp : b.numParams = 2)
    (former : m.former.type = pprodFormer) (ctorType : c.type = pprodCtor m.former.index) :
    b.recursive = false := by
  cases step with
  | nonrecursive m' family => exact family.nonrecursive
  | empty m' family => exact family.nonrecursive
  | direct m' family => exact family.nonrecursive
  | recursive m' family =>
    obtain rfl : m' = m := List.singleton_inj.mp (family.single.symm.trans one)
    exact pprodFlag family ctors hu hp former ctorType
  | directRecursive m' family =>
    have := family.noParams
    rw [hp] at this
    exact absurd this (by decide)
  | «mutual» _ family =>
    have := family.several
    rw [one] at this
    simp at this

/-- The OfNat block admitted by any family arm is nonrecursive. -/
theorem ofNatNonrecursive {roles : Roles} {ann : Nat → Option Nat} {before after : Context} {b : Block}
    {m : Member} {c : Constructor} {nt : Nat}
    (step : FamilyStep roles ann before b after) (one : b.members = [m])
    (ctors : m.ctors = [c]) (hu : b.numUniverses = 1) (hp : b.numParams = 2)
    (former : m.former.type = ofNatFormer nt) (ctorType : c.type = ofNatCtor nt m.former.index) :
    b.recursive = false := by
  cases step with
  | nonrecursive m' family => exact family.nonrecursive
  | empty m' family => exact family.nonrecursive
  | direct m' family => exact family.nonrecursive
  | recursive m' family =>
    obtain rfl : m' = m := List.singleton_inj.mp (family.single.symm.trans one)
    exact ofNatFlag family ctors hu hp former ctorType
  | directRecursive m' family =>
    have := family.noParams
    rw [hp] at this
    exact absurd this (by decide)
  | «mutual» _ family =>
    have := family.several
    rw [one] at this
    simp at this


/-! Mul -/

def mulFormer : Expr := .pi (.sort (.succ (.param 0))) (.sort (.succ (.param 0)))

theorem mulFormer_eq : mulFormer = Example.ListFamily.formerType := rfl

def mulCtor (f : Nat) : Expr :=
  .pi (.sort (.succ (.param 0))) (.pi (.pi (.bvar 0) (.pi (.bvar 1) (.bvar 2)))
    (.app (.const f [.param 0]) (.bvar 1)))

theorem stripsPi {ann : Nat → Option Nat} {a b out : Expr} (h : Strips ann (.pi a b) out) :
    out = .pi a b := by
  cases h with
  | keep => rfl
  | wrapper sp => cases sp

theorem linstFieldPi {us : List Level} {out : Expr} (h : LInst (.pi (.bvar 0) (.pi (.bvar 1) (.bvar 2))) us out) :
    out = .pi (.bvar 0) (.pi (.bvar 1) (.bvar 2)) := by
  cases h with
  | linst_skip => rfl
  | linst_pi _ _ _ _ _ _ a b =>
    rw [ReservedListShape.linstBvar a]
    cases b with
    | linst_skip => rfl
    | linst_pi _ _ _ _ _ _ a2 b2 => rw [ReservedListShape.linstBvar a2,ReservedListShape.linstBvar b2]

theorem linstMulCtor {f : Nat} {w : Level} {out : Expr} (h : LInst (mulCtor f) [w] out) :
    out = .pi (.sort (.succ w)) (.pi (.pi (.bvar 0) (.pi (.bvar 1) (.bvar 2)))
      (.app (.const f [w]) (.bvar 1))) := by
  cases h with
  | linst_skip _ _ _ params => simp [mulCtor,exprLpb,lpb] at params
  | linst_pi _ _ _ _ _ _ x y =>
    rw [ReservedListShape.linstSortSucc x]
    cases y with
    | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
    | linst_pi _ _ _ _ _ _ x2 y2 =>
      rw [linstFieldPi x2]
      cases y2 with
      | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
      | linst_app _ _ _ _ _ _ u v =>
        rw [ReservedListShape.linstConstParam u,ReservedListShape.linstBvar v]

open ReservedListShape (stripsFvar instPlug) in
theorem opensMulMk {ann : Nat → Option Nat} {Γ : Context} {f : Nat} {w : Level} {xs ds : List Expr} {z : Expr}
    (h : Opens ann Γ true 1 (.pi (.sort (.succ w)) (.pi (.pi (.bvar 0) (.pi (.bvar 1) (.bvar 2)))
      (.app (.const f [w]) (.bvar 1)))) xs ds z) (ends : z.isPi = false) :
    ∃ d1 X1 d2, xs = [.fvar d1 X1,.fvar d2 (.pi (.fvar d1 X1) (.pi (.fvar d1 X1) (.fvar d1 X1)))] ∧
      ds = [.sort (.succ w),.pi (.fvar d1 X1) (.pi (.fvar d1 X1) (.fvar d1 X1))] ∧
      z = .app (.const f [w]) (.fvar d1 X1) := by
  cases h with
  | pi head stripped annotation _ _ _ _ inst tail =>
    rcases head with h | ⟨bad,_⟩
    · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
      rw [instPlug inst] at tail
      simp [Core.Families.Example.plug] at tail
      cases tail with
      | nil => simp [Expr.isPi] at ends
      | pi head2 stripped2 _ _ _ _ _ inst2 tail2 =>
        rcases head2 with h | ⟨bad,_⟩
        · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
          rw [stripsPi (stripped2 rfl)] at inst2 ⊢
          rw [instPlug inst2] at tail2
          simp [Core.Families.Example.plug] at tail2
          cases tail2 with
          | nil => exact ⟨_,_,_,rfl,rfl,rfl⟩
          | pi head3 =>
            rcases head3 with h | ⟨bad,_⟩
            · cases h
            · cases bad
        · cases bad
    · cases bad


def mulMin (c : Nat) : Expr :=
  .pi (.pi (.bvar 1) (.pi (.bvar 2) (.bvar 3)))
    (.app (.bvar 1) (.app (.app (.const c [.param 1]) (.bvar 2)) (.bvar 0)))

/-- The Mul recursor type at arbitrary indices. -/
def mulRecAt (f c : Nat) : Expr :=
  .pi ReservedListShape.tySort (.pi (ReservedListShape.motT f) (.pi (mulMin c)
    (.pi (.app (ReservedListShape.famAt f) (.bvar 2)) (.app (.bvar 2) (.bvar 0)))))

/-- The Mul.mk equation at arbitrary indices. -/
def mulRhsAt (f c : Nat) : Expr :=
  .lam ReservedListShape.tySort (.lam (ReservedListShape.motT f) (.lam (mulMin c)
    (.lam (.pi (.bvar 2) (.pi (.bvar 3) (.bvar 4))) (.app (.bvar 1) (.bvar 0)))))

def fldM (dA hA : Nat) : Expr :=
  .fvar hA (.pi (ReservedListShape.aV dA) (.pi (ReservedListShape.aV dA) (ReservedListShape.aV dA)))
def minTyM (f c dA mD hA : Nat) : Expr :=
  closePiRaw [fldM dA hA]
    (.app (ReservedListShape.motV f dA mD)
      (.app (.app (.const c [.param 1]) (ReservedListShape.aV dA)) (fldM dA hA)))
def minM (f c dA mD nD hA : Nat) : Expr := .fvar nD (minTyM f c dA mD hA)

theorem mulRecClose (f c dA mD nD jD hA : Nat)
    (h1 : dA < mD) (h2 : mD < nD) (h3 : nD < jD) (h4 : nD < hA) :
    closePiRaw [ReservedListShape.aV dA,ReservedListShape.motV f dA mD,minM f c dA mD nD hA,
      ReservedListShape.majV f dA jD]
      (.app (ReservedListShape.motV f dA mD) (ReservedListShape.majV f dA jD)) = mulRecAt f c := by
  have e1 : dA ≠ mD := by omega
  have e2 : dA ≠ nD := by omega
  have e3 : dA ≠ jD := by omega
  have e4 : mD ≠ nD := by omega
  have e5 : mD ≠ jD := by omega
  have e6 : nD ≠ jD := by omega
  have e7 : dA ≠ hA := by omega
  have e8 : mD ≠ hA := by omega
  simp [closePiRaw,abstractLocal,ReservedListShape.aV,ReservedListShape.motV,ReservedListShape.majV,minM,minTyM,
    fldM,apps,mulRecAt,mulMin,ReservedListShape.motT,ReservedListShape.tySort,ReservedListShape.famAt,
    e1,e2,e3,e4,e5,e6,e7,e8,
    Ne.symm e1,Ne.symm e2,Ne.symm e3,Ne.symm e4,Ne.symm e5,Ne.symm e6,Ne.symm e7,Ne.symm e8]

theorem mulRhsClose (f c dA mD nD hA : Nat)
    (h1 : dA < mD) (h2 : mD < nD) (h4 : nD < hA) :
    closeLamRaw [ReservedListShape.aV dA,ReservedListShape.motV f dA mD,minM f c dA mD nD hA,fldM dA hA]
      (.app (minM f c dA mD nD hA) (fldM dA hA)) = mulRhsAt f c := by
  have e1 : dA ≠ mD := by omega
  have e2 : dA ≠ nD := by omega
  have e4 : mD ≠ nD := by omega
  have e7 : dA ≠ hA := by omega
  have e8 : mD ≠ hA := by omega
  have e9 : nD ≠ hA := by omega
  simp [closeLamRaw,closePiRaw,abstractLocal,ReservedListShape.aV,ReservedListShape.motV,minM,minTyM,fldM,
    apps,mulRhsAt,mulMin,ReservedListShape.motT,ReservedListShape.tySort,ReservedListShape.famAt,
    e1,e2,e4,e7,e8,e9,Ne.symm e1,Ne.symm e2,Ne.symm e4,Ne.symm e7,Ne.symm e8,Ne.symm e9]


theorem mulShape {roles : Roles} {ann : Nat → Option Nat} {before : Context} {b : Block} {m : Member}
    {c : Constructor}
    (family : IndexedMember roles ann before b m) (ctors : m.ctors = [c])
    (hu : b.numUniverses = 1) (hp : b.numParams = 1)
    (former : m.former.type = mulFormer) (ctorType : c.type = mulCtor m.former.index) :
    b.large = true ∧ m.numIndices = 0 ∧ m.isK = false ∧ c.numFields = 1 ∧
      m.recursor.type = mulRecAt m.former.index c.index ∧ c.rhs = mulRhsAt m.former.index c.index := by
  obtain ⟨result,l,ps,is,pds,ids,minors,motiveDepth,majorDepth,shifted,terminal,motiveType,erasure,
    opening,elim,nm,ne,constructors,rec⟩ := family.shape
  have uni : universes b.numUniverses b.large.toNat = [.param b.large.toNat] := by
    simp [universes,hu]
  have shift := opening.shift
  rw [former,mulFormer_eq,uni] at shift
  have tele := opening.telescope
  rw [ReservedListShape.linstFormer shift] at tele
  obtain ⟨dA,hps,_,hterm⟩ := ReservedListShape.opensFormer tele opening.resultSort
  have indices : is = [] := by
    have len := congrArg List.length hps
    simp only [List.length_append,List.length_singleton,opening.paramCount,hp] at len
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst indices
  have resultEq : result = .succ (.param b.large.toNat) := by
    have r := opening.resultSort
    rw [hterm] at r
    rcases r with r | r
    · exact (Expr.sort.inj r).symm
    · exact (Core.Examples.Inversion.noSort r).elim
  have large : b.large = true := by
    rw [elim.large]
    have pos : positive l = true := ReservedListShape.positiveOfSucc (resultEq ▸ opening.sameLevel)
    simp [pos]
  have k : b.large.toNat = 1 := by simp [large]
  have uni1 : universes b.numUniverses b.large.toNat = [.param 1] := by rw [uni,k]
  have hps' : ps = [.fvar dA (.sort (.succ (.param 1)))] := by
    rw [k] at hps
    simpa using hps
  subst hps'
  simp only [uni1] at rec constructors
  have numIdx : m.numIndices = 0 := by simpa using opening.indexCount.symm
  have motEq : motiveType = .pi (.app (.const m.former.index [.param 1])
      (.fvar dA (.sort (.succ (.param 1))))) (.sort (.param 0)) := by
    have h := NaturalGeneral.ClosePi.raw rec.motiveShape
    simpa [closePiRaw,apps,uni1,large] using h
  subst motEq
  have one : m.ctors.length = 1 := by rw [ctors]; rfl
  obtain ⟨x,rfl⟩ : ∃ a, minors = [a] := List.length_eq_one_iff.mp (nm.trans one)
  obtain ⟨e,rfl⟩ : ∃ a, erasure = [a] := List.length_eq_one_iff.mp (ne.trans one)
  have cert := constructors 0 c x e (by simp [ctors]) rfl rfl
  obtain ⟨_,shC,fieldsC,pdsC,domsC,riC,minorDepth,minorType,sortsC,openC,fsorts,minorC,_⟩ := cert
  have shiftC := openC.shift
  rw [ctorType,uni1] at shiftC
  have teleC := openC.telescope
  rw [linstMulCtor shiftC] at teleC
  obtain ⟨d1,X1,d2,hxsC,hdsC,hzC⟩ := opensMulMk teleC (appsNotPi rfl _)
  simp only [List.cons_append,List.nil_append,List.cons.injEq,Expr.fvar.injEq] at hxsC
  obtain ⟨⟨rfl,rfl⟩,hf⟩ := hxsC
  subst hf
  have numFields : c.numFields = 1 := by simpa using openC.fieldCount.symm
  have riCeq : riC = [] := List.eq_nil_of_length_eq_zero (openC.indexCount.trans numIdx)
  subst riCeq
  have isK : m.isK = false := by
    rw [elim.isK]; simp [ctors,numFields]
  have mnTypeEq := NaturalGeneral.ClosePi.raw minorC.typeShape
  have rhsRaw := NaturalGeneral.CloseLam.raw minorC.equationBody
  have mEq := minorC.localExpr
  subst mEq
  simp only [uni1] at mnTypeEq
  have mnTypeEq' : minorType = minTyM m.former.index c.index dA motiveDepth d2 := by
    rw [mnTypeEq]; rfl
  subst mnTypeEq'
  have order : LocalsAfter [ReservedListShape.aV dA,ReservedListShape.motV m.former.index dA motiveDepth,
      minM m.former.index c.index dA motiveDepth minorDepth d2,
      ReservedListShape.majV m.former.index dA majorDepth] 0 := rec.localOrder
  obtain ⟨_,_,e1,o1,_,order⟩ := NaturalGeneral.LocalsAfter.snoc (p := [ReservedListShape.aV dA,
      ReservedListShape.motV m.former.index dA motiveDepth,
      minM m.former.index c.index dA motiveDepth minorDepth d2]) order
  obtain ⟨_,_,e2,o2,_,order⟩ := NaturalGeneral.LocalsAfter.snoc (p := [ReservedListShape.aV dA,
      ReservedListShape.motV m.former.index dA motiveDepth]) order
  obtain ⟨_,_,e3,o3,_,order⟩ := NaturalGeneral.LocalsAfter.snoc (p := [ReservedListShape.aV dA]) order
  obtain ⟨_,_,e4,o4,_,order⟩ := NaturalGeneral.LocalsAfter.snoc (p := []) order
  have fieldOrder : LocalsAfter [fldM dA d2]
      (arrayFvb [ReservedListShape.aV dA,ReservedListShape.motV m.former.index dA motiveDepth,
        minM m.former.index c.index dA motiveDepth minorDepth d2]) := openC.fieldOrder
  obtain ⟨_,_,e5,o5,l5,_⟩ := NaturalGeneral.LocalsAfter.snoc (p := []) fieldOrder
  cases e1; cases e2; cases e3; cases e4; cases e5
  simp only [arrayFvb,Expr.fvb,List.foldr_cons,List.foldr_nil,ReservedListShape.aV,ReservedListShape.motV,
    minM,ReservedListShape.majV,fldM] at o1 o2 o3 o4 o5 l5
  have h1 : dA < motiveDepth := by omega
  have h2 : motiveDepth < minorDepth := by omega
  have h3 : minorDepth < majorDepth := by omega
  have h4 : minorDepth < d2 := by omega
  refine ⟨large,numIdx,isK,numFields,?_,?_⟩
  · have raw := NaturalGeneral.ClosePi.raw rec.typeShape
    rw [raw]
    exact mulRecClose _ _ _ _ _ _ _ h1 h2 h3 h4
  · rw [rhsRaw]
    exact mulRhsClose _ _ _ _ _ _ h1 h2 h4


/-- Types built from locals and Pi alone. -/
def FvarPi : Expr → Bool
  | .fvar .. => true
  | .pi a b => FvarPi a && FvarPi b
  | _ => false

theorem occursFvarPi {e : Expr} {block : List Expr} {flag : Bool} (h : Occurs e block flag)
    (ok : FvarPi e = true) : flag = false := by
  induction h with
  | occurs_leaf => rfl
  | occurs_const => simp [FvarPi] at ok
  | occurs_proj => simp [FvarPi] at ok
  | occurs_app => simp [FvarPi] at ok
  | occurs_lam => simp [FvarPi] at ok
  | occurs_pi a b block left right first second ihl ihr =>
    simp only [FvarPi,Bool.and_eq_true] at ok
    rw [ihl ok.1,ihr ok.2]; rfl
  | occurs_let => simp [FvarPi] at ok

theorem recFieldsFlagPi {ann : Nat → Option Nat} {ΓF : Context} {b : Block} {m : Member}
    {params : List Expr} {minDepth : Nat} {motive recApplied : Expr}
    {fields domains hs cs ws rs : List Expr} {flag : Bool}
    (h : RecursiveFields ann ΓF b m params minDepth motive recApplied fields domains hs cs ws rs flag)
    (locals : ∀ d ∈ domains, FvarPi d = true) : flag = false := by
  induction h with
  | nil => rfl
  | plain fields domains hyps calls walked rfs x domain wasRec step absent ih =>
    exact ih (fun d hd => locals d (List.mem_append_left _ hd))
  | erased fields domains hyps calls walked rfs args argDomains x domain terminal cursor wasRec step view absent ih =>
    have := occursFvarPi view.occurs (locals domain (List.mem_append_right _ (List.mem_singleton_self _)))
    cases this
  | recursive fields domains hyps calls walked rfs args argDomains indices x domain terminal cursor hypType call hypDepth
      wasRec step view target result hyp recur ih =>
    have := occursFvarPi view.occurs (locals domain (List.mem_append_right _ (List.mem_singleton_self _)))
    cases this

theorem mulFlag {roles : Roles} {ann : Nat → Option Nat} {before : Context} {b : Block} {m : Member}
    {c : Constructor}
    (family : RecursiveMember roles ann before b m) (ctors : m.ctors = [c])
    (hu : b.numUniverses = 1) (hp : b.numParams = 1)
    (former : m.former.type = mulFormer) (ctorType : c.type = mulCtor m.former.index) :
    b.recursive = false := by
  obtain ⟨result,l,ps,is,pds,ids,minors,motiveDepth,majorDepth,shifted,terminal,motiveType,erasure,recursion,
    opening,elim,nm,ne,nr,hrec,constructors,rec⟩ := family.shape
  have uni : universes b.numUniverses b.large.toNat = [.param b.large.toNat] := by
    simp [universes,hu]
  have shift := opening.shift
  rw [former,mulFormer_eq,uni] at shift
  have tele := opening.telescope
  rw [ReservedListShape.linstFormer shift] at tele
  obtain ⟨dA,hps,_,hterm⟩ := ReservedListShape.opensFormer tele opening.resultSort
  have indices : is = [] := by
    have len := congrArg List.length hps
    simp only [List.length_append,List.length_singleton,opening.paramCount,hp] at len
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst indices
  have hps' : ps = [.fvar dA (.sort (.succ (.param b.large.toNat)))] := by simpa using hps
  subst hps'
  have one : m.ctors.length = 1 := by rw [ctors]; rfl
  obtain ⟨x,rfl⟩ : ∃ a, minors = [a] := List.length_eq_one_iff.mp (nm.trans one)
  obtain ⟨e,rfl⟩ : ∃ a, erasure = [a] := List.length_eq_one_iff.mp (ne.trans one)
  obtain ⟨r,rfl⟩ : ∃ a, recursion = [a] := List.length_eq_one_iff.mp (nr.trans one)
  have cert := constructors 0 c x e r (by simp [ctors]) rfl rfl rfl
  obtain ⟨_,shC,fieldsC,pdsC,domsC,riC,hypsC,callsC,walkedC,rfC,minorDepth,minorType,sortsC,openC,_,fieldsRC,_,_⟩ := cert
  have shiftC := openC.shift
  rw [ctorType,uni] at shiftC
  have teleC := openC.telescope
  rw [linstMulCtor shiftC] at teleC
  obtain ⟨d1,X1,d2,hxsC,hdsC,_⟩ := opensMulMk teleC (appsNotPi rfl _)
  obtain ⟨p1,rfl⟩ : ∃ p1, pdsC = [p1] := List.length_eq_one_iff.mp openC.paramCount
  simp only [List.cons_append,List.nil_append,List.cons.injEq] at hdsC
  obtain ⟨_,hd⟩ := hdsC
  subst hd
  have flag := recFieldsFlagPi fieldsRC (by
    intro d hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
    subst hd
    simp [FvarPi])
  rw [hrec]
  simp [flag]

/-- The Mul block admitted by any family arm is nonrecursive. -/
theorem mulNonrecursive {roles : Roles} {ann : Nat → Option Nat} {before after : Context} {b : Block}
    {m : Member} {c : Constructor}
    (step : FamilyStep roles ann before b after) (one : b.members = [m])
    (ctors : m.ctors = [c]) (hu : b.numUniverses = 1) (hp : b.numParams = 1)
    (former : m.former.type = mulFormer) (ctorType : c.type = mulCtor m.former.index) :
    b.recursive = false := by
  cases step with
  | nonrecursive m' family => exact family.nonrecursive
  | empty m' family => exact family.nonrecursive
  | direct m' family => exact family.nonrecursive
  | recursive m' family =>
    obtain rfl : m' = m := List.singleton_inj.mp (family.single.symm.trans one)
    exact mulFlag family ctors hu hp former ctorType
  | directRecursive m' family =>
    have := family.noParams
    rw [hp] at this
    exact absurd this (by decide)
  | «mutual» _ family =>
    have := family.several
    rw [one] at this
    simp at this

/-- The Mul block admitted by any family arm. -/
theorem mulOfStep {roles : Roles} {ann : Nat → Option Nat} {before after : Context} {b : Block}
    {m : Member} {c : Constructor}
    (step : FamilyStep roles ann before b after) (one : b.members = [m]) (plain : b.recursive = false)
    (ctors : m.ctors = [c]) (hu : b.numUniverses = 1) (hp : b.numParams = 1)
    (former : m.former.type = mulFormer) (ctorType : c.type = mulCtor m.former.index) :
    m.recursor.name = .str m.former.name "rec" ∧
      b.large = true ∧ m.numIndices = 0 ∧ m.isK = false ∧ c.numFields = 1 ∧
      m.recursor.type = mulRecAt m.former.index c.index ∧ c.rhs = mulRhsAt m.former.index c.index := by
  cases step with
  | nonrecursive m' family _ _ recName _ _ =>
    obtain rfl : m' = m := List.singleton_inj.mp (family.single.symm.trans one)
    exact ⟨recName,mulShape family ctors hu hp former ctorType⟩
  | recursive m' family => exact Bool.noConfusion (family.recursive.symm.trans plain)
  | directRecursive m' family => exact Bool.noConfusion (family.recursive.symm.trans plain)
  | «mutual» _ family =>
    have := family.several
    rw [one] at this
    simp at this
  | empty m' family =>
    obtain rfl : m' = m := List.singleton_inj.mp (family.single.symm.trans one)
    have := family.noConstructors
    rw [ctors] at this
    cases this
  | direct m' family =>
    have := family.noParams
    rw [hp] at this
    exact absurd this (by decide)


/-! HMul -/

theorem lgetTriple {a b c u : Level} {i : Nat} (h : LGet [a,b,c] i u) :
    (i = 0 ∧ u = a) ∨ (i = 1 ∧ u = b) ∨ (i = 2 ∧ u = c) := by
  have := lookupLevel h
  rcases i with _ | _ | _ | i
  · simp at this; exact .inl ⟨rfl,this.symm⟩
  · simp at this; exact .inr (.inl ⟨rfl,this.symm⟩)
  · simp at this; exact .inr (.inr ⟨rfl,this.symm⟩)
  · simp at this

theorem linstT0 {a b c u : Level} (h : LInstL (.param 0) [a,b,c] u) : u = a := by
  cases h with
  | linstl_skip _ _ closed => simp [lpb] at closed
  | linstl_param _ _ _ lookup =>
    rcases lgetTriple lookup with ⟨_,rfl⟩ | ⟨h,_⟩ | ⟨h,_⟩
    · rfl
    · cases h
    · cases h

theorem linstT1 {a b c u : Level} (h : LInstL (.param 1) [a,b,c] u) : u = b := by
  cases h with
  | linstl_skip _ _ closed => simp [lpb] at closed
  | linstl_param _ _ _ lookup =>
    rcases lgetTriple lookup with ⟨h,_⟩ | ⟨_,rfl⟩ | ⟨h,_⟩
    · cases h
    · rfl
    · cases h

theorem linstT2 {a b c u : Level} (h : LInstL (.param 2) [a,b,c] u) : u = c := by
  cases h with
  | linstl_skip _ _ closed => simp [lpb] at closed
  | linstl_param _ _ _ lookup =>
    rcases lgetTriple lookup with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,rfl⟩
    · cases h
    · cases h
    · rfl

theorem linstSuccT {x : Nat} {a b c u r : Level} (hx : x = 0 ∨ x = 1 ∨ x = 2)
    (h : LInstL (.succ (.param x)) [a,b,c] u) (inner : ∀ o, LInstL (.param x) [a,b,c] o → o = r) :
    u = .succ r := by
  cases h with
  | linstl_skip _ _ closed => simp [lpb] at closed
  | linstl_succ _ a' _ child => rw [inner _ child]

theorem linstSortS0 {a b c : Level} {out : Expr} (h : LInst (.sort (.succ (.param 0))) [a,b,c] out) :
    out = .sort (.succ a) := by
  cases h with
  | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
  | linst_sort _ v _ _ subst => rw [linstSuccT (Or.inl rfl) subst (fun o h => linstT0 h)]

theorem linstSortS1 {a b c : Level} {out : Expr} (h : LInst (.sort (.succ (.param 1))) [a,b,c] out) :
    out = .sort (.succ b) := by
  cases h with
  | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
  | linst_sort _ v _ _ subst => rw [linstSuccT (Or.inr (Or.inl rfl)) subst (fun o h => linstT1 h)]

theorem linstSortS2 {a b c : Level} {out : Expr} (h : LInst (.sort (.succ (.param 2))) [a,b,c] out) :
    out = .sort (.succ c) := by
  cases h with
  | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
  | linst_sort _ v _ _ subst => rw [linstSuccT (Or.inr (Or.inr rfl)) subst (fun o h => linstT2 h)]

theorem linstMaxH {a b c u : Level}
    (h : LInstL (.max (.max (.succ (.param 0)) (.succ (.param 1))) (.succ (.param 2))) [a,b,c] u) :
    u = .max (.max (.succ a) (.succ b)) (.succ c) := by
  cases h with
  | linstl_skip _ _ closed => simp [lpb] at closed
  | linstl_max _ _ a' b' _ left right =>
    rw [linstSuccT (Or.inr (Or.inr rfl)) right (fun o h => linstT2 h)]
    cases left with
    | linstl_skip _ _ closed => simp [lpb] at closed
    | linstl_max _ _ a'' b'' _ l2 r2 =>
      rw [linstSuccT (Or.inl rfl) l2 (fun o h => linstT0 h),
        linstSuccT (Or.inr (Or.inl rfl)) r2 (fun o h => linstT1 h)]

theorem linstSortMaxH {a b c : Level} {out : Expr}
    (h : LInst (.sort (.max (.max (.succ (.param 0)) (.succ (.param 1))) (.succ (.param 2)))) [a,b,c] out) :
    out = .sort (.max (.max (.succ a) (.succ b)) (.succ c)) := by
  cases h with
  | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
  | linst_sort _ v _ _ subst => rw [linstMaxH subst]

theorem linstaOne3 {a b c : Level} {ws : List Level} (h : LInstA [.param 0] [a,b,c] ws) : ws = [a] := by
  generalize e : [Level.param 0] = vs at h
  cases h with
  | linsta_nil => simp at e
  | linsta_snoc p q _ u v pre entry =>
    obtain ⟨rfl,hu⟩ := ReservedListShape.snocInj (show p ++ [u] = [] ++ [Level.param 0] from e.symm)
    subst hu
    rw [NaturalGeneral.linstaNil pre,linstT0 entry]; rfl

theorem linstTriple {a b c : Level} {ws : List Level} (h : LInstA [.param 0,.param 1,.param 2] [a,b,c] ws) :
    ws = [a,b,c] := by
  generalize e : [Level.param 0,Level.param 1,Level.param 2] = vs at h
  cases h with
  | linsta_nil => simp at e
  | linsta_snoc p q _ u v pre entry =>
    obtain ⟨rfl,rfl⟩ := ReservedListShape.snocInj
      (show p ++ [u] = [Level.param 0,Level.param 1] ++ [Level.param 2] from e.symm)
    generalize e2 : [Level.param 0,Level.param 1] = vs2 at pre
    cases pre with
    | linsta_nil => simp at e2
    | linsta_snoc p' q' _ u' v' pre' entry' =>
      obtain ⟨rfl,rfl⟩ := ReservedListShape.snocInj
        (show p' ++ [u'] = [Level.param 0] ++ [Level.param 1] from e2.symm)
      have q1 : q' = [a] := linstaOne3 pre'
      rw [q1,linstT1 entry',linstT2 entry]; rfl

theorem linstConstTriple {c : Nat} {a b d : Level} {out : Expr}
    (h : LInst (.const c [.param 0,.param 1,.param 2]) [a,b,d] out) : out = .const c [a,b,d] := by
  cases h with
  | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
  | linst_const _ _ ws _ _ subst => rw [linstTriple subst]

theorem linstOutParam {op : Nat} {a b c : Level} {out : Expr}
    (h : LInst (.const op [.succ (.succ (.param 2))]) [a,b,c] out) : out = .const op [.succ (.succ c)] := by
  cases h with
  | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
  | linst_const _ _ ws _ _ subst =>
    generalize e : [Level.succ (Level.succ (Level.param 2))] = vs at subst
    cases subst with
    | linsta_nil => simp at e
    | linsta_snoc p q _ u v pre entry =>
      obtain ⟨rfl,rfl⟩ := ReservedListShape.snocInj
        (show p ++ [u] = [] ++ [Level.succ (Level.succ (Level.param 2))] from e.symm)
      rw [NaturalGeneral.linstaNil pre]
      cases entry with
      | linstl_skip _ _ closed => simp [lpb] at closed
      | linstl_succ _ a1 _ c1 =>
        cases c1 with
        | linstl_skip _ _ closed => simp [lpb] at closed
        | linstl_succ _ a2 _ c2 => rw [linstT2 c2]; rfl


/-- `outParam (Type w)`, the third parameter's declared domain; `op` is the index of `outParam`. -/
def hmulOut (op : Nat) : Expr :=
  .app (.const op [.succ (.succ (.param 2))]) (.sort (.succ (.param 2)))

def hmulFormer (op : Nat) : Expr :=
  .pi (.sort (.succ (.param 0))) (.pi (.sort (.succ (.param 1))) (.pi (hmulOut op)
    (.sort (.max (.max (.succ (.param 0)) (.succ (.param 1))) (.succ (.param 2))))))

def hmulCtor (op f : Nat) : Expr :=
  .pi (.sort (.succ (.param 0))) (.pi (.sort (.succ (.param 1))) (.pi (hmulOut op)
    (.pi (.pi (.bvar 2) (.pi (.bvar 2) (.bvar 2)))
      (.app (.app (.app (.const f [.param 0,.param 1,.param 2]) (.bvar 3)) (.bvar 2)) (.bvar 1)))))

theorem linstHmulOut {op : Nat} {a b c : Level} {out : Expr} (h : LInst (hmulOut op) [a,b,c] out) :
    out = .app (.const op [.succ (.succ c)]) (.sort (.succ c)) := by
  cases h with
  | linst_skip _ _ _ params => simp [hmulOut,exprLpb,lpb] at params
  | linst_app _ _ _ _ _ _ u v => rw [linstOutParam u,linstSortS2 v]

theorem linstFieldPi2 {us : List Level} {out : Expr} (h : LInst (.pi (.bvar 2) (.pi (.bvar 2) (.bvar 2))) us out) :
    out = .pi (.bvar 2) (.pi (.bvar 2) (.bvar 2)) := by
  cases h with
  | linst_skip => rfl
  | linst_pi _ _ _ _ _ _ a b =>
    rw [ReservedListShape.linstBvar a]
    cases b with
    | linst_skip => rfl
    | linst_pi _ _ _ _ _ _ a2 b2 => rw [ReservedListShape.linstBvar a2,ReservedListShape.linstBvar b2]

theorem linstHmulFormer {op : Nat} {a b c : Level} {out : Expr} (h : LInst (hmulFormer op) [a,b,c] out) :
    out = .pi (.sort (.succ a)) (.pi (.sort (.succ b)) (.pi (.app (.const op [.succ (.succ c)]) (.sort (.succ c)))
      (.sort (.max (.max (.succ a) (.succ b)) (.succ c))))) := by
  cases h with
  | linst_skip _ _ _ params => simp [hmulFormer,hmulOut,exprLpb,lpb] at params
  | linst_pi _ _ _ _ _ _ x y =>
    rw [linstSortS0 x]
    cases y with
    | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
    | linst_pi _ _ _ _ _ _ x2 y2 =>
      rw [linstSortS1 x2]
      cases y2 with
      | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
      | linst_pi _ _ _ _ _ _ x3 y3 => rw [linstHmulOut x3,linstSortMaxH y3]

theorem linstHmulCtor {op f : Nat} {a b c : Level} {out : Expr} (h : LInst (hmulCtor op f) [a,b,c] out) :
    out = .pi (.sort (.succ a)) (.pi (.sort (.succ b)) (.pi (.app (.const op [.succ (.succ c)]) (.sort (.succ c)))
      (.pi (.pi (.bvar 2) (.pi (.bvar 2) (.bvar 2)))
        (.app (.app (.app (.const f [a,b,c]) (.bvar 3)) (.bvar 2)) (.bvar 1))))) := by
  cases h with
  | linst_skip _ _ _ params => simp [hmulCtor,hmulOut,exprLpb,lpb] at params
  | linst_pi _ _ _ _ _ _ x y =>
    rw [linstSortS0 x]
    cases y with
    | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
    | linst_pi _ _ _ _ _ _ x2 y2 =>
      rw [linstSortS1 x2]
      cases y2 with
      | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
      | linst_pi _ _ _ _ _ _ x3 y3 =>
        rw [linstHmulOut x3]
        cases y3 with
        | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
        | linst_pi _ _ _ _ _ _ x4 y4 =>
          rw [linstFieldPi2 x4]
          cases y4 with
          | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
          | linst_app _ _ _ _ _ _ u v =>
            rw [ReservedListShape.linstBvar v]
            cases u with
            | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
            | linst_app _ _ _ _ _ _ u2 v2 =>
              rw [ReservedListShape.linstBvar v2]
              cases u2 with
              | linst_skip _ _ _ params => simp [exprLpb,lpb] at params
              | linst_app _ _ _ _ _ _ u3 v3 =>
                rw [linstConstTriple u3,ReservedListShape.linstBvar v3]

/-- A saturated wrapper strips to its argument. -/
theorem stripsWrapper {ann : Nat → Option Nat} {op : Nat} {us : List Level} {w : Level} {out : Expr}
    (h : Strips ann (.app (.const op us) (.sort w)) out) (wrapper : ann op = some 1) : out = .sort w := by
  cases h with
  | keep sp unmatched =>
    obtain ⟨args,eq⟩ := ReservedListShape.spineAppConst sp
    subst eq
    subst args
    exact (unmatched _ _ rfl wrapper).elim
  | wrapper sp arity inner =>
    obtain ⟨args,eq⟩ := ReservedListShape.spineAppConst sp
    obtain ⟨rfl,rfl⟩ := Expr.const.inj eq
    obtain ⟨rfl,_⟩ := List.cons.inj args
    exact ReservedListShape.stripsSort inner


open ReservedListShape (noPiRed stripsSort instPlug stripsFvar) in
theorem opensHmulFormer {ann : Nat → Option Nat} {Γ : Context} {op : Nat} {us : List Level}
    {a b c s r : Level} {xs ds : List Expr} {z : Expr}
    (h : Opens ann Γ false 0 (.pi (.sort a) (.pi (.sort b) (.pi (.app (.const op us) (.sort c)) (.sort s))))
      xs ds z)
    (wrapper : ann op = some 1) (reach : Reduces Γ z (.sort r)) :
    ∃ d1 d2 d3, xs = [.fvar d1 (.sort a),.fvar d2 (.sort b),.fvar d3 (.sort c)] ∧
      ds = [.sort a,.sort b,.app (.const op us) (.sort c)] ∧ z = .sort s := by
  have bad : ∀ x y, z = .pi x y → False := fun x y h => by
    rcases reach with h' | h'
    · rw [h] at h'; cases h'
    · rw [h] at h'; exact noPiRed h'
  cases h with
  | nil => exact (bad _ _ rfl).elim
  | pi head stripped _ _ _ _ _ inst tail =>
    rcases head with h | ⟨_,red⟩
    · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
      rw [stripsSort (stripped rfl)] at inst ⊢
      rw [instPlug inst] at tail
      simp only [Core.Families.Example.plug] at tail
      cases tail with
      | nil => exact (bad _ _ rfl).elim
      | pi head2 stripped2 _ _ _ _ _ inst2 tail2 =>
        rcases head2 with h | ⟨_,red⟩
        · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
          rw [stripsSort (stripped2 rfl)] at inst2 ⊢
          rw [instPlug inst2] at tail2
          simp only [Core.Families.Example.plug] at tail2
          cases tail2 with
          | nil => exact (bad _ _ rfl).elim
          | pi head3 stripped3 _ _ _ _ _ inst3 tail3 =>
            rcases head3 with h | ⟨_,red⟩
            · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
              rw [stripsWrapper (stripped3 rfl) wrapper] at inst3 ⊢
              rw [instPlug inst3] at tail3
              obtain ⟨rfl,rfl,rfl⟩ := NaturalGeneral.opensSort tail3
              exact ⟨_,_,_,rfl,rfl,rfl⟩
            · exact (noPiRed red).elim
        · exact (noPiRed red).elim
    · exact (noPiRed red).elim

open ReservedListShape (instPlug stripsFvar) in
theorem opensHmulMk {ann : Nat → Option Nat} {Γ : Context} {op f : Nat} {a b c : Level}
    {xs ds : List Expr} {z : Expr}
    (h : Opens ann Γ true 3 (.pi (.sort (.succ a)) (.pi (.sort (.succ b))
      (.pi (.app (.const op [.succ (.succ c)]) (.sort (.succ c)))
        (.pi (.pi (.bvar 2) (.pi (.bvar 2) (.bvar 2)))
          (.app (.app (.app (.const f [a,b,c]) (.bvar 3)) (.bvar 2)) (.bvar 1)))))) xs ds z)
    (ends : z.isPi = false) :
    ∃ d1 X1 d2 X2 d3 X3 d4,
      xs = [.fvar d1 X1,.fvar d2 X2,.fvar d3 X3,.fvar d4 (.pi (.fvar d1 X1) (.pi (.fvar d2 X2) (.fvar d3 X3)))] ∧
      ds = [.sort (.succ a),.sort (.succ b),.app (.const op [.succ (.succ c)]) (.sort (.succ c)),
        .pi (.fvar d1 X1) (.pi (.fvar d2 X2) (.fvar d3 X3))] ∧
      z = .app (.app (.app (.const f [a,b,c]) (.fvar d1 X1)) (.fvar d2 X2)) (.fvar d3 X3) := by
  cases h with
  | pi head stripped annotation _ _ _ _ inst tail =>
    rcases head with h | ⟨bad,_⟩
    · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
      rw [instPlug inst] at tail
      simp [Core.Families.Example.plug] at tail
      cases tail with
      | pi head2 stripped2 _ _ _ _ _ inst2 tail2 =>
        rcases head2 with h | ⟨bad,_⟩
        · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
          rw [instPlug inst2] at tail2
          simp [Core.Families.Example.plug] at tail2
          cases tail2 with
          | pi head3 stripped3 _ _ _ _ _ inst3 tail3 =>
            rcases head3 with h | ⟨bad,_⟩
            · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
              rw [instPlug inst3] at tail3
              simp [Core.Families.Example.plug] at tail3
              cases tail3 with
              | nil => simp [Expr.isPi] at ends
              | pi head4 stripped4 _ _ _ _ _ inst4 tail4 =>
                rcases head4 with h | ⟨bad,_⟩
                · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
                  rw [stripsPi (stripped4 rfl)] at inst4 ⊢
                  rw [instPlug inst4] at tail4
                  simp [Core.Families.Example.plug] at tail4
                  cases tail4 with
                  | nil => exact ⟨_,_,_,_,_,_,_,rfl,rfl,rfl⟩
                  | pi head5 =>
                    rcases head5 with h | ⟨bad,_⟩
                    · cases h
                    · cases bad
                · cases bad
            · cases bad
        · cases bad
    · cases bad


def hMot (f : Nat) : Expr :=
  .pi (.app (.app (.app (.const f [.param 1,.param 2,.param 3]) (.bvar 2)) (.bvar 1)) (.bvar 0)) (.sort (.param 0))
def hMin (c : Nat) : Expr :=
  .pi (.pi (.bvar 3) (.pi (.bvar 3) (.bvar 3)))
    (.app (.bvar 1) (.app (.app (.app (.app (.const c [.param 1,.param 2,.param 3]) (.bvar 4)) (.bvar 3))
      (.bvar 2)) (.bvar 0)))
def hMaj (f : Nat) : Expr :=
  .app (.app (.app (.const f [.param 1,.param 2,.param 3]) (.bvar 4)) (.bvar 3)) (.bvar 2)

/-- The HMul recursor type at arbitrary indices. The third parameter's domain is the stripped `Type w`. -/
def hmulRecAt (f c : Nat) : Expr :=
  .pi (.sort (.succ (.param 1))) (.pi (.sort (.succ (.param 2))) (.pi (.sort (.succ (.param 3)))
    (.pi (hMot f) (.pi (hMin c) (.pi (hMaj f) (.app (.bvar 2) (.bvar 0)))))))

/-- The HMul.mk equation at arbitrary indices. -/
def hmulRhsAt (f c : Nat) : Expr :=
  .lam (.sort (.succ (.param 1))) (.lam (.sort (.succ (.param 2))) (.lam (.sort (.succ (.param 3)))
    (.lam (hMot f) (.lam (hMin c) (.lam (.pi (.bvar 4) (.pi (.bvar 4) (.bvar 4))) (.app (.bvar 1) (.bvar 0)))))))

def aH (dA : Nat) : Expr := .fvar dA (.sort (.succ (.param 1)))
def bH (dB : Nat) : Expr := .fvar dB (.sort (.succ (.param 2)))
def gH (dG : Nat) : Expr := .fvar dG (.sort (.succ (.param 3)))
def motH (f dA dB dG mD : Nat) : Expr :=
  .fvar mD (.pi (.app (.app (.app (.const f [.param 1,.param 2,.param 3]) (aH dA)) (bH dB)) (gH dG))
    (.sort (.param 0)))
def fldH (dA dB dG hA : Nat) : Expr := .fvar hA (.pi (aH dA) (.pi (bH dB) (gH dG)))
def minTyH (f c dA dB dG mD hA : Nat) : Expr :=
  closePiRaw [fldH dA dB dG hA]
    (.app (motH f dA dB dG mD) (.app (.app (.app (.app (.const c [.param 1,.param 2,.param 3]) (aH dA)) (bH dB))
      (gH dG)) (fldH dA dB dG hA)))
def minH (f c dA dB dG mD nD hA : Nat) : Expr := .fvar nD (minTyH f c dA dB dG mD hA)
def majH (f dA dB dG jD : Nat) : Expr :=
  .fvar jD (.app (.app (.app (.const f [.param 1,.param 2,.param 3]) (aH dA)) (bH dB)) (gH dG))

theorem hmulRecClose (f c dA dB dG mD nD jD hA : Nat)
    (h1 : dA < dB) (h2 : dB < dG) (h3 : dG < mD) (h4 : mD < nD) (h5 : nD < jD) (h6 : nD < hA) :
    closePiRaw [aH dA,bH dB,gH dG,motH f dA dB dG mD,minH f c dA dB dG mD nD hA,majH f dA dB dG jD]
      (.app (motH f dA dB dG mD) (majH f dA dB dG jD)) = hmulRecAt f c := by
  have e1 : dA ≠ dB := by omega
  have e2 : dA ≠ dG := by omega
  have e3 : dA ≠ mD := by omega
  have e4 : dA ≠ nD := by omega
  have e5 : dA ≠ jD := by omega
  have e6 : dB ≠ dG := by omega
  have e7 : dB ≠ mD := by omega
  have e8 : dB ≠ nD := by omega
  have e9 : dB ≠ jD := by omega
  have e10 : dG ≠ mD := by omega
  have e11 : dG ≠ nD := by omega
  have e12 : dG ≠ jD := by omega
  have e13 : mD ≠ nD := by omega
  have e14 : mD ≠ jD := by omega
  have e15 : nD ≠ jD := by omega
  have e16 : dA ≠ hA := by omega
  have e17 : dB ≠ hA := by omega
  have e18 : dG ≠ hA := by omega
  have e19 : mD ≠ hA := by omega
  simp [closePiRaw,abstractLocal,aH,bH,gH,motH,minH,minTyH,fldH,majH,apps,hmulRecAt,hMot,hMin,hMaj,
    e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,
    Ne.symm e1,Ne.symm e2,Ne.symm e3,Ne.symm e4,Ne.symm e5,Ne.symm e6,Ne.symm e7,Ne.symm e8,Ne.symm e9,
    Ne.symm e10,Ne.symm e11,Ne.symm e12,Ne.symm e13,Ne.symm e14,Ne.symm e15,Ne.symm e16,Ne.symm e17,
    Ne.symm e18,Ne.symm e19]

theorem hmulRhsClose (f c dA dB dG mD nD hA : Nat)
    (h1 : dA < dB) (h2 : dB < dG) (h3 : dG < mD) (h4 : mD < nD) (h6 : nD < hA) :
    closeLamRaw [aH dA,bH dB,gH dG,motH f dA dB dG mD,minH f c dA dB dG mD nD hA,fldH dA dB dG hA]
      (.app (minH f c dA dB dG mD nD hA) (fldH dA dB dG hA)) = hmulRhsAt f c := by
  have e1 : dA ≠ dB := by omega
  have e2 : dA ≠ dG := by omega
  have e3 : dA ≠ mD := by omega
  have e4 : dA ≠ nD := by omega
  have e6 : dB ≠ dG := by omega
  have e7 : dB ≠ mD := by omega
  have e8 : dB ≠ nD := by omega
  have e10 : dG ≠ mD := by omega
  have e11 : dG ≠ nD := by omega
  have e13 : mD ≠ nD := by omega
  have e16 : dA ≠ hA := by omega
  have e17 : dB ≠ hA := by omega
  have e18 : dG ≠ hA := by omega
  have e19 : mD ≠ hA := by omega
  have e20 : nD ≠ hA := by omega
  simp [closeLamRaw,closePiRaw,abstractLocal,aH,bH,gH,motH,minH,minTyH,fldH,apps,hmulRhsAt,hMot,hMin,
    e1,e2,e3,e4,e6,e7,e8,e10,e11,e13,e16,e17,e18,e19,e20,
    Ne.symm e1,Ne.symm e2,Ne.symm e3,Ne.symm e4,Ne.symm e6,Ne.symm e7,Ne.symm e8,Ne.symm e10,Ne.symm e11,
    Ne.symm e13,Ne.symm e16,Ne.symm e17,Ne.symm e18,Ne.symm e19,Ne.symm e20]


theorem hmulShape {roles : Roles} {ann : Nat → Option Nat} {before : Context} {b : Block} {m : Member}
    {c : Constructor} {op : Nat}
    (family : IndexedMember roles ann before b m) (ctors : m.ctors = [c])
    (hu : b.numUniverses = 3) (hp : b.numParams = 3) (wrapper : ann op = some 1)
    (former : m.former.type = hmulFormer op) (ctorType : c.type = hmulCtor op m.former.index) :
    b.large = true ∧ m.numIndices = 0 ∧ m.isK = false ∧ c.numFields = 1 ∧
      m.recursor.type = hmulRecAt m.former.index c.index ∧ c.rhs = hmulRhsAt m.former.index c.index := by
  obtain ⟨result,l,ps,is,pds,ids,minors,motiveDepth,majorDepth,shifted,terminal,motiveType,erasure,
    opening,elim,nm,ne,constructors,rec⟩ := family.shape
  have uni : universes b.numUniverses b.large.toNat =
      [.param b.large.toNat,.param (b.large.toNat+1),.param (b.large.toNat+2)] := by
    rw [hu]; rfl
  have shift := opening.shift
  rw [former,uni] at shift
  have tele := opening.telescope
  rw [linstHmulFormer shift] at tele
  obtain ⟨dA,dB,dG,hxs,_,hterm⟩ := opensHmulFormer tele wrapper opening.resultSort
  have indices : is = [] := by
    have len := congrArg List.length hxs
    simp only [List.length_append,opening.paramCount,hp] at len
    exact List.eq_nil_of_length_eq_zero (by simpa using len)
  subst indices
  have resultEq : result = .max (.max (.succ (.param b.large.toNat)) (.succ (.param (b.large.toNat+1))))
      (.succ (.param (b.large.toNat+2))) := by
    have r := opening.resultSort
    rw [hterm] at r
    rcases r with r | r
    · exact (Expr.sort.inj r).symm
    · exact (Core.Examples.Inversion.noSort r).elim
  have large : b.large = true := by
    rw [elim.large]
    have pos : positive l = true := positiveOfValue (resultEq ▸ opening.sameLevel) (by simp [value])
    simp [pos]
  have k : b.large.toNat = 1 := by simp [large]
  have hps : ps = [.fvar dA (.sort (.succ (.param 1))),.fvar dB (.sort (.succ (.param 2))),
      .fvar dG (.sort (.succ (.param 3)))] := by
    rw [k] at hxs
    simpa using hxs
  subst hps
  have uni1 : universes b.numUniverses b.large.toNat = [.param 1,.param 2,.param 3] := by rw [uni,k]
  simp only [uni1] at rec constructors
  have numIdx : m.numIndices = 0 := by simpa using opening.indexCount.symm
  have motEq : motiveType = .pi (.app (.app (.app (.const m.former.index [.param 1,.param 2,.param 3])
      (.fvar dA (.sort (.succ (.param 1))))) (.fvar dB (.sort (.succ (.param 2)))))
      (.fvar dG (.sort (.succ (.param 3))))) (.sort (.param 0)) := by
    have h := NaturalGeneral.ClosePi.raw rec.motiveShape
    simpa [closePiRaw,apps,uni1,large] using h
  subst motEq
  have one : m.ctors.length = 1 := by rw [ctors]; rfl
  obtain ⟨x,rfl⟩ : ∃ a, minors = [a] := List.length_eq_one_iff.mp (nm.trans one)
  obtain ⟨e,rfl⟩ : ∃ a, erasure = [a] := List.length_eq_one_iff.mp (ne.trans one)
  have cert := constructors 0 c x e (by simp [ctors]) rfl rfl
  obtain ⟨_,shC,fieldsC,pdsC,domsC,riC,minorDepth,minorType,sortsC,openC,fsorts,minorC,_⟩ := cert
  have shiftC := openC.shift
  rw [ctorType,uni1] at shiftC
  have teleC := openC.telescope
  rw [linstHmulCtor shiftC] at teleC
  obtain ⟨d1,X1,d2,X2,d3,X3,d4,hxsC,hdsC,hzC⟩ := opensHmulMk teleC (appsNotPi rfl _)
  simp only [List.cons_append,List.nil_append,List.cons.injEq,Expr.fvar.injEq] at hxsC
  obtain ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,hf⟩ := hxsC
  subst hf
  have numFields : c.numFields = 1 := by simpa using openC.fieldCount.symm
  have riCeq : riC = [] := List.eq_nil_of_length_eq_zero (openC.indexCount.trans numIdx)
  subst riCeq
  have isK : m.isK = false := by
    rw [elim.isK]; simp [ctors,numFields]
  have mnTypeEq := NaturalGeneral.ClosePi.raw minorC.typeShape
  have rhsRaw := NaturalGeneral.CloseLam.raw minorC.equationBody
  have mEq := minorC.localExpr
  subst mEq
  simp only [uni1] at mnTypeEq
  have mnTypeEq' : minorType = minTyH m.former.index c.index dA dB dG motiveDepth d4 := by
    rw [mnTypeEq]; rfl
  subst mnTypeEq'
  have order : LocalsAfter [aH dA,bH dB,gH dG,motH m.former.index dA dB dG motiveDepth,
      minH m.former.index c.index dA dB dG motiveDepth minorDepth d4,
      majH m.former.index dA dB dG majorDepth] 0 := rec.localOrder
  obtain ⟨_,_,e1,o1,_,order⟩ := NaturalGeneral.LocalsAfter.snoc (p := [aH dA,bH dB,gH dG,
      motH m.former.index dA dB dG motiveDepth,
      minH m.former.index c.index dA dB dG motiveDepth minorDepth d4]) order
  obtain ⟨_,_,e2,o2,_,order⟩ := NaturalGeneral.LocalsAfter.snoc (p := [aH dA,bH dB,gH dG,
      motH m.former.index dA dB dG motiveDepth]) order
  obtain ⟨_,_,e3,o3,_,order⟩ := NaturalGeneral.LocalsAfter.snoc (p := [aH dA,bH dB,gH dG]) order
  obtain ⟨_,_,e4,o4,_,order⟩ := NaturalGeneral.LocalsAfter.snoc (p := [aH dA,bH dB]) order
  obtain ⟨_,_,e5,o5,_,order⟩ := NaturalGeneral.LocalsAfter.snoc (p := [aH dA]) order
  have fieldOrder : LocalsAfter [fldH dA dB dG d4]
      (arrayFvb [aH dA,bH dB,gH dG,motH m.former.index dA dB dG motiveDepth,
        minH m.former.index c.index dA dB dG motiveDepth minorDepth d4]) := openC.fieldOrder
  obtain ⟨_,_,e6,o6,l6,_⟩ := NaturalGeneral.LocalsAfter.snoc (p := []) fieldOrder
  cases e1; cases e2; cases e3; cases e4; cases e5; cases e6
  simp only [arrayFvb,Expr.fvb,List.foldr_cons,List.foldr_nil,aH,bH,gH,motH,minH,majH,fldH]
    at o1 o2 o3 o4 o5 o6 l6
  have h1 : dA < dB := by omega
  have h2 : dB < dG := by omega
  have h3 : dG < motiveDepth := by omega
  have h4 : motiveDepth < minorDepth := by omega
  have h5 : minorDepth < majorDepth := by omega
  have h6 : minorDepth < d4 := by omega
  refine ⟨large,numIdx,isK,numFields,?_,?_⟩
  · have raw := NaturalGeneral.ClosePi.raw rec.typeShape
    rw [raw]
    exact hmulRecClose _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6
  · rw [rhsRaw]
    exact hmulRhsClose _ _ _ _ _ _ _ _ h1 h2 h3 h4 h6


theorem hmulFlag {roles : Roles} {ann : Nat → Option Nat} {before : Context} {b : Block} {m : Member}
    {c : Constructor} {op : Nat}
    (family : RecursiveMember roles ann before b m) (ctors : m.ctors = [c])
    (hu : b.numUniverses = 3) (hp : b.numParams = 3) (wrapper : ann op = some 1)
    (former : m.former.type = hmulFormer op) (ctorType : c.type = hmulCtor op m.former.index) :
    b.recursive = false := by
  obtain ⟨result,l,ps,is,pds,ids,minors,motiveDepth,majorDepth,shifted,terminal,motiveType,erasure,recursion,
    opening,elim,nm,ne,nr,hrec,constructors,rec⟩ := family.shape
  have uni : universes b.numUniverses b.large.toNat =
      [.param b.large.toNat,.param (b.large.toNat+1),.param (b.large.toNat+2)] := by
    rw [hu]; rfl
  have shift := opening.shift
  rw [former,uni] at shift
  have tele := opening.telescope
  rw [linstHmulFormer shift] at tele
  obtain ⟨dA,dB,dG,hxs,_,hterm⟩ := opensHmulFormer tele wrapper opening.resultSort
  have indices : is = [] := by
    have len := congrArg List.length hxs
    simp only [List.length_append,opening.paramCount,hp] at len
    exact List.eq_nil_of_length_eq_zero (by simpa using len)
  subst indices
  have hps : ps = [.fvar dA (.sort (.succ (.param b.large.toNat))),
      .fvar dB (.sort (.succ (.param (b.large.toNat+1)))),.fvar dG (.sort (.succ (.param (b.large.toNat+2))))] := by
    simpa using hxs
  subst hps
  have one : m.ctors.length = 1 := by rw [ctors]; rfl
  obtain ⟨x,rfl⟩ : ∃ a, minors = [a] := List.length_eq_one_iff.mp (nm.trans one)
  obtain ⟨e,rfl⟩ : ∃ a, erasure = [a] := List.length_eq_one_iff.mp (ne.trans one)
  obtain ⟨r,rfl⟩ : ∃ a, recursion = [a] := List.length_eq_one_iff.mp (nr.trans one)
  have cert := constructors 0 c x e r (by simp [ctors]) rfl rfl rfl
  obtain ⟨_,shC,fieldsC,pdsC,domsC,riC,hypsC,callsC,walkedC,rfC,minorDepth,minorType,sortsC,openC,_,fieldsRC,_,_⟩ := cert
  have shiftC := openC.shift
  rw [ctorType,uni] at shiftC
  have teleC := openC.telescope
  rw [linstHmulCtor shiftC] at teleC
  obtain ⟨d1,X1,d2,X2,d3,X3,d4,hxsC,hdsC,_⟩ := opensHmulMk teleC (appsNotPi rfl _)
  have len3 : pdsC.length = 3 := openC.paramCount
  obtain ⟨p1,p2,p3,rfl⟩ : ∃ p1 p2 p3, pdsC = [p1,p2,p3] := by
    match pdsC, len3 with
    | [a,b,c], _ => exact ⟨a,b,c,rfl⟩
  simp only [List.cons_append,List.nil_append,List.cons.injEq] at hdsC
  obtain ⟨_,_,_,hd⟩ := hdsC
  subst hd
  have flag := recFieldsFlagPi fieldsRC (by
    intro d hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
    subst hd
    simp [FvarPi])
  rw [hrec]
  simp [flag]

/-- The HMul block admitted by any family arm is nonrecursive. -/
theorem hmulNonrecursive {roles : Roles} {ann : Nat → Option Nat} {before after : Context} {b : Block}
    {m : Member} {c : Constructor} {op : Nat}
    (step : FamilyStep roles ann before b after) (one : b.members = [m])
    (ctors : m.ctors = [c]) (hu : b.numUniverses = 3) (hp : b.numParams = 3) (wrapper : ann op = some 1)
    (former : m.former.type = hmulFormer op) (ctorType : c.type = hmulCtor op m.former.index) :
    b.recursive = false := by
  cases step with
  | nonrecursive m' family => exact family.nonrecursive
  | empty m' family => exact family.nonrecursive
  | direct m' family => exact family.nonrecursive
  | recursive m' family =>
    obtain rfl : m' = m := List.singleton_inj.mp (family.single.symm.trans one)
    exact hmulFlag family ctors hu hp wrapper former ctorType
  | directRecursive m' family =>
    have := family.noParams
    rw [hp] at this
    exact absurd this (by decide)
  | «mutual» _ family =>
    have := family.several
    rw [one] at this
    simp at this

/-- The HMul block admitted by any family arm. -/
theorem hmulOfStep {roles : Roles} {ann : Nat → Option Nat} {before after : Context} {b : Block}
    {m : Member} {c : Constructor} {op : Nat}
    (step : FamilyStep roles ann before b after) (one : b.members = [m]) (plain : b.recursive = false)
    (ctors : m.ctors = [c]) (hu : b.numUniverses = 3) (hp : b.numParams = 3) (wrapper : ann op = some 1)
    (former : m.former.type = hmulFormer op) (ctorType : c.type = hmulCtor op m.former.index) :
    m.recursor.name = .str m.former.name "rec" ∧
      b.large = true ∧ m.numIndices = 0 ∧ m.isK = false ∧ c.numFields = 1 ∧
      m.recursor.type = hmulRecAt m.former.index c.index ∧ c.rhs = hmulRhsAt m.former.index c.index := by
  cases step with
  | nonrecursive m' family _ _ recName _ _ =>
    obtain rfl : m' = m := List.singleton_inj.mp (family.single.symm.trans one)
    exact ⟨recName,hmulShape family ctors hu hp wrapper former ctorType⟩
  | recursive m' family => exact Bool.noConfusion (family.recursive.symm.trans plain)
  | directRecursive m' family => exact Bool.noConfusion (family.recursive.symm.trans plain)
  | «mutual» _ family =>
    have := family.several
    rw [one] at this
    simp at this
  | empty m' family =>
    obtain rfl : m' = m := List.singleton_inj.mp (family.single.symm.trans one)
    have := family.noConstructors
    rw [ctors] at this
    cases this
  | direct m' family =>
    have := family.noParams
    rw [hp] at this
    exact absurd this (by decide)

end VLean.TermAdmission.StructuralShape
