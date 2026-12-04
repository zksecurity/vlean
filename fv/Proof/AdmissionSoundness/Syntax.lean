import Proof.AdmissionSoundness.Formation

set_option autoImplicit false

namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules

private theorem levelsDefined (names : Names) (ps : List ConLeche.Name) (u : Level) (h : lpb u ≤ ps.length) :
    (level (declarationNames names ps) u).allParamsDefined ps = true := by
  induction u <;> simp_all [level, lpb, ConLeche.Level.allParamsDefined, Nat.max_le]
  case param i =>
    have hi : i < ps.length := by omega
    simp [declarationNames, List.getElem?_eq_getElem hi]

private theorem templateLevels (names : Names) (ps : List ConLeche.Name) (e : Expr) (h : exprLpb e ≤ ps.length) :
    (term (declarationNames names ps) id e).allLevelParamsDefined ps = true := by
  induction e <;> simp_all [term, exprLpb, ConLeche.Expr.allLevelParamsDefined, Nat.max_le, levelsDefined]
  case const c us =>
    intro u hu
    apply levelsDefined
    induction us with
    | nil => cases hu
    | cons x xs ih =>
      change max (lpb x) _ ≤ _ at h
      rcases List.mem_cons.mp hu with rfl | mem
      · exact (Nat.max_le.mp h).1
      · exact ih ((Nat.max_le.mp h).2) mem

structure SyntaxAt (s : Store) (i e : Cell) (prior : List Cell) : Prop where
  fv : (s.term e).fvb = 0
  lb : (s.term e).lbr = 0
  noFvar : (template s i e).hasFvar = false
  bound : (template s i e).looseBVarsBounded 0 = true
  levels : (template s i e).allLevelParamsDefined (formals s i) = true
  resolves : (template s i e).constsResolve (target s prior) = true

theorem namedTemplateBounds {s : Store} {j : Inputs s} {reserved : ConLeche.Name → Option Value} {b : StoreBuses}
    {i e : Cell} (valid : s.Valid j reserved b) (hi : s.stored .slot i)
    (sel : e = (s.slot i).ty ∨ (s.slot i).hasValue = 1 ∧ e = (s.slot i).value)
    (names : Names) (ps : List ConLeche.Name) (arity : ps.length = (s.slot i).u.val)
    : (s.term e).fvb = 0 ∧ (s.term e).lbr = 0 ∧ (term (declarationNames names ps) id (s.term e)).hasFvar = false ∧
      (term (declarationNames names ps) id (s.term e)).looseBVarsBounded 0 = true ∧
      (term (declarationNames names ps) id (s.term e)).allLevelParamsDefined ps = true := by
  have slot := valid.slots i hi
  have hc : s.closedDeclaration e (s.slot i).u := by
    rcases sel with rfl | ⟨hb,rfl⟩
    · exact slot.2.2.2.2.2.1
    · exact (slot.2.2.2.2.2.2.2.1 hb).1
  obtain ⟨stored,lb,fv,lp⟩ := hc
  obtain ⟨_,lb',fv',lp',_,_,range⟩ := valid.expressions e stored
  have hfv : (s.term e).fvb = 0 := fv'.symm.trans (congrArg Fin.val fv)
  have hlb : (s.term e).lbr = 0 := lb'.symm.trans (congrArg Fin.val lb)
  refine ⟨hfv, hlb, ?_, ?_, ?_⟩
  · have aux (n : Names) (t : Expr) (hf : t.fvb = 0) : (term n id t).hasFvar = false := by
      induction t <;> simp_all [Expr.fvb, term, ConLeche.Expr.hasFvar]
    exact aux _ _ hfv
  · exact ConLeche.Expr.looseBVarsBounded_iff.mpr (by rw [boundedTerm, hlb]; exact Nat.le_refl _)
  · apply templateLevels
    rw [arity, ← lp']
    have ur := slot.2.2.1
    simp only [Le28,Ranged,Fin.val_sub] at lp range ur
    omega

theorem templateBounds {s : Store} {j : Inputs s} {reserved : ConLeche.Name → Option Value} {b : StoreBuses}
    {i e : Cell} (valid : s.Valid j reserved b) (hi : s.stored .slot i)
    (sel : e = (s.slot i).ty ∨ (s.slot i).hasValue = 1 ∧ e = (s.slot i).value)
    : (s.term e).fvb = 0 ∧ (s.term e).lbr = 0 ∧ (template s i e).hasFvar = false ∧
      (template s i e).looseBVarsBounded 0 = true ∧
      (template s i e).allLevelParamsDefined (formals s i) = true :=
  namedTemplateBounds valid hi sel slotNames (formals s i) (formalLength s i)

theorem syntaxAt {s : Store} {j : Inputs s} {reserved : ConLeche.Name → Option Value} {b : StoreBuses}
    {i e : Cell} {prior : List Cell} (valid : s.Valid j reserved b) (hi : s.stored .slot i)
    (sel : e = (s.slot i).ty ∨ (s.slot i).hasValue = 1 ∧ e = (s.slot i).value)
    (res : (template s i e).constsResolve (target s prior) = true) : SyntaxAt s i e prior := by
  obtain ⟨fv,lb,noFvar,bound,levels⟩ := templateBounds valid hi sel
  exact ⟨fv,lb,noFvar,bound,levels,res⟩

end VLean.AdmissionSoundness
