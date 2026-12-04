import Proof.AdmissionSoundness.CheckedReferences
import Proof.AdmissionSoundness.Install

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.AdmissionRules VLean.Core VLean.CoreSoundness
open ConLeche.Model ConLeche.SetTheory ConLeche.Sem

def pointRecordAt (s : Store) (n : Names) (i : Cell) : ConLeche.ConstantInfo :=
  let slot := s.slot i
  let translate := fun e => term (declarationNames n (formals s i)) id (s.term e)
  let cv : ConLeche.ConstantVal := ⟨n.constant i.val, formals s i, translate slot.ty⟩
  if slot.kind = 1 then .defnInfo cv (translate slot.value) .abbrev
  else if slot.kind = 2 then .thmInfo cv else .axiomInfo cv

theorem pointRecordAt_val (s : Store) (n : Names) (i : Cell) :
    (pointRecordAt s n i).toConstantVal = ⟨n.constant i.val,formals s i,
      term (declarationNames n (formals s i)) id (s.term (s.slot i).ty)⟩ := by
  simp only [pointRecordAt]
  repeat' split
  all_goals rfl

theorem pointRecordAt_original (s : Store) (i : Cell) : pointRecordAt s slotNames i = record s i := rfl

-- Install an ordinary declaration in any modeled prefix. Constants in its
-- type and body may resolve to previously installed inductives or quotients.
theorem installAddressedPoint {V : Type _} [ConLeche.SetTheory V]
    {s : Store} {j : Inputs s} {reserved buses} (valid : s.Valid j reserved buses)
    {i : Cell} (stored : s.stored .slot i) (has : (s.slot i).kind ≠ 0 → (s.slot i).hasValue = 1)
    {src : Environment} {ds : RecursorRows.Declarations} (n : Names)
    (code : Nat) (numeric : n.constant i.val = .num .anonymous code)
    {E : ConLeche.Env} (m : EnvModel V E)
    (ag : CoreSoundness.Recursive.Agreements src ds (declarationNames n (formals s i)) E)
    (typed : Typing src ds (s.term (s.slot i).ty) (s.term (s.slot i).value) ((s.slot i).kind ≠ 0))
    (freshName : E.find? (n.constant i.val) = none) (off : OffBase E m.M) (cover : LfpCover m [])
    (real : List Nat → V)
    (inhabits : (s.slot i).kind = 0 → ∀ vs, vs.length = (formals s i).length →
      real vs ∈ˢ evalS m.M (ConLeche.Level.assign (formals s i) vs)
        (term (declarationNames n (formals s i)) id (s.term (s.slot i).ty))) :
    let E' := E.consC (pointRecordAt s n i)
    ∃ m' : EnvModel V E', AgreeOn E m.M m'.M ∧ OffBase E' m'.M ∧ LfpCover m' [] ∧
      m'.lfpBlocks = m.lfpBlocks ∧ ∀ vs, m'.M (n.constant i.val) vs =
        if (s.slot i).kind = 0 then real vs else
          evalS m'.M (ConLeche.Level.assign (formals s i) vs)
            (term (declarationNames n (formals s i)) id (s.term (s.slot i).value)) := by
  let slot := s.slot i
  let c := pointRecordAt s n i
  let translate := fun e => term (declarationNames n (formals s i)) id (s.term e)
  have cname : c.name = n.constant i.val := congrArg ConLeche.ConstantVal.name (pointRecordAt_val s n i)
  have fresh : E.find? c.name = none := cname ▸ freshName
  have bounds e (sel : e = slot.ty ∨ slot.hasValue = 1 ∧ e = slot.value) :=
    namedTemplateBounds valid stored sel n _ (formalLength s i)
  obtain ⟨fv,lb,noVar,bounded,defined⟩ := bounds slot.ty (Or.inl rfl)
  have bodyBounds (h : slot.kind ≠ 0) := bounds slot.value (.inr ⟨has h,rfl⟩)
  have res : (translate slot.ty).constsResolve E = true :=
    closedCheckResolves m ag.environment typed.formation.choose_spec.choose_spec.1 fv
  have bodyRes (h : slot.kind ≠ 0) : (translate slot.value).constsResolve E = true :=
    closedCheckResolves m ag.environment (typed.body h).choose_spec.1 (bodyBounds h).1
  have sem := pointSemantics m ag typed fv lb (fun h => ⟨(bodyBounds h).1,(bodyBounds h).2.1⟩)
  let L : List Nat → V := fun vs => if slot.kind = 0 then real vs else
    valueLeaf m.M (formals s i) (translate slot.value) vs
  have agree := agreeOn_MWith (M := m.M) L fresh
  have form : ConstTy (MWith m.M c.name L) c := by
    apply constTyS_of_rows m fresh
    · rw [pointRecordAt_val]; exact res
    · rw [pointRecordAt_val]
      intro vs hl
      refine ⟨(sem _).1,?_⟩
      by_cases h : slot.kind = 0
      · simp only [L,h,↓reduceIte]; exact inhabits h vs hl
      · simp only [L,h,↓reduceIte]; exact ((sem _).2 h).2
  have defn : Defn (MWith m.M c.name L) c := by
    intro cv value hint eq vs
    by_cases h : slot.kind = 1
    · have h' : slot.kind ≠ 0 := by rw [h]; decide
      have cfg : c = .defnInfo ⟨n.constant i.val,formals s i,translate slot.ty⟩ (translate slot.value) .abbrev :=
        ite_eq_left h
      rw [cfg] at eq
      cases eq
      rw [← cname,MWith_self]
      exact ⟨(ite_eq_right h').trans (eval_congr_M agree _ (bodyRes h')),
        (WD_congr_M agree _ (bodyRes h')).mp (((sem _).2 h').1)⟩
    · simp only [c,pointRecordAt,show (s.slot i).kind ≠ 1 from h,↓reduceIte] at eq
      split at eq <;> contradiction
  have nr : ∀ a b d e f, c ≠ .recInfo a b d e f := by
    intros; simp only [c,pointRecordAt]; repeat' split <;> simp
  have nc : ∀ a b d e, c ≠ .ctorInfo a b d e := by
    intros; simp only [c,pointRecordAt]; repeat' split <;> simp
  have ni : ∀ a b, c ≠ .indInfo a b := by
    intros; simp only [c,pointRecordAt]; repeat' split <;> simp
  have wf : ConLeche.EnvWF (E.consC c) := by
    apply ConLeche.EnvWF.cons (ConLeche.litShapeOk_of_not_lit (by rw [cname,numeric]; rfl)) m.wf _
      (.of_not_ind ni) (.of_not_ctor nc) (.of_not_rec nr)
    unfold ConLeche.ConstWF
    rw [pointRecordAt_val]
    refine ⟨noVar,defined,ConLeche.Expr.constsResolve_mono res,bounded,?_,fun a b d e f h => (nr a b d e f h).elim⟩
    intro cv value hint he
    simp only [c,pointRecordAt] at he
    split at he
    · next hd =>
      cases he
      have h : slot.kind ≠ 0 := by change (s.slot i).kind ≠ 0; rw [hd]; decide
      obtain ⟨_,_,noV,bd,lev⟩ := bodyBounds h
      exact ⟨noV,lev,ConLeche.Expr.constsResolve_mono (bodyRes h),bd⟩
    · split at he <;> contradiction
  obtain ⟨m',hM,hB⟩ := harvestCons m L fresh wf (by rw [cname,numeric]; rfl) nr nc form defn
    (reduceOpsS_cons_fresh m.laws.reduce_ops fresh agree (Or.inr (by rw [cname,numeric]; exact of_decide_eq_false rfl)))
    (ownedLawsS_fresh m fresh wf (by rw [cname,numeric]; exact of_decide_eq_false rfl)
      (by rw [cname,numeric]; exact of_decide_eq_false rfl) nr) (consTransport.lfp m fresh wf agree)
  refine ⟨m',by rw [hM]; exact agree,by rw [hM]; exact offBase_MWith off L,cover.consValue fresh hB ni nc,hB,?_⟩
  intro vs
  rw [hM,← cname,MWith_self]
  by_cases h : slot.kind = 0
  · exact (ite_eq_left h).trans (ite_eq_left h).symm
  · exact (ite_eq_right h).trans ((eval_congr_M agree _ (bodyRes h)).trans (ite_eq_right h).symm)

theorem installMixedPoint {V : Type _} [ConLeche.SetTheory V]
    {s : Store} {j : Inputs s} {reserved buses} (valid : s.Valid j reserved buses)
    {i : Cell} (stored : s.stored .slot i) (has : (s.slot i).kind ≠ 0 → (s.slot i).hasValue = 1)
    {src : Environment} {ds : RecursorRows.Declarations} (n : Names)
    (numeric : n.constant i.val = .num .anonymous i.val)
    {E : ConLeche.Env} (m : EnvModel V E)
    (ag : CoreSoundness.Recursive.Agreements src ds (declarationNames n (formals s i)) E)
    (typed : Typing src ds (s.term (s.slot i).ty) (s.term (s.slot i).value) ((s.slot i).kind ≠ 0))
    (freshName : E.find? (n.constant i.val) = none) (off : OffBase E m.M) (cover : LfpCover m [])
    (real : List Nat → V)
    (inhabits : (s.slot i).kind = 0 → ∀ vs, vs.length = (formals s i).length →
      real vs ∈ˢ evalS m.M (ConLeche.Level.assign (formals s i) vs)
        (term (declarationNames n (formals s i)) id (s.term (s.slot i).ty))) :
    let E' := E.consC (pointRecordAt s n i)
    ∃ m' : EnvModel V E', AgreeOn E m.M m'.M ∧ OffBase E' m'.M ∧ LfpCover m' [] ∧
      m'.lfpBlocks = m.lfpBlocks ∧ ∀ vs, m'.M (n.constant i.val) vs =
        if (s.slot i).kind = 0 then real vs else
          evalS m'.M (ConLeche.Level.assign (formals s i) vs)
            (term (declarationNames n (formals s i)) id (s.term (s.slot i).value)) :=
  installAddressedPoint valid stored has n i.val numeric m ag typed freshName off cover real inhabits

end VLean.AdmissionSoundness
