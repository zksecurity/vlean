import Proof.CoreSoundness.LocalBase

/-
Agreement of two environments on a set of retained slots. The target may assign any
kind, primitive class, eliminator flag, universe count or address to other slots.
-/
set_option autoImplicit false
namespace VLean.K.History.Locality
open VLean.Core
open VLean.Core.Recursive (Fact)
open VLean.CoreSoundness.Locality (Kept Subjects Output source tables spineKept)

structure Agreement (s : Environment) (ds : RecursorRows.Declarations)
    (t : Environment) (dt : RecursorRows.Declarations) (keep : Nat → Prop) : Prop where
  -- Total observations agree on retained slots.
  kind : ∀ c, keep c → t.kind c = s.kind c
  natOpClass : ∀ c, keep c → t.natOpClass c = s.natOpClass c
  eliminator : ∀ c, keep c → t.eliminator c = s.eliminator c
  eagerReduce : ∀ c, keep c → t.eagerReduce c = s.eagerReduce c
  natAddress : ∀ c, keep c → t.natAddress c = s.natAddress c
  natCtorAddress : ∀ c, keep c → t.natCtorAddress c = s.natCtorAddress c
  boolCtorAddress : ∀ c, keep c → t.boolCtorAddress c = s.boolCtorAddress c
  stringAddress : ∀ c, keep c → t.stringAddress c = s.stringAddress c
  quotAddress : ∀ c, keep c → t.quotAddress c = s.quotAddress c
  slotType : ∀ c, keep c → t.slotType c = s.slotType c
  slotPrivate : ∀ c, keep c → t.slotPrivate c = s.slotPrivate c
  universeCount : ∀ c, keep c → dt.universeCount c = ds.universeCount c
  isInd : ∀ c, keep c → dt.isInd c = ds.isInd c
  -- Expression privacy agrees on expressions whose constants are all retained.
  exprPrivate : ∀ e, Kept keep e → dt.exprPrivate e = ds.exprPrivate e
  -- The target has the source publications whose slots are all retained.
  constType : ∀ c n e p, keep c → s.constType c n e p → t.constType c n e p
  constValue : ∀ c e p, keep c → s.constValue c e p → t.constValue c e p
  recData : ∀ c np ni p, keep c → s.recData c np ni p → t.recData c np ni p
  ctorOf : ∀ k c j, keep k → keep c → ds.ctorOf k c j → dt.ctorOf k c j
  indData : ∀ c np ni nc rf, keep c → ds.indData c np ni nc rf → dt.indData c np ni nc rf
  ctorData : ∀ k np nf q, keep k → ds.ctorData k np nf q → dt.ctorData k np nf q
  recK : ∀ r n p, keep r → ds.recK r n p → dt.recK r n p
  recItem : ∀ r j nf k body, keep r → keep k → ds.recItem r j nf k body → dt.recItem r j nf k body

-- Every premise of a sliced row has retained subjects and a retained output.
abbrev Retained (keep : Nat → Prop) (P : Fact → Prop) := ∀ f, P f → Subjects keep f ∧ Output keep f

variable {s t : Environment} {ds dt : RecursorRows.Declarations} {K : Nat → Prop} {P : Fact → Prop}

theorem Agreement.isDefOrThm (ag : Agreement s ds t dt K) {c : Nat} (k : K c) :
    t.isDefOrThm c = s.isDefOrThm c := by simp only [Environment.isDefOrThm,ag.kind c k]

theorem Agreement.shape (ag : Agreement s ds t dt K) {e : Expr} (k : Kept K e)
    (h : Shape (source s K) e) : Shape t e := by
  cases h with
  | shape_const c us args spine elim binary unary =>
    have kc : K c := (spineKept spine k).1
    refine .shape_const _ c us args spine ((ag.eliminator c kc).trans elim) ?_ ?_
    · rw [ag.natOpClass c kc]; exact binary
    · rw [ag.natOpClass c kc]; exact unary
  | shape_other head args spine allowed => exact .shape_other _ head args spine allowed

theorem Agreement.primitiveClass (ag : Agreement s ds t dt K) {e : Expr} (k : Kept K e) :
    primitiveClass t e = primitiveClass (source s K) e := by
  unfold VLean.primitiveClass
  split
  · rw [ag.natOpClass _ k.1.1]; rfl
  · rw [ag.natOpClass _ k.1]; rfl
  · rfl

theorem Agreement.deltaFreeHead (ag : Agreement s ds t dt K) {e : Expr} (k : Kept K e)
    (h : deltaFreeHead (source s K) e) : deltaFreeHead t e := by
  cases e <;> first | trivial | exact (ag.isDefOrThm k).trans h

theorem Agreement.cheapProjHead (ag : Agreement s ds t dt K) {e : Expr} (k : Kept K e)
    (h : cheapProjHead (source s K) e) : cheapProjHead t e := by
  cases e <;> first | trivial | exact h | (intro bad; exact h ((ag.kind _ k).symm.trans bad))

theorem Agreement.notEager (ag : Agreement s ds t dt K) {e : Expr} (k : Kept K e)
    (h : notEager (source s K) e) : notEager t e := by
  unfold VLean.Core.notEager at h ⊢
  split
  · exact (ag.eagerReduce _ k.1.1).trans h
  · trivial

theorem Agreement.stringConstant (ag : Agreement s ds t dt K) {c n p : Nat} {pin : StringPin}
    (h : stringConstant (source s K) c pin n p) : stringConstant t c pin n p := by
  obtain ⟨address,kc,decl⟩ := h
  exact ⟨(ag.stringAddress c kc).trans address,
    (ag.slotType c kc).symm ▸ ag.constType _ _ _ _ kc decl⟩

theorem Agreement.stringList (ag : Agreement s ds t dt K) {str : String} {i : Nat} {e : Expr}
    (h : StringList (source s K) str i e) : StringList t str i e := by
  induction h with
  | string_list_nil _ _ _ _ _ last hn hc =>
    exact .string_list_nil _ _ _ _ _ last (ag.stringConstant hn) (ag.stringConstant hc)
  | string_list_cons _ _ _ _ _ _ _ _ _ _ cons char ofNat scalar ih =>
    exact .string_list_cons _ _ _ _ _ _ _ _ _ ih (ag.stringConstant cons) (ag.stringConstant char)
      (ag.stringConstant ofNat) scalar

theorem Agreement.natCtorSlot (ag : Agreement s ds t dt K) {b : Bool}
    (h : NatCtorSlot (source s K) b) : NatCtorSlot t b := by
  obtain ⟨c,p,e,address,kc,decl⟩ := h
  exact ⟨c,p,e,(ag.natCtorAddress c kc).trans address,ag.constType _ _ _ _ kc decl⟩

theorem Agreement.natSlots (ag : Agreement s ds t dt K) (h : NatSlots (source s K)) : NatSlots t :=
  ⟨ag.natCtorSlot h.1,ag.natCtorSlot h.2⟩

theorem Agreement.stringSlots (ag : Agreement s ds t dt K) (h : StringSlots (source s K)) : StringSlots t := by
  have slot {pin : StringPin} {n : Nat} : StringSlot (source s K) pin n → StringSlot t pin n :=
    fun ⟨c,p,head⟩ => ⟨c,p,ag.stringConstant head⟩
  exact ⟨ag.natSlots h.1,slot h.2.1,slot h.2.2.1,slot h.2.2.2.1,slot h.2.2.2.2⟩

theorem Agreement.sides (ag : Agreement s ds t dt K) {a b x y : Expr} {strict : Bool}
    {safe : Expr → Expr → Prop} {normal : Expr → Nat → Prop} (ka : Kept K a) (kb : Kept K b)
    (h : congruenceSides (source s K) safe normal a b x y strict) :
    congruenceSides t safe normal a b x y strict := by
  unfold congruenceSides at h ⊢
  rw [ag.primitiveClass ka,ag.primitiveClass kb]
  exact h

end VLean.K.History.Locality
