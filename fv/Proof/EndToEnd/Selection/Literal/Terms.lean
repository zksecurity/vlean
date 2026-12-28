import Proof.EndToEnd.Selection.FamilyTransfer.Stages
import Proof.EndToEnd.Selection.Reach.Occurs

/-! Literal leaves contribute implicit dependencies to the consumer's
context. A closed term checked in a history has the corresponding slot
observations there. This includes terms checked by the nested inference
rules, which consult the context preceding the block. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Literal
open Core Core.Families Core.Admission TermAdmission
open Core.Families.Nested.PublicCheck (InferAt encode)
open K.History (Agrees)
open ConLeche (Name natName stringName stringOfListName listNilName listConsName
  charName charOfNatName)

def NatPaid (s : Environment) : Prop :=
  ∃ i t q, s.natAddress i = true ∧ s.constType i 0 t q

def StringPaid (s : Environment) : Prop :=
  (∃ i t q, s.stringAddress i = some .stringType ∧ s.constType i 0 t q) ∧ StringSlots s

def Paid (s : Environment) (n : Name) : Prop :=
  (n = natName ∧ NatPaid s) ∨
    (n ∈ [ConLeche.stringName, stringOfListName, listNilName, listConsName, charName, charOfNatName, natName] ∧
      StringPaid s)

def Safe (s : Environment) : VLean.Expr → Prop
  | .natLit _ => NatPaid s
  | .strLit _ => StringPaid s
  | .app a b | .lam a b | .pi a b => Safe s a ∧ Safe s b
  | .letE t v b => Safe s t ∧ Safe s v ∧ Safe s b
  | .fvar _ t | .proj _ _ t => Safe s t
  | _ => True

variable {Γ Δ : Context} {s : Environment} {e t : VLean.Expr} {n : Name}

theorem Safe.paid {names : CoreSoundness.Names} {index : Nat → Nat}
    (safe : Safe s e) (lit : Literal n (CoreSoundness.term names index e)) : Paid s n := by
  induction e <;> simp only [CoreSoundness.term, Safe, Literal] at *
  all_goals first | exact .inl ⟨lit,safe⟩ | exact .inr ⟨lit,safe⟩ | grind

private def Body (s : Environment) : VLean.Expr → Prop
  | .natLit _ => NatPaid s
  | .strLit _ => StringPaid s
  | .app a b | .lam a b | .pi a b => Body s a ∧ Body s b
  | .letE t v b => Body s t ∧ Body s v ∧ Body s b
  | .proj _ _ t => Body s t
  | _ => True

private theorem beforeInst {xs k} (h : Inst e xs k t) : Body s t → Body s e := by
  induction h <;> simp_all [Body]

private def Subject (s : Environment) : Recursive.Fact → Prop
  | .check e _ => Body s e
  | _ => True

private theorem checked {f : Recursive.Fact} (h : Recursive.Full Γ.1 Γ.2 f) : Subject Γ.1 f := by
  induction h with
  | step inputs row premises ih =>
    cases row <;> try trivial
    case core row =>
      cases row <;> try trivial
      case check_proj =>
        obtain ⟨ty,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,typed,_⟩ := ‹ProjectionRows.TypeRow ..›
        have refs {e t} (h : Recursive.Check inputs e t) : Body Γ.1 e := ih (.check e t) h
        have target := refs typed
        exact target
      case base rule =>
        cases rule <;> try trivial
        case check_nat => exact ⟨_,_,_,by assumption,by assumption⟩
        case check_string => exact ⟨⟨_,_,_,by assumption,by assumption⟩,by assumption⟩
        all_goals
          have refs {e t} (h : Recursive.Check inputs e t) : Body Γ.1 e := ih (.check e t) h
          first
          | exact ⟨refs (by assumption),refs (by assumption)⟩
          | exact ⟨refs (by assumption),beforeInst (by assumption) (refs (by assumption))⟩
          | exact ⟨refs (by assumption),refs (by assumption),beforeInst (by assumption) (refs (by assumption))⟩

theorem of_check (check : Check Γ.1 Γ.2 e t) (closed : e.fvb = 0) : Safe Γ.1 e := by
  have h : Body Γ.1 e := checked check
  clear check
  induction e <;> simp_all [Safe, Body, VLean.Expr.fvb]

private def Encoded (s : Environment) : ConLeche.Expr → Prop
  | .lit (.natVal _) => NatPaid s
  | .lit (.strVal _) => StringPaid s
  | .app a b | .lam a b | .forallE a b => Encoded s a ∧ Encoded s b
  | .letE t v b => Encoded s t ∧ Encoded s v ∧ Encoded s b
  | .proj _ _ t => Encoded s t
  | _ => True

private theorem beforeOpen (x b : ConLeche.Expr) :
    ∀ k, Encoded s (b.instantiate1 x k) → Encoded s b := by
  induction b <;> intro k h <;> simp_all [ConLeche.Expr.instantiate1, Encoded] <;> grind

private theorem encoded_of_infer {stage : Context} {ps : List Name} {view : ConLeche.Env}
    {d : Nat} {a ty : ConLeche.Expr} (h : InferAt s stage ps view d a ty) : Encoded s a := by
  induction h with
  | app _ _ _ _ _ _ _ _ _ _ _ f a => exact ⟨f,a⟩
  | pi _ _ _ _ _ _ _ _ _ _ _ dom body => exact ⟨dom, beforeOpen _ _ _ body⟩
  | lam _ _ _ _ _ _ _ _ _ dom body => exact ⟨dom, beforeOpen _ _ _ body⟩
  | letE _ _ _ _ _ _ _ _ _ _ _ _ _ a v b => exact ⟨a, v, beforeOpen _ _ _ b⟩
  | nat => exact ⟨_,_,_,by assumption,by assumption⟩
  | string => exact ⟨⟨_,_,_,by assumption,by assumption⟩,by assumption⟩
  | _ => trivial

theorem of_infer {stage : Context} {ps args : List Name} {view : ConLeche.Env} {d : Nat}
    {ty : ConLeche.Expr} (h : InferAt s stage ps view d (encode args e) ty)
    (closed : e.fvb = 0) : Safe s e := by
  have raw := encoded_of_infer h
  clear h
  unfold encode at raw
  induction e <;> simp_all [Safe, Encoded, CoreSoundness.term, VLean.Expr.fvb]

theorem Safe.move (ag : Agrees Γ Δ) (safe : Safe Γ.1 e) : Safe Δ.1 e := by
  have nat : NatPaid Γ.1 → NatPaid Δ.1 := by
    rintro ⟨i,t,q,pin,read⟩
    exact ⟨i,t,q,(ag.natAddress i ⟨_,_,_,read⟩).trans pin,
      ag.constType _ _ _ _ ⟨_,_,_,read⟩ read⟩
  have str : StringPaid Γ.1 → StringPaid Δ.1 := by
    rintro ⟨⟨i,t,q,pin,read⟩,slots⟩
    refine ⟨⟨i,t,q,(ag.stringAddress i ⟨_,_,_,read⟩).trans pin,
      ag.constType _ _ _ _ ⟨_,_,_,read⟩ read⟩, ag.stringSlots ?_⟩
    have ctor (b) (h : NatCtorSlot Γ.1 b) :
        NatCtorSlot (CoreSoundness.Locality.source Γ.1 (HasType Γ)) b := by
      obtain ⟨c,p,ty,address,decl⟩ := h
      exact ⟨c,p,ty,address,⟨_,_,_,decl⟩,decl⟩
    have slot (k a) (h : StringSlot Γ.1 k a) :
        StringSlot (CoreSoundness.Locality.source Γ.1 (HasType Γ)) k a := by
      obtain ⟨c,p,address,decl⟩ := h
      exact ⟨c,p,address,⟨_,_,_,decl⟩,decl⟩
    exact ⟨⟨ctor _ slots.1.1,ctor _ slots.1.2⟩,slot _ _ slots.2.1,slot _ _ slots.2.2.1,
      slot _ _ slots.2.2.2.1,slot _ _ slots.2.2.2.2⟩
  induction e <;> simp_all only [Safe] <;> tauto

end VLean.EndToEnd.Selection.Literal
