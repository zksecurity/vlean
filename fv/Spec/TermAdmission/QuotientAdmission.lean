/- The four declarations of rule/quotient.rs::quotient_admission.
Indices in a member type refer to declarations in the preceding context. -/
import Spec.TermAdmission.PointDeclarations
import Spec.TermAdmission.QuotientDeclarations

set_option autoImplicit false
namespace VLean.Core.Admission
open VLean.Core
open VLean.Core.Families (Context)
open VLean.Core.Admission.QuotientPackage (Part template eqType)

structure QuotientEntry where
  index : Nat
  part : Part
  eqIndex : Nat
  former : Nat
  ctor : Nat

def QuotientEntry.quotKind (d : QuotientEntry) : ConLeche.QuotKind :=
  match d.part with
  | .former => .type | .ctor => .ctor | .lift => .lift | .ind => .ind

def publishQuotient (Γ : Context) (d : QuotientEntry) : Context :=
  let t := template d.eqIndex d.former d.ctor d.part
  let (k, arity, elim, pin) : SlotKind × Nat × Bool × Option QuotPin := match d.part with
    | .former => (.other, 1, false, none)
    | .ctor => (.quotMkSlot, 1, false, some .mk)
    | .lift => (.quotLiftSlot, 2, true, some .lift)
    | .ind => (.quotIndSlot, 1, true, some .ind)
  publish Γ d.index arity t none k 0 false elim none pin

inductive QuotientStep (canonical : Nat → Option ConLeche.Name) (before : Context) (d : QuotientEntry) :
    Context → Prop
  | admit (fresh : Fresh before d.index)
      (inductiveType : before.2.isInd d.eqIndex = true)
      (eqName : canonical d.eqIndex = some ConLeche.eqName)
      (eqTypeRead : ∃ q, before.1.constType d.eqIndex 1 eqType q)
      (former : d.part ≠ .former → canonical d.former = some ConLeche.quotName)
      (ctor : d.part = .ind → canonical d.ctor = some ConLeche.quotMkName)
      (typeChecks : ∃ t, Check before.1 before.2 (template d.eqIndex d.former d.ctor d.part) t)
      -- added: con-leche's Quot.lift installation requires Quot.mk. Its type check alone cannot supply this read.
      -- rule/quotient.rs:19–29
      (liftCtor : d.part = .lift → canonical d.ctor = some ConLeche.quotMkName ∧
        before.1.kind d.ctor = .quotMkSlot ∧ ∃ q, before.1.constType d.ctor 1 (before.1.slotType d.ctor) q) :
      QuotientStep canonical before d (publishQuotient before d)

end VLean.Core.Admission
