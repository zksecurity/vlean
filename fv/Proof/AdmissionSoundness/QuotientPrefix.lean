import Proof.AdmissionSoundness.QuotientProviders

set_option autoImplicit false
namespace VLean.AdmissionSoundness.QuotientPackage
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules

-- Read the address of each potential quotient head from its declaration.
-- A ranked prefix restricts type publications while keeping the stored address.
def quotientHead : Declaration → Option QuotPin
  | .quotient .ctor => some .mk
  | .quotient .lift => some .lift
  | .quotient .ind => some .ind
  | _ => none

private def headPart : QuotPin → Part | .mk => .ctor | .lift => .lift | .ind => .ind

private theorem headKind (d : Declaration) (q : QuotPin) (h : quotientHead d = some q) :
    d.kind = kind (headPart q) := by
  cases d <;> try contradiction
  case quotient k => cases k <;> cases h <;> rfl

theorem prefixQuotientAgreements {s : Store} {j : Inputs s} {eq slot names base order reserved buses}
    (tr : CheckedPackage s j eq slot names base order reserved buses) (src : Environment)
    (addresses : ∀ c, src.quotAddress c = quotientHead (s.slot (Fin.ofNat _ c)).declaration)
    (typed : ∀ c u t r, src.constType c u t r → (observed s j).constType c u t r) :
    QuotientLiftAgreement src names ∧ QuotientIndAgreement src names := by
  have lookup (c u r : Nat) (q : QuotPin) (addr : src.quotAddress c = some q)
      (read : src.constType c u (src.slotType c) r) :
      names.constant c = (pin (headPart q)).name := by
    rw [addresses] at addr
    have role := headKind _ q addr
    obtain ⟨hit,_⟩ := sourceProviders tr _ c u _ r (typed _ _ _ _ read) role
    exact (congrArg names.constant hit).trans (tr.maps _)
  exact ⟨⟨fun c r h => lookup c 2 r .lift h.2.1 h.2.2,
           fun c r h => lookup c 1 r .mk h.2.1 h.2.2⟩,
         ⟨fun c r _ addr h => lookup c 1 r .ind addr h⟩⟩

end VLean.AdmissionSoundness.QuotientPackage
