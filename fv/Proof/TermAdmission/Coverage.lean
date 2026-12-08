/- Fragment of the admission rules for which a model is constructed. -/
import Spec.TermAdmission.Admitted

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission

-- The structural operations use classes 1–3 and 7–9 of
-- vlean-hash/src/reserved.rs:58–76 and vlean-circuit/src/store.rs:322–349.
-- This changes the theorem's fragment, not admission or class numbering.
def StructuralNatNames : List ConLeche.Name :=
  [ConLeche.natAddName, ConLeche.natSubName, ConLeche.natMulName,
   ConLeche.natPowName, ConLeche.natBeqName, ConLeche.natBleName]

-- Shift-left has class 13 (vlean-hash/src/reserved.rs:74). Its defeq
-- and certificate inputs are proof-side, not additional admission premises.
def CertificateBackedNatNames : List ConLeche.Name := [ConLeche.natShiftLeftName]

/-- Every admitted family with only unprotected entries is covered. Admission
authenticates nonrecursive Eq and Bool and recursive Nat and List. For List,
the constructor addresses in vlean-hash/src/reserved_pins.rs (List.nil and
List.cons) commit to the entire block (vlean-hash/src/lib.rs:384–404).
Quotient steps require canonical Eq. Nested blocks use the planned public
certificate rule and carry only unprotected names, so all admitted nested
blocks are covered. This nested rule has not
yet replaced Rust's private pipeline; coverage concerns the Spec rule. -/
def Covered : Declaration → Prop
  | .point p => p.name ∈ Reserved.protectedNames →
      p.name ∈ [ConLeche.Name.str .anonymous "optParam", .str .anonymous "outParam",
        .str .anonymous "semiOutParam", ConLeche.eagerReduceName, ConLeche.quotSoundName,
        ConLeche.autoParamName] ++ StructuralNatNames ++ CertificateBackedNatNames
  | .quotient _ => True
  | .family b =>
      (∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames) ∨
      (b.recursive = false ∧ ∃ m ∈ b.members,
        m.former.name = ConLeche.eqName ∨ m.former.name = ConLeche.boolName) ∨
      (b.recursive = true ∧ ∃ m ∈ b.members,
        m.former.name = ConLeche.natName ∨ m.former.name = ConLeche.listName)

  | .nested p => ∀ c ∈ p.constants, c.name ∉ Reserved.protectedNames

end VLean.TermAdmission
