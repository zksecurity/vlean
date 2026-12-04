/-
Declaration address preimages in crates/vlean-hash/src/{lib,inductive}.rs at
c192d6dd. ADDR_MEMBER includes its role and two coordinates. Its child is an
ADDR_BLOCK root for private members and a BLOCK_INTERFACE opening for public
members. The structural root commits to the ordered IND_SPEC openings. The
quotient package address commits to the address of Eq through ADDR_QUOT_PKG.
-/
import Spec.Rules.AdmissionTrace

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.AdmissionRules

structure FamilySpecOpening where
  name : Digest
  typeHash : Digest
  constructors : List (Digest × Digest)
  deriving DecidableEq

inductive AddressPreimage where
  | axiomDecl (arity : Cell) (name typeHash : Digest)
  | definition (arity : Cell) (name typeHash valueHash : Digest)
  | theoremDecl (arity : Cell) (name typeHash : Digest)
  | opaqueDecl (arity : Cell) (name typeHash valueHash : Digest)
  | member (arity params : Cell) (members : List FamilySpecOpening) (interfaces : Option Digest)
      (role : Fin 3) (memberIndex ctorIndex : Cell)
  | quotient (part : Fin 4) (eqAddress : Digest)
  deriving DecidableEq

-- The slot observations needed to interpret an address opening. A former's
-- index selects its own name in the committed structural block.
def AddressPreimage.describes (s : Store) (i : Cell) : AddressPreimage → Prop
  | .axiomDecl u n _ => (s.slot i).kind = 0 ∧ (s.slot i).u = u ∧ (s.slot i).name = n
  | .definition u n _ _ => (s.slot i).kind = 1 ∧ (s.slot i).u = u ∧ (s.slot i).name = n
  | .theoremDecl u n _ => (s.slot i).kind = 2 ∧ (s.slot i).u = u ∧ (s.slot i).name = n
  | .opaqueDecl u n _ _ => (s.slot i).kind = 3 ∧ (s.slot i).u = u ∧ (s.slot i).name = n
  | .member u _ members interfaces role k _ =>
    (s.slot i).kind.val = 4 + role.val ∧ s.privateSlot i = interfaces.isNone ∧
    (role.val = 0 → (s.slot i).u = u ∧ (members[k.val]?).map FamilySpecOpening.name = some (s.slot i).name)
  | .quotient part _ => (s.slot i).kind.val = 7 + part.val

-- Binding concerns the declarations in this store and the listed reserved
-- preimages. For an imported slot the opening is authenticated by its producer.
structure AddressHashInterpretation (s : Store) (fixtures : List (AddressPreimage × Digest))
    (payload : Cell → AddressPreimage) (hash : AddressPreimage → Digest) : Prop where
  stored : ∀ i, s.stored .slot i → (payload i).describes s i ∧ hash (payload i) = (s.slot i).address
  fixture : ∀ pair ∈ fixtures, hash pair.1 = pair.2
  separates : ∀ x y, (x ∈ fixtures.map Prod.fst ∨ ∃ i, s.stored .slot i ∧ x = payload i) →
    (y ∈ fixtures.map Prod.fst ∨ ∃ i, s.stored .slot i ∧ y = payload i) →
    hash x = hash y → x = y

end VLean.AdmissionSoundness
