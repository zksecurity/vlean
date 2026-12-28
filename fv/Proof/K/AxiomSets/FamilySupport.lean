import Proof.K.AxiomSets.Support
import Proof.K.History.Addresses

/-! The axiom sets of the declarations of a family. Given the set of one
member, the whole block and the constants in its types and computation
rules are available within the same bound. Projection owners are handled
separately by locality. -/
set_option autoImplicit false
namespace VLean.K.AxiomSets
open Swirl CoreSoundness.Locality
open Core.Families.Nested (PublicBlock)
open K.History (Assignment Batch)
open Expression (SlotBelow)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log}

def Within (b : K.History.Batch key params log) (ids : Assignment) (bound : List J0.Digest) :=
  SlotBelow (b.localReader ids) b.events log bound

structure Supported (b : K.History.Batch key params log) (ids : Assignment)
    (bound : List J0.Digest) (p : PublicBlock) : Prop where
  members : ∀ c ∈ p.constants, Within b ids bound c.index
  types : ∀ c ∈ p.constants, Kept (Within b ids bound) c.type
  rules : ∀ r ∈ p.recursors, ∀ k ∈ r.rules, Kept (Within b ids bound) k.rhs

def FamilySupport (b : K.History.Batch key params log) (ids : Assignment) (p : PublicBlock) : Prop :=
  ∀ {bound : List J0.Digest}, ∀ c ∈ p.constants,
    Within b ids bound c.index → Supported b ids bound p

end VLean.K.AxiomSets
