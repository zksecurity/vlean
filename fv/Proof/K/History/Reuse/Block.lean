import Proof.K.History.Evidence.Fields
import Proof.K.History.Evidence.RuleTable
import Proof.EndToEnd.Readback.Recursors.Link

/-! The coordinates and local slots of an installed block. Use a public
block with an empty list of auxiliaries for an ordinary family. -/
set_option autoImplicit false
namespace VLean.K.History.Reuse

open Swirl J0 Expressions Core.Families
open Core.Families.Nested (PublicBlock)
open EndToEnd.Recursors (Link Number)

structure Links (ids : Assignment) (log : Log) (p : PublicBlock) : Prop where
  original : ∀ m ∈ p.original.members,
    Link log (ids.address m.former.index) (ids.address m.recursor.index) 0
  auxiliary : ∀ {i a}, p.auxiliary[i]? = some a →
    ∃ m, p.original.members[0]? = some m ∧ ∃ n : Number, n.val = i + 1 ∧
      Link log (ids.address m.former.index) (ids.address a.constant.index) n

structure Shape (ids : Assignment) (log : Log) (p : PublicBlock) : Prop where
  block : BlockEvidence ids log p.original
  members : MemberFields ids log p.original
  links : Links ids log p
  prefix_ : ∀ r ∈ p.recursors, ∃ k,
    RecAt ids log r.constant.index p.original.numParams p.recPrefix r.numIndices k
  counts : ∀ r ∈ p.recursors, RuleCount log (ids.address r.constant.index) r.rules.length

variable {key : OracleCircuit} {params : Array F} {log : Log}

def Stored (b : Batch key params log) (ids : Assignment) (i u : Nat) (type : VLean.Expr) : Prop :=
  ∃ id kind arity ty v hv ax q tail, kind ∈ ([4, 5, 6] : List F) ∧ q ≠ (0 : F) ∧
    ((7, id :: kind :: arity :: ty :: v :: hv :: ax :: q :: tail), (1 : F)) ∈ b.events ∧
    (b.localReader ids).slot id = i ∧ arity.val = u ∧ readExpr (b.localReader ids) b.w.traces ty = type

structure Slots (b : Batch key params log) (ids : Assignment) (p : PublicBlock) : Prop where
  entries : ∀ e ∈ p.original.entries, Stored b ids e.constant.index e.universes e.constant.type
  auxiliary : ∀ r ∈ p.auxiliary, Stored b ids r.constant.index
    (p.original.numUniverses + p.original.large.toNat) r.constant.type

end VLean.K.History.Reuse
