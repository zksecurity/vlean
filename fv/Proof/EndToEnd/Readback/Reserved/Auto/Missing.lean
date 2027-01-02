import Proof.J0.AddressHeader
import Proof.EndToEnd.Readback.Reserved.Auto.Block
import Proof.K.History.Installation

/-! The type of the constructor `missing` of `Lean.Syntax`.

The interface of the constructor commits to its type relative to the block:
a constant without levels whose head is the member at coordinates zero. The
batch that installed the block reads this digest at the rank of the block, and
all members of one rank have one root. So the head is the slot of node 9640. -/

set_option autoImplicit false
set_option maxRecDepth 3000
namespace VLean.EndToEnd.Pins
open Swirl K J0
open K.Expressions (blocks blocks_of_absorb)
open K.History (Assignment)
open K.History.Reuse (Placed Stored)
open K.History.Batch (PackageChecks)
open K.Family.Relative (Bound)

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log} {ids : Assignment}
  {key : OracleCircuit}

/-- A stored constructor at the address of `missing` has the type `Lean.Syntax`. -/
theorem missing_stored (replay : ExportCore.SetupReplay arena params log)
    (layout : K.History.Layout key) (setup : K.History.Setup params log)
    (checks : PackageChecks key) {b : K.History.Batch key params log} {i u : Nat}
    {type : VLean.Expr} (stored : Stored b ids i u type)
    (opened : Absorb log J0.zero [address![54, 1, 0, 0], (arena 9639).toList] (ids.address i)) :
    type = .const (ids.slot (arena 9640).toList) [] := by
  have good := setup.good
  have common := checks.common
  obtain ⟨id, kind, arity, ty, v, hv, ax, q, tail, member, own, sent, rfl, _, rfl⟩ := stored
  change Absorb log J0.zero _ (ids.address (ids.slot (Address.read b.w.traces id))) at opened
  rw [ids.address_slot] at opened
  obtain ⟨rank, at_, bound, info, root, exposed, header, name, d, rest, typed, asked⟩ :=
    Family.MemberType.type_of_slot b layout setup common.relative checks.memberTypes sent member own
  obtain rfl := (auto_exposed replay good (blocks_of_absorb good opened) exposed).2.1 rfl rfl rfl
  have eq := (blocks_of_absorb good typed).symm.trans (missing_info replay good)
  simp only [List.cons.injEq] at eq
  obtain ⟨_, _, rfl, _⟩ := eq
  have eq := (blocks_of_absorb good root.address).symm.trans (blocks_of_absorb good opened)
  simp only [List.cons.injEq, and_true, true_and] at eq
  obtain ⟨_, rfl⟩ := eq
  have reads := Family.Relative.term_reads b layout setup common.relative.terms ids asked
  generalize Expressions.readExpr (b.localReader ids) b.w.traces ty = e at reads
  have row := missing_type replay good
  cases reads with
  | const hashed refers =>
    have eq := (blocks_of_absorb good hashed).symm.trans row
    simp only [List.cons.injEq, and_true] at eq
    obtain ⟨_, rfl, rfl⟩ := eq
    rw [missing_levels replay good]
    obtain ⟨target, reference, rfl⟩ := refers
    rcases Family.Relative.reference_cases b.evaluated common.relative.rules common.relative.members
        common.relative.sealed layout.privacy replay b.logged reference with
      ⟨at', bound', home, hash⟩ | ⟨same, _, _, record⟩
    · have eq := (blocks_of_absorb good hash).symm.trans (missing_reference replay good)
      simp only [List.cons.injEq, and_true, true_and] at eq
      obtain ⟨role, first, second⟩ := eq
      have address := home.address
      obtain rfl := Family.Common.common_self b layout setup common rank ⟨_, _, home⟩ ⟨_, _, root⟩
      rw [role, first, second] at address
      have here : Absorb log J0.zero [address![54, 0, 0, 0], (arena 9639).toList]
          (arena 9640).toList := syntax_absorb replay
      rw [Slot.CtorPositions.absorb_functional setup.functional address here]
    · have tags := b.slot_tag layout setup record
      rw [Slot.Kind.tag, ← same, missing_reference replay good] at tags
      exact absurd tags (by decide)
  | bvar h | sort h | app h | lam h | pi h | letE h | proj h | natLit h | strLit h =>
    exact absurd ((blocks_of_absorb good h).symm.trans row) (by simp [J0.header])

end VLean.EndToEnd.Pins
