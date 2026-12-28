import Proof.K.Nested.Occur.IndMember
import Proof.K.Nested.Replace.Lookups

/-! The occurrence and replacement rules share one membership bus.
The replacement rules need the array itself to be a list of constants,
including in the negative case. Counting only its constant entries would
lose that fact. -/

set_option autoImplicit false
namespace VLean.K.Nested
open Swirl Expressions Judgment.Application

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {d : Decoders}

theorem Replace.memberReads_of_inventory
    (store : Store key params pvs heights traces events d)
    (checked : Occur.checkIndMember key = true)
    (injective : Function.Injective d.slot) : Replace.MemberReads events d traces := by
  intro s xs sent
  obtain ⟨eq, chain⟩ := Occur.membership_of_inventory store checked injective sent
  cases h : (Occur.readSlots d traces xs).contains (d.slot s) with
  | false => rw [h] at chain; exact chain
  | true =>
    rw [h] at eq
    exact absurd eq (by decide)

/-- Inside one batch, slot numbers themselves form an injective syntax
for the nested checks. Address agreement across batches is separate. -/
noncomputable def numbered (d : Decoders) : Decoders := {d with slot := Fin.val}

theorem numbered_store (store : Store key params pvs heights traces events d) :
    Store key params pvs heights traces events (numbered d) :=
  ⟨store.batch, store.expressions, store.arrays, ⟨store.agrees.level, store.agrees.levels⟩⟩

theorem numbered_membership (store : Store key params pvs heights traces events d)
    (checked : Occur.checkIndMember key = true) :
    Occur.IndMemberReads events (numbered d).slot (Arrays.readArray (numbered d) traces) ∧
    Replace.MemberReads events (numbered d) traces :=
  ⟨Occur.indMemberReads_of_inventory (numbered_store store) checked (fun _ _ h => Fin.ext h),
    Replace.memberReads_of_inventory (numbered_store store) checked (fun _ _ h => Fin.ext h)⟩

end VLean.K.Nested
