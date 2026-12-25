import Proof.K.Slot.FamilyIds.Address
import Proof.K.History.Addresses

/-! A recursor declared in a batch owns an ordered list of rule records.
Keep the actual row contribution for each record, including those with no
subsequent lookup. The size of the interface also rules out extra records. -/
set_option autoImplicit false
namespace VLean.K.History
open Swirl J0 Expressions Core.Families
open Core.Families.Nested (RuleRecord PublicBlock)

variable {key : OracleCircuit} {params : Array F} {log : Log}

def RuleCount (log : Log) (address : Digest) (n : Nat) : Prop :=
  ∃ info, Slot.FamilyIds.Exposes log address info ∧
    ∃ header name type rules, Absorb log zero (header :: name :: type :: rules) info ∧
      rules.length = n

/-- The last field supplied for a recursor on bus 133 counts the ordered rules. -/
def Batch.CountsRules (b : Batch key params log) : Prop :=
  ∀ {p : Slot.FamilyIds.Place}, p ∈ Slot.FamilyIds.places → p.role = 2 →
    ∀ {a : Air} {r : Frame} {out : List Event}, a ∈ key.circuit.airs → a.id = p.air →
      row a params r = some out → (∀ e ∈ out, e ∈ b.events) → cell r.cur p.gate = 1 →
      RuleCount log (Address.read b.w.traces (cell r.cur p.slot))
        ((p.fields.map (total params r))[6]?.getD 0).val

structure RuleTable (b : Batch key params log) (ids : Assignment) (i : Nat)
    (items : List RuleRecord) : Prop where
  size : RuleCount log (ids.address i) items.length
  rows : ∀ {j item}, items[j]? = some item →
    ∃ q recursor index ctor count rhs : F,
      ((134, [q, recursor, index, ctor, count, rhs]), (-1 : F)) ∈ b.events ∧
      (b.localReader ids).slot recursor = i ∧ index.val = j ∧
      (b.localReader ids).slot ctor = item.ctor ∧ count.val = item.numFields ∧
      readExpr (b.localReader ids) b.w.traces rhs = item.rhs

def FamilyRules (b : Batch key params log) (ids : Assignment) (B : Core.Families.Block) : Prop :=
  ∀ m ∈ B.members, RuleTable b ids m.recursor.index
    (m.ctors.map fun k => ⟨k.index, k.numFields, k.rhs⟩)

def NestedRules (b : Batch key params log) (ids : Assignment) (p : PublicBlock) : Prop :=
  ∀ r ∈ p.recursors, RuleTable b ids r.constant.index r.rules

end VLean.K.History
