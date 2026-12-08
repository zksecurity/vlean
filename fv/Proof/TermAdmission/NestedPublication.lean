import Proof.Legacy.Nested
import Proof.Families.NestedPublicHeads
import Proof.Families.NestedPublicLookups

/-!
# What the installation of a nested block reads from its publication

The public facts the nested installation proofs consume: the publication of the block, the
freshness and distinctness of its indices, the names of the original recursors, the shape of the
constructor types, the closedness of the public types and equations and the distinct rule keys of
each recursor. Nothing here mentions a private compilation. `hidden` is a proof-side list of
private slots sealed before the publication; the public publication is the case `hidden = []`.
-/

set_option autoImplicit false
namespace VLean.TermAdmission.NestedAgreements
open Core Core.Admission Core.Families Core.Families.Nested

/-- An index of an entry or an auxiliary recursor published by the block. -/
def NewIdx (p : PublicBlock) (i : Nat) : Prop :=
  (∃ e ∈ p.original.entries, e.constant.index = i) ∨ ∃ a ∈ p.auxiliary, a.constant.index = i

structure NestedPublication (roles : Roles) (before : Context) (hidden : List Nat)
    (p : PublicBlock) (after : Context) : Prop where
  publication : after = p.published (markPrivate before hidden) roles
  indices : (p.original.entries.map (·.constant.index) ++ p.auxiliary.map (·.constant.index)).Nodup
  fresh : ∀ i, NewIdx p i → Fresh before i
  originalNames : ∀ m ∈ p.original.members, m.recursor.name = m.former.name.str "rec" ∧ m.isK = false
  auxNames : ∀ (i : Nat) a first, p.auxiliary[i]? = some a → p.original.members.head? = some first →
    a.constant.name = first.former.name.str ("rec_" ++ toString (i+1))
  ctorHead : ∀ (i j : Nat) (m : Member) (d : Constructor), p.original.members[i]? = some m →
    m.ctors[j]? = some d →
    ∃ levels, hdC (p.original.numParams + d.numFields) d.type = some (m.former.index, levels)
  ruleKeys : ∀ x ∈ p.recursors, (x.rules.map (·.ctor)).Nodup
  types : ∀ e ∈ p.original.entries, Closed e.universes e.constant.type
  auxTypes : ∀ a ∈ p.auxiliary, Closed (p.original.numUniverses + p.original.large.toNat) a.constant.type
  rules : ∀ x ∈ p.recursors, ∀ item ∈ x.rules,
    Closed (p.original.numUniverses + p.original.large.toNat) item.rhs

theorem markPrivate_nil (Γ : Context) : markPrivate Γ [] = Γ := by
  have ex : ∀ e : Expr, MentionsPrivate [] e = false := by
    intro e
    induction e <;> simp_all [MentionsPrivate]
  unfold markPrivate
  rcases Γ with ⟨a, b⟩
  simp [ex]

/-- The public publication (no private slots) is the case `hidden = []`. -/
theorem NestedPublication.ofPublic {roles : Roles} {before after : Context} {p : PublicBlock}
    (publication : after = p.published before roles)
    (indices : (p.original.entries.map (·.constant.index) ++ p.auxiliary.map (·.constant.index)).Nodup)
    (fresh : ∀ i, NewIdx p i → Fresh before i)
    (originalNames : ∀ m ∈ p.original.members, m.recursor.name = m.former.name.str "rec" ∧ m.isK = false)
    (auxNames : ∀ (i : Nat) a first, p.auxiliary[i]? = some a → p.original.members.head? = some first →
      a.constant.name = first.former.name.str ("rec_" ++ toString (i+1)))
    (ctorHead : ∀ (i j : Nat) (m : Member) (d : Constructor), p.original.members[i]? = some m →
      m.ctors[j]? = some d →
      ∃ levels, hdC (p.original.numParams + d.numFields) d.type = some (m.former.index, levels))
    (ruleKeys : ∀ x ∈ p.recursors, (x.rules.map (·.ctor)).Nodup)
    (types : ∀ e ∈ p.original.entries, Closed e.universes e.constant.type)
    (auxTypes : ∀ a ∈ p.auxiliary, Closed (p.original.numUniverses + p.original.large.toNat) a.constant.type)
    (rules : ∀ x ∈ p.recursors, ∀ item ∈ x.rules,
      Closed (p.original.numUniverses + p.original.large.toNat) item.rhs) :
    NestedPublication roles before [] p after :=
  ⟨by rw [markPrivate_nil]; exact publication, indices, fresh, originalNames, auxNames, ctorHead,
    ruleKeys, types, auxTypes, rules⟩

end VLean.TermAdmission.NestedAgreements
