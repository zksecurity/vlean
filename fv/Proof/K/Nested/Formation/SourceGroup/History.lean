import Proof.K.Nested.Formation.SourceGroup.Reads
import Proof.K.History.Prior

/-! The groups of a history batch.

`Batch.GroupsAt` asks for a table of groups by structural root that answers
every block type request of the batch, with a family of the prefix wherever
the requested slot is published. The table `groupAt` of a set of families
answers the requests. The second part needs that a family with a published
former is a family of the prefix. -/

set_option autoImplicit false
namespace VLean.K.History.Batch
open Swirl J0 Core.Admission Core.Families Core.Families.Nested
open Nested.Formation.SourceGroup (Families Homed groupAt)
open TermAdmission (HasType)

variable {key : OracleCircuit} {params : Array F} {log : Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context} {Group : SourceGroup → Prop}

theorem groupsAt_of_rooted (b : Batch key params log) (layout : Layout key)
    (setup : Setup params log) (view : Nested.View.checkInventory key = true)
    (prefixes : Nested.Formation.SourceGroup.checkInventory key = true)
    (families : Families log ids.slot Group)
    (homed : Homed log b.events (b.localReader ids) Group)
    (published : ∀ {g}, Group g → ∀ m ∈ g.members, HasType Γ m.former.index →
      g ∈ sourceGroups ds) :
    b.GroupsAt ids ds Γ (groupAt log ids.slot Group) := by
  obtain ⟨arena, replay⟩ := setup.replay
  have addresses : ∀ {id : F} {address : Digest}, ((28, id :: address), (1 : F)) ∈ b.events →
      (b.localReader ids).slot id = ids.slot address := fun sent =>
    congrArg ids.slot (Address.read_address b.evaluated layout.judgments.addresses sent)
  refine ⟨Nested.Formation.SourceGroup.blockMembers_of_rooted setup.good setup.functional
    ids.distinct families b.evaluated view prefixes replay b.logged homed addresses, ?_⟩
  intro root u np count i id width sent typed
  obtain ⟨inGroup, m, at_, index⟩ := Nested.Formation.SourceGroup.family_of_request setup.good
    setup.functional ids.distinct families b.evaluated view prefixes replay b.logged homed
    addresses width sent
  exact published inGroup m (List.mem_of_getElem? at_) (index ▸ typed)

/-- When every family is a family of the prefix, nothing more is needed. -/
theorem groupsAt_of_prior (b : Batch key params log) (layout : Layout key)
    (setup : Setup params log) (view : Nested.View.checkInventory key = true)
    (prefixes : Nested.Formation.SourceGroup.checkInventory key = true)
    (families : Families log ids.slot (· ∈ sourceGroups ds))
    (homed : Homed log b.events (b.localReader ids) (· ∈ sourceGroups ds)) :
    b.GroupsAt ids ds Γ (groupAt log ids.slot (· ∈ sourceGroups ds)) :=
  b.groupsAt_of_rooted layout setup view prefixes families homed fun inGroup _ _ _ => inGroup

end VLean.K.History.Batch
