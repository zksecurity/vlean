import Proof.K.Nested.Formation.SourceGroup.Groups

/-! The source group reads of a checked batch.

`View.SourceGroupReads` is the hypothesis of `View.blockType_of_request` about
bus 250 and the family history. It holds for the table `groupAt` of the
families by bound root, with the meaning of bus 250 proved from AIR 208 and no assumption
about that bus. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation.SourceGroup
open Swirl J0 Expressions Core Core.Families Core.Families.Nested

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {slot : Digest → Nat} {Group : SourceGroup → Prop} {d : Decoders}

/-- The completed prefix gives the dimensions of the group of each bound root
over its root, and a member address under this bound root gives the former at
its position. -/
theorem reads_of_rooted (good : ¬Bad log) (functional : Functional log)
    (injective : Function.Injective slot) (families : Families log slot Group)
    (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (compress : UnitCompressLogged log events)
    (homed : Homed log events d Group)
    (addresses : ∀ {id : F} {address : Digest},
      ((28, id :: address), (1 : F)) ∈ events → d.slot id = slot address) :
    View.SourceGroupReads log events d (groupAt log slot Group) where
  completedPrefix := fun sent bound => by
    obtain ⟨specs, len, opened⟩ := completed_of_request batch checked compress sent
    obtain ⟨hu, hn, hc⟩ := groupAt_dims (slot := slot) (Group := Group) good opened.chain bound
    exact ⟨hu, hn, hc.trans len⟩
  memberAddress := fun sent bound address request record _ => by
    obtain ⟨_, _, opened⟩ := completed_of_request batch checked compress sent
    exact (groupAt_member good functional injective families homed addresses bound opened.chain
      ⟨_, bound, address⟩ request record).2

/-- Each request for a block type is answered in the group of its bound root. -/
theorem blockMembers_of_rooted {arena : Nat → Vector F 8} (good : ¬Bad log)
    (functional : Functional log) (injective : Function.Injective slot)
    (families : Families log slot Group) (batch : Batch key params pvs heights traces events)
    (view : View.checkInventory key = true) (checked : checkInventory key = true)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (homed : Homed log events d Group)
    (addresses : ∀ {id : F} {address : Digest},
      ((28, id :: address), (1 : F)) ∈ events → d.slot id = slot address) :
    View.BlockMembers events d (groupAt log slot Group) :=
  View.blockType_of_replay batch view replay compress
    (reads_of_rooted good functional injective families batch checked compress homed addresses)

/-- The group of a requested bound root is one of the families, and the requested
slot is its former at the requested position. -/
theorem family_of_request {arena : Nat → Vector F 8} (good : ¬Bad log)
    (functional : Functional log) (injective : Function.Injective slot)
    (families : Families log slot Group) (batch : Batch key params pvs heights traces events)
    (view : View.checkInventory key = true) (checked : checkInventory key = true)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (homed : Homed log events d Group)
    (addresses : ∀ {id : F} {address : Digest},
      ((28, id :: address), (1 : F)) ∈ events → d.slot id = slot address)
    {bound : Digest} {u np count i id : F} (width : bound.length = 8)
    (sent : ((249, View.blockMessage bound u np count i id), (1 : F)) ∈ events) :
    Group (groupAt log slot Group bound) ∧
      ∃ m, (groupAt log slot Group bound).members[i.val]? = some m ∧
        m.former.index = d.slot id := by
  obtain ⟨⟨_, _, _, hashed, completed, member, request⟩, record, _⟩ :=
    blockType_opens_of_replay batch view replay compress width sent
  obtain ⟨_, _, opened⟩ := completed_of_request batch checked compress completed
  exact groupAt_member good functional injective families homed addresses hashed opened.chain
    member request record

end VLean.K.Nested.Formation.SourceGroup
