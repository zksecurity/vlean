import Proof.K.Nested.Formation.Names.Flags
import Proof.K.Nested.Formation.Names.Reading

/-! The recursor names and K flags of the public block of the header tables.

These are the fields `originalNames` and `auxNames` of `RelaxedCertificate` for
the block `H.publicBlock d traces r labels isK`. The recursor names are not
premises: `RecursorNames` gives them from the checked rows. The caller supplies

* a function `name` from digests to names that respects a short string suffix at
  the names of the inductive types. `EndToEnd.Encoder.nameAt` does so at each
  digest that denotes a name;
* labels that agree with `name` at the name digests in the slot records. The
  function `slotLabels` does so;
* flags that agree with the interface digests of the recursors. The constant
  function `false` does so, and each such function is false on the members.

The names of the inductive types and constructors stay as the caller reads them.
Freshness and distinct names are not covered here. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation
open Swirl J0 Expressions ExportCore Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Header (Row hdr Recovers)
open Names

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {d : Decoders} {r : Frame} {j : Nat} {H : Header.Tables} {arena : Nat → Vector F 8}
  {name : Digest → ConLeche.Name} {labels : Nat → ConLeche.Name} {isK : Nat → Bool}

/-- The fields `originalNames` and `auxNames` of `RelaxedCertificate`. -/
structure RecursorFields (p : PublicBlock) : Prop where
  originalNames : ∀ m ∈ p.original.members,
    m.recursor.name = m.former.name.str "rec" ∧ m.isK = false
  auxNames : ∀ (i : Nat) a first, p.auxiliary[i]? = some a → p.original.members.head? = some first →
    a.constant.name = first.former.name.str ("rec_" ++ toString (i+1))

/-- The two fields are those of the certificate. -/
example {roles : Roles} {annotations : Nat → Option Nat} {groups : List SourceGroup}
    {before after : Context} {p : PublicBlock} {src : Sources before groups} {w : RelaxedWitness}
    (cert : RelaxedCertificate roles annotations groups before p src w after) : RecursorFields p :=
  ⟨cert.originalNames, cert.auxNames⟩

/-- The inventories of the rows that name and publish the recursors. -/
structure NameChecks (key : OracleCircuit) : Prop where
  publication : Publication.checkInventory key = true
  arrays : Arrays.checkInventory key = true
  get : Arrays.checkGet key = true
  chains : GroupedExport.Nested.checkInventory key = true
  heads : GroupedExport.Heads.checkInventory key = true

private theorem auxiliary_short : ∀ n < 100, ("rec_" ++ toString n).toList.length ≤ 6 := by decide

/-- The names in the slot records give the two fields, for each function that
respects suffixes at the names of the inductive types. -/
theorem fields_of_names (digests : RecursorNames log events H)
    (suffixes : ∀ m ∈ H.members, ∀ {g}, SlotName events m.slot g → Extends log name g)
    (labeled : Labels events d H name labels)
    (flags : ∀ m ∈ H.members, isK (d.slot m.slot) = false) :
    RecursorFields (H.publicBlock d traces r labels isK) where
  originalNames := by
    intro m mem
    obtain ⟨i, at_⟩ := List.getElem?_of_mem mem
    simp only [Header.Tables.publicBlock, List.getElem?_zipWith_eq_some] at at_
    obtain ⟨m, x, memAt, recAt, rfl⟩ := at_
    have member := List.mem_of_getElem? memAt
    obtain ⟨former, recursor, at_, at', hashed⟩ := digests.original memAt recAt
    refine ⟨?_, flags m member⟩
    change labels (d.slot x.slot) = (labels (d.slot m.slot)).str "rec"
    rw [labeled.former member at_, labeled.recursor (List.mem_of_getElem? recAt) at',
      suffixes m member at_ (by decide) hashed]
  auxNames := by
    intro i a first at_ firstAt
    simp only [Header.Tables.publicBlock, List.getElem?_map, List.getElem?_drop, Option.map_eq_some_iff] at at_
    obtain ⟨x, recAt, rfl⟩ := at_
    simp only [Header.Tables.publicBlock, List.head?_eq_getElem?, List.getElem?_zipWith_eq_some] at firstAt
    obtain ⟨m, y, memAt, _, rfl⟩ := firstAt
    have member := List.mem_of_getElem? memAt
    obtain ⟨small, former, recursor, at_, at', hashed⟩ := digests.auxiliary memAt recAt
    change labels (d.slot x.slot) = (labels (d.slot m.slot)).str _
    rw [labeled.former member at_, labeled.recursor (List.mem_of_getElem? recAt) at',
      suffixes m member at_ (auxiliary_short _ (by omega)) hashed]

section Header
variable (inv : NameChecks key) (batch : Batch key params pvs heights traces events)
  (compress : UnitCompressLogged log events) (replay : SetupReplay arena params log) (good : ¬Bad log)
  (row : Row key params pvs traces events hdr j r) (base : Recovers key params pvs traces events r H)
include inv batch compress replay good row base

/-- The recursor names and K flags of the block that a header row determines. -/
theorem fields_of_header
    (suffixes : ∀ m ∈ H.members, ∀ {g}, SlotName events m.slot g → Extends log name g)
    (labeled : Labels events d H name labels) (flags : ReadsFlags log params events d r H isK) :
    RecursorFields (H.publicBlock d traces r labels isK) := by
  refine fields_of_names (recursorNames batch inv.publication inv.arrays inv.get inv.chains compress replay
    row base inv.heads) suffixes labeled fun m mem => ?_
  obtain ⟨i, at_⟩ := List.getElem?_of_mem mem
  exact flags.false batch inv.publication inv.chains compress row base replay good at_

/-- The same fields with the name reader of the encoder and the labels and flags
that the batch determines. The one premise on names is that the name digests of
the inductive types denote names. -/
theorem fields_of_named (slots : SlotEquality events d)
    (named : ∀ m ∈ H.members, ∀ {g}, SlotName events m.slot g → ∃ n, EndToEnd.Encoder.ReadsName log g n) :
    RecursorFields (H.publicBlock d traces r
      (slotLabels events d (EndToEnd.Encoder.nameAt log)) fun _ => false) :=
  fields_of_header inv batch compress replay good row base
    (fun m mem _ at_ => nameAt_extends good (named m mem at_)) (labels_of_slots batch slots)
    (readsFlags_false (d := d) batch inv.publication inv.chains compress row base replay good)

end Header

#print axioms recursorNames
#print axioms interface_of_info
#print axioms fields_of_names
#print axioms fields_of_header
#print axioms fields_of_named

end VLean.K.Nested.Formation
