import Proof.K.Family.Common.Places

/-! All members of one admission rank commit to one block root.

`Family/Relative.lean` leaves open that the members which a batch publishes at one
rank have one root. This file proves it for every rank of every batch.

- `root_of_bound`: the address of a published member opens to the root of the block
  that is admitted at its rank, together with the interface root of the rank.
- `common_self`: so the members of a rank have one root.
- `common`: two ranks have one root if both publish a member with one address. The
  ranks and the batches may differ.
- `term_unique`, `rule_unique` and `interface_rule_unique` are the results of
  `Family/Relative.lean` without the hypothesis on the roots.

No theorem here has a hypothesis on the meaning of a batch. The proof uses the rows
of the batch, its logged compressions and the static checks of the key. -/

set_option autoImplicit false
namespace VLean.K.Family.Common
open Swirl J0 Expressions ExportCore
open Relative (Bound Root Common)
open RuleFields (ExposedAt)
open Slot.FamilyIds (Coords)
open Slot.CtorPositions (absorb_functional)

variable {key key' : OracleCircuit} {params params' : Array F} {log : Log} {q q' id id' : F}
  {at_ at' : Coords} {bound bound' d : Digest}

theorem Checks.interface (checks : Checks key) : Parent.checkInterface key = true := by
  have rows := checks.parents.rows
  simp only [Parent.checkInventory, Bool.and_eq_true] at rows
  exact rows.1.1.1

theorem Checks.header (checks : Checks key) : Nested.Header.checkInventory key = true :=
  Family.Seal.header_check checks.relative.sealed

/-- The root of a published member opens to the root of the block that is admitted
at its rank and to the interface root of this rank. -/
theorem root_of_bound (b : History.Batch key params log) (layout : History.Layout key)
    (setup : History.Setup params log) (checks : Checks key)
    (h : Bound b.w.traces b.events log q id at_ bound) :
    ∃ (root interfaces : Digest) (s : Nested.Header.Site),
      Admits key params b.w.publicValues b.w.traces b.events log q root s ∧
      ((139, q :: interfaces), (1 : F)) ∈ b.events ∧
      Absorb log zero [[58, 0, 0, 0, 0, 0, 0, 0], root, interfaces] bound := by
  obtain ⟨_, replay⟩ := setup.replay
  obtain ⟨p, a, r, out, j, published, place⟩ := place_of_request b.evaluated checks.relative.members h.asked
  have isPublic := Slot.FamilyIds.place_public published.listed b.evaluated checks.relative.sealed layout.privacy
    published.member published.airId published.accepted published.included published.active
  obtain ⟨request, bound', opened, address⟩ := Slot.FamilyIds.place_address published.listed b.evaluated
    layout.privacy replay b.logged published.active isPublic
  rw [published.rank] at request
  rw [published.coordinates, ← published.address b.evaluated checks.relative.rules] at address
  have own : Bound b.w.traces b.events log q id at_ bound' := ⟨h.asked, ⟨_, _, request, opened⟩, address⟩
  obtain ⟨_, rfl⟩ := h.eq setup.good own rfl
  obtain ⟨s, admits⟩ := admits_place b.evaluated checks b.logged published place
  exact ⟨_, _, s, admits, request, opened⟩

/-- The members of one rank commit to one root. -/
theorem common_self (b : History.Batch key params log) (layout : History.Layout key)
    (setup : History.Setup params log) (checks : Checks key) (q : F) : Common b b q q := by
  rintro x y ⟨_, _, h⟩ ⟨_, _, h'⟩
  obtain ⟨_, replay⟩ := setup.replay
  obtain ⟨root, interfaces, _, admits, request, opened⟩ := root_of_bound b layout setup checks h
  obtain ⟨root', interfaces', _, admits', request', opened'⟩ := root_of_bound b layout setup checks h'
  obtain rfl := admits.root_eq b.evaluated checks.header
    (Parent.blockHashes b.evaluated checks.parents.relative layout.judgments replay setup.functional b.logged)
    setup.functional admits'
  obtain rfl := Parent.interface_unique b.evaluated checks.interface checks.header request request'
  exact absorb_functional setup.functional opened opened'

/-- Two ranks have one root if both publish a member with one address. -/
theorem common (b : History.Batch key params log) (b' : History.Batch key' params' log)
    (layout : History.Layout key) (layout' : History.Layout key') (setup : History.Setup params log)
    (setup' : History.Setup params' log) (checks : Checks key) (checks' : Checks key')
    (h : Bound b.w.traces b.events log q id at_ bound) (h' : Bound b'.w.traces b'.events log q' id' at' bound')
    (address : Address.read b.w.traces id = Address.read b'.w.traces id') : Common b b' q q' :=
  Relative.common_root b b' setup h h' address (common_self b layout setup checks q)
    (common_self b' layout' setup' checks' q')

/-- Two requests with one digest read one term, if the ranks publish a member with
one address. -/
theorem term_unique (b : History.Batch key params log) (b' : History.Batch key' params' log)
    (layout : History.Layout key) (layout' : History.Layout key') (setup : History.Setup params log)
    (setup' : History.Setup params' log) (checks : Checks key) (checks' : Checks key')
    (h : Bound b.w.traces b.events log q id at_ bound) (h' : Bound b'.w.traces b'.events log q' id' at' bound')
    (address : Address.read b.w.traces id = Address.read b'.w.traces id') (ids : History.Assignment) {e e' : F}
    (sent : ((136, q :: e :: d), (1 : F)) ∈ b.events) (sent' : ((136, q' :: e' :: d), (1 : F)) ∈ b'.events) :
    readExpr (b.localReader ids) b.w.traces e = readExpr (b'.localReader ids) b'.w.traces e' :=
  Relative.term_unique b b' layout layout' setup setup' checks.relative checks'.relative
    (common b b' layout layout' setup setup' checks checks' h h' address) ids sent sent'

/-- Two rules at one position of one recursor address have the same field count,
constructor address and right side, if the recursors are published at the ranks of
the rules. -/
theorem rule_unique (b : History.Batch key params log) (b' : History.Batch key' params' log)
    (layout : History.Layout key) (layout' : History.Layout key') (setup : History.Setup params log)
    (setup' : History.Setup params' log) (checks : Checks key) (checks' : Checks key') (ids : History.Assignment)
    {recursor recursor' index ctor ctor' count count' rhs rhs' : F}
    (h : ExposedAt b.w.traces b.events log recursor index q ctor count rhs)
    (h' : ExposedAt b'.w.traces b'.events log recursor' index q' ctor' count' rhs')
    (at_rank : Bound b.w.traces b.events log q recursor at_ bound)
    (at_rank' : Bound b'.w.traces b'.events log q' recursor' at' bound')
    (address : Address.read b.w.traces recursor = Address.read b'.w.traces recursor') :
    count = count' ∧ Address.read b.w.traces ctor = Address.read b'.w.traces ctor' ∧
      readExpr (b.localReader ids) b.w.traces rhs = readExpr (b'.localReader ids) b'.w.traces rhs' :=
  Relative.rule_unique b b' layout layout' setup setup' checks.relative checks'.relative
    (common b b' layout layout' setup setup' checks checks' at_rank at_rank' address) ids h h' address

/-- The rule that a row provides on bus 134 is in the interface of its recursor, at
the rank of the row. -/
theorem exposed_of_provided (b : History.Batch key params log) (layout : History.Layout key)
    (setup : History.Setup params log) (checks : Checks key) {recursor index ctor count rhs : F}
    (sent : ((134, [q, recursor, index, ctor, count, rhs]), (-1 : F)) ∈ b.events) :
    ExposedAt b.w.traces b.events log recursor index q ctor count rhs := by
  obtain ⟨_, replay⟩ := setup.replay
  obtain ⟨r, active, _, slot, header, name, type, rules, opens, rule, at_, relative⟩ :=
    RuleFields.rule_in_interface b.evaluated checks.relative.rules checks.relative.members
      layout.judgments.addresses b.logged sent
  have exposed := RuleFields.kind_exposes b.evaluated checks.relative.rules checks.relative.members
    layout.judgments.get checks.relative.sealed layout.privacy replay b.logged active
  rw [slot] at exposed
  exact ⟨_, exposed, header, name, type, rules, opens, rule, at_, relative⟩

/-- Two rows on bus 134 for one position of one recursor address provide the same
rule. The rows may belong to two batches and to two ranks. -/
theorem interface_rule_unique (b : History.Batch key params log) (b' : History.Batch key' params' log)
    (layout : History.Layout key) (layout' : History.Layout key') (setup : History.Setup params log)
    (setup' : History.Setup params' log) (checks : Checks key) (checks' : Checks key') (ids : History.Assignment)
    {recursor recursor' index ctor ctor' count count' rhs rhs' : F}
    (sent : ((134, [q, recursor, index, ctor, count, rhs]), (-1 : F)) ∈ b.events)
    (sent' : ((134, [q', recursor', index, ctor', count', rhs']), (-1 : F)) ∈ b'.events)
    (address : Address.read b.w.traces recursor = Address.read b'.w.traces recursor') :
    count = count' ∧ Address.read b.w.traces ctor = Address.read b'.w.traces ctor' ∧
      readExpr (b.localReader ids) b.w.traces rhs = readExpr (b'.localReader ids) b'.w.traces rhs' := by
  obtain ⟨_, _, own⟩ := Relative.recursor_bound b layout setup checks.relative sent
  obtain ⟨_, _, own'⟩ := Relative.recursor_bound b' layout' setup' checks'.relative sent'
  exact rule_unique b b' layout layout' setup setup' checks checks' ids
    (exposed_of_provided b layout setup checks sent) (exposed_of_provided b' layout' setup' checks' sent')
    own own' address

end VLean.K.Family.Common

#print axioms VLean.K.Family.Common.root_of_bound
#print axioms VLean.K.Family.Common.common_self
#print axioms VLean.K.Family.Common.common
#print axioms VLean.K.Family.Common.term_unique
#print axioms VLean.K.Family.Common.rule_unique
#print axioms VLean.K.Family.Common.interface_rule_unique
