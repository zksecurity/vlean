import Proof.K.History.Evidence.Columns
import Proof.K.History.SourceTables
import Proof.K.Nested.Formation.SourceGroup.Row
import Proof.K.Nested.Formation.SourceGroup.Groups

/-! A source lookup at a typed slot fixes an actual group of the history.
The group is recovered from the declaration of that slot, without any
uniqueness assumption on all the structural roots of the history. -/
set_option autoImplicit false
namespace VLean.K.History.Groups
open Swirl J0 Core.Admission Core.Families Core.Families.Nested
open K.Nested.Formation.SourceGroup
open TermAdmission (HasType)
open private from_member from Proof.K.History.SourceTables

variable {key : OracleCircuit} {params : Array F} {log : Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context} {b : Batch key params log} {k root x : Digest}
  {u np count i id : F}

/-- The public request at a bound root, its local slot, and the two roots
that the bound root hashes. -/
structure Observed (b : Batch key params log) (k root x : Digest) (u np count i id : F) : Prop where
  width : k.length = 8
  request : ((249, Nested.View.blockMessage k u np count i id), (1 : F)) ∈ b.events
  bound : Hash log 58 [root, x] k
  completed : ((250, [u, np, count, count] ++ root), (1 : F)) ∈ b.events
  slot : ∃ tail, ((7, id :: 4 :: u :: tail), (1 : F)) ∈ b.events
  address : MemberAddress log root x i (Address.read b.w.traces id)
  below : i.val < count.val

theorem observed (layout : Layout key) (setup : Setup params log)
    (view : Nested.View.checkInventory key = true)
    (width : k.length = 8)
    (request : ((249, Nested.View.blockMessage k u np count i id), (1 : F)) ∈ b.events) :
    ∃ root x, Observed b k root x u np count i id := by
  obtain ⟨_, replay⟩ := setup.replay
  have row := blockType_opens_of_replay b.evaluated view replay b.logged width request
  obtain ⟨root, x, a, bound, completed, member, read⟩ := row.opened
  have eq := Address.read_address b.evaluated layout.judgments.addresses read
  exact ⟨root, x, width, request, bound, completed, row.slot, eq.symm ▸ member, row.below⟩

def Prior (ids : Assignment) (log : Log) (ds : List Declaration) (root x : Digest) : Prop :=
  ∃ g ∈ sourceGroups ds, Rooted log ids.slot g root x

theorem Observed.prior (read : Observed b k root x u np count i id)
    (layout : Layout key) (setup : Setup params log)
    (interfaces : Slot.FamilyIds.Checks key) (arities : Slot.checkImportArities key = true)
    (old : Admitted ids log ds Γ) (ev : Evidence ids log ds)
    (typed : HasType Γ ((b.localReader ids).slot id)) : Prior ids log ds root x := by
  obtain ⟨_, sent⟩ := read.slot
  obtain ⟨B, origin, m, inside, eq⟩ :=
    (b.column layout setup interfaces arities old sent (by decide) typed).former rfl
  have entry := from_member origin inside eq
  obtain ⟨s, y, h⟩ := ev.rooted entry.group
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp entry.member
  obtain ⟨l, a, _, who, address⟩ := h.members hj
  have same : a = Address.read b.w.traces id := ids.distinct (address.symm.trans entry.index)
  subst a
  obtain ⟨rfl, rfl, _⟩ := who.eq setup.good read.address
  exact ⟨_, entry.group, h⟩

def Answers (b : Batch key params log) (ids : Assignment) (g : SourceGroup)
    (u np count i id : F) : Prop :=
  g.numUniverses = u.val ∧ g.numParams = np.val ∧ g.members.length = count.val ∧
    ∃ m, g.members[i.val]? = some m ∧ m.former.index = (b.localReader ids).slot id

theorem Observed.answers (read : Observed b k root x u np count i id)
    (setup : Setup params log) (prefixes : checkInventory key = true)
    {g : SourceGroup} (known : Rooted log ids.slot g root x) :
    Answers b ids g u np count i id := by
  obtain ⟨_, len, opened⟩ := completed_of_request b.evaluated prefixes b.logged read.completed
  obtain ⟨arity, pars, size⟩ := known.dims setup.good opened.chain
  have eq := size.trans len
  have hi : i.val < g.members.length := eq.symm ▸ read.below
  have pos := List.getElem?_eq_getElem hi
  obtain ⟨v,a,idx,address,slot⟩ := known.members pos
  cases Fin.ext idx
  cases address.unique setup.functional read.address
  exact ⟨arity,pars,eq,_,pos,slot⟩

end VLean.K.History.Groups
