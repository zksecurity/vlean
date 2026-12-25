import Proof.K.History.Groups.Observed
import Proof.K.History.Prior

/-! Characterize the consistency needed of the block-type requests in
one batch. Unpublished groups need only agree at repeated positions. A
group used at a typed slot must be the group declaring that slot. -/
set_option autoImplicit false
namespace VLean.K.History.Groups
open Swirl J0 Core.Admission Core.Families Core.Families.Nested
open K.Nested.Formation.SourceGroup
open TermAdmission (HasType)

variable {key : OracleCircuit} {params : Array F} {log : Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context} {b : Batch key params log} {k root x : Digest}
  {u np count i id : F}

def Consistent (b : Batch key params log) (ids : Assignment) (Γ : Context) : Prop :=
  ∀ {k s y u np n i id t z u' np' n' j id'},
    Observed b k s y u np n i id → Observed b k t z u' np' n' j id' →
    (i = j ∨ HasType Γ ((b.localReader ids).slot id)) → s = t ∧ y = z

theorem Observed.structure_eq (read : Observed b k root x u np count i id)
    (layout : Layout key) (setup : Setup params log) (view : Nested.View.checkInventory key = true) :
    root = k := by
  obtain ⟨_, h⟩ := observed (b := b) layout setup view read.width read.request
  exact (read.address.eq setup.good h.address).1

private def Requested (b : Batch key params log) (k : Digest) (j : Nat) (a : Digest) : Prop :=
  ∃ root x u np count i id, Observed b k root x u np count i id ∧ i.val = j ∧
    Address.read b.w.traces id = a

open Classical in
private noncomputable def atIndex (b : Batch key params log) (ids : Assignment)
    (k : Digest) (j : Nat) : SourceMember :=
  if h : ∃ a, Requested b k j a then ⟨⟨ids.slot h.choose, .anonymous, .bvar 0⟩, 0, []⟩
  else filler

private theorem slot_at (read : Observed b k root x u np count i id)
    (functional : Functional log) (agree : Consistent b ids Γ) :
    (atIndex b ids k i.val).former.index = (b.localReader ids).slot id := by
  have found : ∃ a, Requested b k i.val a := ⟨_,_,_,_,_,_,_,_,read,rfl,rfl⟩
  rw [atIndex, dite_eq_left found]
  obtain ⟨_,_,_,_,_,j,_,other,pos,addr⟩ := found.choose_spec
  cases Fin.ext pos
  obtain ⟨rfl,rfl⟩ := agree read other (.inl rfl)
  exact congrArg ids.slot (addr.symm.trans (other.address.unique functional read.address))

private def Table (b : Batch key params log) (ids : Assignment) (ds : List Declaration)
    (Γ : Context) (k : Digest) (g : SourceGroup) : Prop :=
  ∀ {s y u np count i id}, Observed b k s y u np count i id →
    Answers b ids g u np count i id ∧
      (HasType Γ ((b.localReader ids).slot id) → g ∈ sourceGroups ds)

private theorem table_at (layout : Layout key) (setup : Setup params log)
    (view : Nested.View.checkInventory key = true) (prefixes : checkInventory key = true)
    (interfaces : Slot.FamilyIds.Checks key) (arities : Slot.checkImportArities key = true)
    (old : Admitted ids log ds Γ) (ev : Evidence ids log ds)
    (agree : Consistent b ids Γ) (k : Digest) : ∃ g, Table b ids ds Γ k g := by
  by_cases typed : ∃ s y u np count i id, Observed b k s y u np count i id ∧
      HasType Γ ((b.localReader ids).slot id)
  · obtain ⟨s,y,_,_,_,_,_,read,ty⟩ := typed
    obtain ⟨g, mem, known⟩ := read.prior layout setup interfaces arities old ev ty
    refine ⟨g, ?_⟩
    intro t z u np count i id other
    obtain ⟨rfl,rfl⟩ := agree read other (.inr ty)
    exact ⟨other.answers setup prefixes known, fun _ => mem⟩
  let dims := groupAt log ids.slot (fun _ => False) k
  let members := List.ofFn (fun j : Fin dims.members.length => atIndex b ids k j.val)
  refine ⟨{dims with members}, ?_⟩
  intro s y u np count i id read
  refine ⟨?_, fun ty => (typed ⟨s,y,u,np,count,i,id,read,ty⟩).elim⟩
  cases read.structure_eq layout setup view
  obtain ⟨_, len, opened⟩ := completed_of_request b.evaluated prefixes b.logged read.completed
  obtain ⟨a,p,l⟩ := groupAt_dims (slot := ids.slot) (Group := fun _ => False) setup.good opened.chain
  have size : members.length = count.val := (List.length_ofFn).trans (l.trans len)
  have hi : i.val < members.length := size.symm ▸ read.below
  refine ⟨a,p,size,_,List.getElem?_eq_getElem hi,?_⟩
  simp only [members,List.getElem_ofFn]
  exact slot_at read setup.functional agree

theorem groups_of_consistent (layout : Layout key) (setup : Setup params log)
    (view : Nested.View.checkInventory key = true) (prefixes : checkInventory key = true)
    (interfaces : Slot.FamilyIds.Checks key) (arities : Slot.checkImportArities key = true)
    (old : Admitted ids log ds Γ) (ev : Evidence ids log ds)
    (agree : Consistent b ids Γ) : ∃ roots, b.GroupsAt ids ds Γ roots := by
  choose roots tables using table_at layout setup view prefixes interfaces arities old ev agree
  refine ⟨roots, ?_, ?_⟩
  · intro k u np n i id width sent
    obtain ⟨_, read⟩ := observed (b := b) layout setup view width sent
    exact (tables k read).1
  · intro k u np n i id width sent
    obtain ⟨_, read⟩ := observed (b := b) layout setup view width sent
    exact (tables k read).2

end VLean.K.History.Groups
