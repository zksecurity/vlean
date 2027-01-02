import Proof.J0.AddressHeader
import Proof.EndToEnd.Readback.Permissions.Names
import Proof.EndToEnd.Readback.Reserved.Catalog.Read
import Proof.EndToEnd.Readback.Reserved.Catalog.Distinct
import Proof.EndToEnd.Readback.Reserved.Address
import Proof.EndToEnd.Readback.Reserved.Names
import Proof.EndToEnd.Readback.Recursors.Assignment
import Proof.K.History.Evidence.Retention

/-! Give the declarations referred to by the reserved records their setup names.
The missing constructor of Lean.Syntax is named only if its address is present. -/
set_option autoImplicit false
namespace VLean.EndToEnd.ReservedNames
open Swirl J0 K Core.Admission Encoder Recursors
open K.History (Assignment Setup Retains)
open K.Slot.Reserved (addressPin addressNode pinDigests_of_replay)
open K.Expressions (blocks blocks_of_absorb)
open ConLeche (Name sorryAxName)
open private stem suffix_prefix from Proof.EndToEnd.Readback.Recursors.Assignment

variable {arena : Nat → Vector F 8} {params : Array F} {log : Log}
  {d d' : J0.Digest} {a : Name}

/-- The permission programs mention six ordinary names not in the setup
catalog. Only assign them when their own schedule was logged. -/
def Requested (arena : Nat → Vector F 8) (log : Log) (d : J0.Digest) (a : Name) : Prop :=
  Wants arena log d a ∨ Permissions.Wants log d a

theorem Requested.stem_of (w : Requested arena log d a) : stem a = true :=
  w.elim Wants.stem_of Permissions.Wants.stem_of

theorem Requested.unique (functional : Functional log) (w : Requested arena log d a)
    (w' : Requested arena log d' a) : d = d' := by
  rcases w with r|h <;> rcases w' with r'|h'
  · exact r.unique functional r'
  · exact (h'.apart r).elim
  · exact (h.apart r').elim
  · exact h.unique functional h'

theorem Requested.read (setup : K.History.Setup params log) (reads : Readable arena log)
    (w : Requested arena log d a) :
    addressName log d = a ∧ ((blocks log d).headD []).take 6 ≠ address![54, 2] :=
  w.elim (reads _ _) (Permissions.readable setup.good setup.functional _ _)

noncomputable def initial (arena : Nat → Vector F 8) (log : Log) (k : Nat) : Name := by
  classical
  exact if h : ∃ a d, Requested arena log d a ∧ addressSlot d = k then
    h.choose else .num .anonymous k

theorem initial_cases (arena : Nat → Vector F 8) (log : Log) (k : Nat) :
    initial arena log k = .num .anonymous k ∨
    ∃ d, Requested arena log d (initial arena log k) ∧ addressSlot d = k := by
  unfold initial
  split
  · rename_i h
    exact .inr h.choose_spec
  · exact .inl rfl

theorem initial_injective (arena : Nat → Vector F 8) (functional : Functional log) :
    Function.Injective (initial arena log) := by
  intro i j eq
  rcases initial_cases arena log i with left|⟨d, left, hi⟩ <;>
    rcases initial_cases arena log j with right|⟨e, right, hj⟩
  · exact (Name.num.inj (left.symm.trans (eq.trans right))).2
  · have stem' := right.stem_of
    rw [← eq, left] at stem'
    cases stem'
  · have stem' := left.stem_of
    rw [eq, right] at stem'
    cases stem'
  · rw [eq] at left
    exact hi.symm.trans ((congrArg addressSlot (left.unique functional right)).trans hj)

noncomputable def base (arena : Nat → Vector F 8) (functional : Functional log) : Base where
  name := initial arena log
  injective := initial_injective arena functional
  apart := by
    intro i j n eq
    rcases initial_cases arena log i with left|⟨_, left, _⟩
    · rw [left] at eq
      cases eq
    · have h := left.stem_of
      rw [eq, stem, suffix_prefix n] at h
      cases h

theorem requested (setup : K.History.Setup params log) (reads : Readable arena log)
    (w : Requested arena log d a) :
    (base arena setup.functional).nameAt log (addressSlot d) = a := by
  have bare : ∀ p c n, Link log p c n → addressSlot c = addressSlot d → False := by
    intro p c n h eq
    cases addressSlot_injective eq
    obtain ⟨_, _, _, _, _, _, _, child⟩ := h
    apply (w.read setup reads).2
    rw [blocks_of_absorb setup.good child]
    rfl
  rw [Base.normal _ bare]
  change initial arena log (addressSlot d) = a
  have yes : ∃ a' d', Requested arena log d' a' ∧ addressSlot d' = addressSlot d := ⟨a, d, w, rfl⟩
  unfold initial
  rw [dite_eq_left yes]
  obtain ⟨e, h, eq⟩ := yes.choose_spec
  cases addressSlot_injective eq
  exact (h.read setup reads).1.symm.trans (w.read setup reads).1

theorem wanted (setup : K.History.Setup params log) (reads : Readable arena log)
    (w : Wants arena log d a) :
    (base arena setup.functional).nameAt log (addressSlot d) = a :=
  requested setup reads (.inl w)

open private apart determines children_different from Proof.EndToEnd.Readback.Reserved.Catalog.Distinct

/-- An optional constructor name cannot be assigned to any other declaration,
even if its address is absent from the log. -/
theorem child_name (functional : Functional log) (i r j : Nat) (a : Name)
    (mem : (r,j,a) ∈ Catalog.children)
    (eq : (base arena functional).nameAt log i = a) :
    ∃ d, Catalog.Child arena log r j d ∧ addressSlot d = i := by
  have item : (r,j,a) ∈ children := List.mem_cons_of_mem _ mem
  have simple' : stem a := List.all_eq_true.mp simple_children _ item
  rcases (base arena functional).cases_name log i with bare|⟨_,_,n,_,_,child⟩
  · have found : initial arena log i = a := bare.symm.trans eq
    rcases initial_cases arena log i with num|⟨d,w,hi⟩
    · rw [← found, num] at simple'
      cases simple'
    rw [found] at w
    rcases w with w | perm
    case inr =>
      exact ((Permissions.names_exact a).mp perm.listed).2.2 (List.mem_map.mpr ⟨_, item, rfl⟩)
        |>.elim
    rcases w with ⟨_,hn,_⟩|⟨s,k,hk,op⟩
    · exact (apart hn item).elim
    have same : (s,k) = (r,j) := determines children_different
      (List.mem_map.mpr ⟨_,hk,rfl⟩) (List.mem_map.mpr ⟨_,item,rfl⟩)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    exact ⟨d,op,hi⟩
  · rw [← eq, child, stem, suffix_prefix n] at simple'
    cases simple'

def Extended (arena : Nat → Vector F 8) (log : Log) (ids : Assignment) : Prop :=
  Catalog.Named arena log ids ∧
  (∀ d, Missing arena log d → ids.name (ids.slot d) = missingName) ∧
  ∀ i r j name, (r,j,name) ∈ Catalog.children → ids.name i = name →
    ∃ d, Catalog.Child arena log r j d ∧ ids.slot d = i

def Follows (arena : Nat → Vector F 8) (log : Log) : Prop :=
  ∀ n name, (n, name) ∈ Catalog.recursors →
    ∃ m parent, ((m,parent) ∈ dependencies ∨ (m,parent) ∈ Catalog.extra) ∧
      name = .str parent "rec" ∧ Link log (arena m).toList (arena n).toList 0

def PermissionNames (log : Log) (ids : Assignment) : Prop :=
  ∀ d a, Permissions.Wants log d a → ids.name (ids.slot d) = a

set_option maxRecDepth 8000 in
private theorem tables_total : names.all (fun e => e.2 != sorryAxName) &&
    children.all (fun e => e.2.2 != sorryAxName) &&
    Permissions.names.all (· != sorryAxName) = true := by
  decide +kernel

theorem Requested.ne_sorry (w : Requested arena log d a) : a ≠ sorryAxName := by
  have total := tables_total
  simp only [Bool.and_eq_true] at total
  obtain ⟨⟨first, second⟩, third⟩ := total
  rcases w with (⟨_, mem, _⟩ | ⟨_, _, mem, _⟩) | listed
  · exact bne_iff_ne.mp (List.all_eq_true.mp first _ mem)
  · exact bne_iff_ne.mp (List.all_eq_true.mp second _ mem)
  · exact bne_iff_ne.mp (List.all_eq_true.mp third _ listed.listed)

/-- `ReservedNames.assign` takes its labels from this function. -/
theorem base_ne_sorry (arena : Nat → Vector F 8) (functional : Functional log) (i : Nat) :
    (base arena functional).nameAt log i ≠ sorryAxName := by
  intro eq
  rcases (base arena functional).cases_name log i with bare | ⟨_, _, n, _, _, child⟩
  · have found : initial arena log i = sorryAxName := bare.symm.trans eq
    rcases initial_cases arena log i with num | ⟨_, w, _⟩
    · rw [found] at num
      cases num
    · exact w.ne_sorry found
  · have simple' : stem sorryAxName = true := by decide
    rw [← eq, child, stem, suffix_prefix n] at simple'
    cases simple'

theorem assign (key : OracleCircuit) (setup : K.History.Setup params log)
    (replay : ExportCore.SetupReplay arena params log) (reads : Readable arena log)
    (links : Follows arena log) :
    ∃ ids : Assignment, ids.slot = addressSlot ∧ Retains key params ids log ∧
      Pins.Named params ids ∧ Linked log ids ∧ Extended arena log ids ∧ PermissionNames log ids ∧
      (∀ i, ids.name i ≠ sorryAxName) := by
  let root := base arena setup.functional
  let seed : Assignment := ⟨addressSlot, root.nameAt log, addressSlot_injective,
    root.injective_nameAt setup.good setup.functional, fun _ _ => True⟩
  let keep := fun ds (_ : Core.Families.Context) =>
    History.Evidence seed log ds ∧ History.Fields seed log ds ∧
    History.RuleHistory key params log seed ds ∧ History.Reuse.Placements key params log seed ds
  refine ⟨{ seed with keep := keep }, rfl, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, base_ne_sorry arena setup.functional⟩
  · exact fun _ _ => ⟨And.imp (History.Evidence.transport rfl)
      (And.imp (History.Fields.transport rfl)
        (And.imp (History.RuleHistory.transport rfl) (History.Reuse.Placements.transport rfl))),
      And.imp (History.Evidence.transport rfl)
      (And.imp (History.Fields.transport rfl)
        (And.imp (History.RuleHistory.transport rfl) (History.Reuse.Placements.transport rfl)))⟩
  · intro i
    exact wanted setup reads (.inl ⟨_, List.mem_append_left _ (covers i), (pinDigests_of_replay replay i.isLt).2⟩)
  · exact fun _ _ _ h => root.recursor setup.good setup.functional h
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact fun n _ h => wanted setup reads (.inl ⟨n, List.mem_append_left _ h, rfl⟩)
    · exact fun n _ h => wanted setup reads (.inl ⟨n, List.mem_append_right _ h, rfl⟩)
    · exact fun r j _ h _ child => wanted setup reads (.inr ⟨r,j,List.mem_cons_of_mem _ h,child⟩)
    · intro n name mem
      obtain ⟨m, parent, target, rfl, link⟩ := links n name mem
      have parentName := wanted setup reads
        (d := (arena m).toList) (a := parent) (.inl ⟨m, List.mem_append.mpr target, rfl⟩)
      exact (root.recursor setup.good setup.functional link).trans
        (congrArg (fun x => Name.str x "rec") parentName)
  · exact fun _ h => wanted setup reads (.inr ⟨9639,0,List.mem_cons_self,h⟩)

  · exact child_name setup.functional
  · exact fun _ _ h => requested setup reads (.inr h)

theorem readable_of_setup (replay : ExportCore.SetupReplay arena params log) (good : ¬Bad log)
    (extra : ∀ i a, (i,a) ∈ Catalog.extra →
      addressName log (arena i).toList = a ∧ ((blocks log (arena i).toList).headD []).take 6 ≠ address![54, 2])
    (child : ∀ r j a, (r,j,a) ∈ Catalog.children → ∀ d, Catalog.Child arena log r j d →
      addressName log d = a ∧ ((blocks log d).headD []).take 6 ≠ address![54, 2]) :
    Readable arena log := by
  intro d a h
  rcases h with ⟨i, mem, rfl⟩|⟨r,j,mem,opened⟩
  · rcases List.mem_append.mp mem with old|new
    · exact read replay good i a old
    · exact extra i a new
  · rcases List.mem_cons.mp mem with first|other
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj first |>.imp_right Prod.mk.inj
      exact syntax_missing replay good opened
    · exact child r j a other d opened

theorem assignment_with_permissions (key : OracleCircuit) (setup : K.History.Setup params log)
    (replay : ExportCore.SetupReplay arena params log) :
    ∃ ids : Assignment, ids.slot = addressSlot ∧ Retains key params ids log ∧
      Pins.Named params ids ∧ Linked log ids ∧ Extended arena log ids ∧ PermissionNames log ids ∧
      (∀ i, ids.name i ≠ sorryAxName) :=
  assign key setup replay (readable_of_setup replay setup.good
    (Catalog.read replay setup.good) (Catalog.read_child replay setup.good))
    (Catalog.links replay setup.good)

theorem assignment_of_setup (key : OracleCircuit) (setup : K.History.Setup params log)
    (replay : ExportCore.SetupReplay arena params log) :
    ∃ ids : Assignment, ids.slot = addressSlot ∧ Retains key params ids log ∧
      Pins.Named params ids ∧ Linked log ids ∧ Extended arena log ids := by
  obtain ⟨ids, slots, retain, named, linked, extended, _⟩ := assignment_with_permissions key setup replay
  exact ⟨ids, slots, retain, named, linked, extended⟩

end VLean.EndToEnd.ReservedNames
