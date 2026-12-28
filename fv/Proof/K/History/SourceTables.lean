import Proof.K.History.Origins
import Proof.K.History.Nested

/-! Recover the constructor list of every already admitted family at the
start of a nested block. Missing families are needed only to interpret
constructor positions in other parts of the batch. -/

set_option autoImplicit false
namespace VLean.K.History

open Swirl Core Core.Families Core.Admission Core.Families.Nested Core.Families.Nested.PublicCheck
open K.Nested
open K.Nested.Formation
open FamilySoundness.NestedSourceEnv (Origin)
open TermAdmission (HasType)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context} {i j np ni nc flag : Nat}
  {g : SourceGroup} {m : SourceMember} {c : Constant}

structure AtFormer (ds : List Declaration) (i : Nat) (g : SourceGroup)
    (m : SourceMember) : Prop where
  group : g ∈ sourceGroups ds
  member : m ∈ g.members
  index : m.former.index = i

theorem AtFormer.unique (ok : Admits ds Γ) (h : AtFormer ds i g m)
    {g' : SourceGroup} {m' : SourceMember} (other : AtFormer ds i g' m') :
    g = g' ∧ m = m' :=
  SourceEntry.former.inj (Sources.family_unique ok
    (Sources.former_valid ok h.group h.member) (Sources.former_valid ok other.group other.member)
    trivial trivial (h.index.trans other.index.symm))

theorem AtFormer.typed (ok : Admits ds Γ) (h : AtFormer ds i g m) :
    ∃ q, Γ.1.constType i g.numUniverses m.former.type q := by
  rw [← h.index]
  exact (Sources.former_valid ok h.group h.member).1

private theorem from_member {B : Block} {x : Families.Member} (orig : Origin ds B)
    (inside : x ∈ B.members) (eq : x.former.index = i) :
    AtFormer ds i (SourceGroup.ofBlock B)
      ⟨x.former, x.numIndices, x.ctors.map (·.toConstant)⟩ where
  group := by
    rcases orig with ordinary | ⟨p, nested, rfl⟩
    · exact List.mem_filterMap.mpr ⟨_, ordinary, rfl⟩
    · exact List.mem_filterMap.mpr ⟨_, nested, rfl⟩
  member := List.mem_map.mpr ⟨x, inside, rfl⟩
  index := eq

theorem Origins.inductive_entry (h : Origins ds Γ) (data : Γ.2.indData i np ni nc flag) :
    ∃ g m, AtFormer ds i g m ∧ np = g.numParams ∧ ni = m.numIndices ∧
      nc = m.ctors.length ∧ flag = g.recursive.toNat := by
  obtain ⟨B, origin, x, inside, same, a, b, count, f⟩ := h.ind data
  exact ⟨_, _, from_member origin inside same, a, b, by simp [count], f⟩

theorem Origins.constructor_entry (h : Origins ds Γ) {k : Nat} (data : Γ.2.ctorOf k i j) :
    ∃ g m, AtFormer ds i g m ∧ ∃ c, m.ctors[j]? = some c ∧ c.index = k := by
  obtain ⟨B, origin, x, inside, y, found, parent, same⟩ := h.ctor data
  refine ⟨_, _, from_member origin inside parent, y.toConstant, ?_, same⟩
  exact List.getElem?_map.trans (by rw [found]; rfl)

private def Known (ds : List Declaration) (i : Nat) : Prop := ∃ g m, AtFormer ds i g m

private noncomputable def familyAt (ds : List Declaration) (i : Nat) (h : Known ds i) :
    SourceGroup × SourceMember := ⟨h.choose, h.choose_spec.choose⟩

private theorem familyAt_ok (h : Known ds i) :
    AtFormer ds i (familyAt ds i h).1 (familyAt ds i h).2 :=
  h.choose_spec.choose_spec

noncomputable def constructorsAt (ds : List Declaration) (other : Nat → List Constant)
    (i : Nat) : List Constant := by
  classical
  exact if h : Known ds i then (familyAt ds i h).2.ctors else other i

noncomputable def parametersAt (ds : List Declaration) (i : Nat) : Nat := by
  classical
  exact if h : Known ds i then (familyAt ds i h).1.numParams else 0

theorem AtFormer.lists (ok : Admits ds Γ) (h : AtFormer ds i g m)
    (other : Nat → List Constant) :
    constructorsAt ds other i = m.ctors ∧ parametersAt ds i = g.numParams := by
  have known : Known ds i := ⟨g, m, h⟩
  obtain ⟨grp, mem⟩ := AtFormer.unique ok (familyAt_ok known) h
  simp only [constructorsAt, parametersAt, dite_eq_left known, grp, mem, and_self]

namespace Batch
variable (b : Batch key params log) {arity : Nat → Nat}
  {other : Nat → List Constant} {roots : J0.Digest → SourceGroup}

local notation "d" => (b.localReader ids)

theorem prior_positions (ok : Admitted ids log ds Γ)
    (records : b.Metadata ids Γ (temporary Γ ids params log arity))
    (base : View.CtorPositions b.events d other) :
    View.CtorPositions b.events d (constructorsAt ds other) := by
  intro k p ord read
  by_cases known : Known ds ((d).slot p)
  · obtain ⟨g, m, atP⟩ := known
    obtain ⟨_, typed⟩ := atP.typed ok.reaches
    have link := records.ctorOf read (.inr ⟨_, _, _, typed⟩)
    obtain ⟨_, _, atQ, c, found, eq⟩ := (origins_of_admits ok.reaches).constructor_entry link
    exact ⟨c, by rw [(atQ.lists ok.reaches other).1]; exact found, eq⟩
  · rw [constructorsAt, dite_eq_right known]
    exact base read

/-- Only group membership for an already typed member has to be read from
the committed block root. The member data then follow from the history. -/
theorem source_tables (ok : Admitted ids log ds Γ)
    (records : b.Metadata ids Γ (temporary Γ ids params log arity))
    (base : View.CtorPositions b.events d other)
    (blocks : View.BlockMembers b.events d roots)
    (prior : ∀ {root u np count i id}, root.length = 8 →
      ((249, View.blockMessage root u np count i id), (1 : F)) ∈ b.events →
      HasType Γ ((d).slot id) → roots root ∈ sourceGroups ds) :
    View.SourceTables b.events d Γ roots (sourceGroups ds) (constructorsAt ds other) := by
  refine ⟨blocks, b.prior_positions ok records base, prior, ?_, ?_⟩
  · intro root u p count j id m width sent typed found index
    have entry : AtFormer ds ((d).slot id) (roots root) m :=
      ⟨prior width sent typed, List.mem_of_getElem? found, index⟩
    obtain ⟨_, ty⟩ := entry.typed ok.reaches
    refine ⟨(entry.lists ok.reaches other).1, fun _ _ _ h => (Sources.type_unique ok.reaches h ty).2, ?_⟩
    intro ni nc flag rank read
    obtain ⟨_, _, same, _, i, n, f⟩ :=
      (origins_of_admits ok.reaches).inductive_entry (records.indData read typed)
    obtain ⟨rfl, rfl⟩ := same.unique ok.reaches entry
    exact ⟨i, n, f⟩
  · intro id parent j ctor read found n t q ty
    have link := records.ctorOf read (.inl ⟨_, _, _, ty⟩)
    obtain ⟨g, m, entry, x, hit, eq⟩ := (origins_of_admits ok.reaches).constructor_entry link
    rw [(entry.lists ok.reaches other).1, hit] at found
    obtain rfl := Option.some.inj found
    obtain ⟨_, valid⟩ := Sources.ctor_valid ok.reaches entry.group entry.member hit
    obtain ⟨_, value⟩ := valid.1
    rw [← eq] at ty
    exact (Sources.type_unique ok.reaches ty value).2

/-- Visibility at the time the source group is used. Reads for declarations
installed later in this batch need not have entries in the old history. -/
structure SourceRanks (ids : Assignment) (Γ : Context) (first : F) : Prop where
  ind : ∀ {i np ni nc flag rank}, Gates.Sent b.events 84 [i, np, ni, nc, flag, rank] →
    rank.val < first.val → HasType Γ ((b.localReader ids).slot i)
  ctor : ∀ {i np nf rank}, Gates.Sent b.events 85 [i, np, nf, rank] →
    rank.val < first.val → HasType Γ ((b.localReader ids).slot i)

theorem source_auxiliary {block first : F} (ok : Admitted ids log ds Γ)
    (records : b.Metadata ids Γ (temporary Γ ids params log arity))
    (base : View.CtorPositions b.events d other) (visible : b.SourceRanks ids Γ first) :
    Gates.SourceReads b.events d Γ (sourceGroups ds) (constructorsAt ds other)
      (parametersAt ds) block first := by
  refine ⟨?_, b.prior_positions ok records base, ?_⟩
  · intro a id np ni nc flag rank _ sent lt
    have typed := visible.ind sent lt
    obtain ⟨g, m, entry, pars, _, count, _⟩ :=
      (origins_of_admits ok.reaches).inductive_entry (records.indData sent typed)
    obtain ⟨ctors, pre⟩ := entry.lists ok.reaches other
    exact ⟨pars.trans pre.symm, g, entry.group, m, entry.member, entry.index, ctors.symm,
      pars.symm, count.symm⟩
  · intro a m np nc id n nf rank _ _ sent lt
    exact ⟨_, records.ctorData sent (visible.ctor sent lt)⟩

end Batch
end VLean.K.History
