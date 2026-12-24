import Proof.K.GroupedExport.Opening
import Proof.K.Judgment.Fact
import Proof.Families.NestedPublicContextFold

/-! A block member's export supplies only its type. The interface has no
fact header and no definition header, so the judgment and value cases
of an import are empty. The type case reads the row's own arity and the
expression whose digest the interface absorbs. -/

set_option autoImplicit false
namespace VLean.K.GroupedExport
open Swirl J0 Expressions ExportCore

variable {log : Log} {events : List Event} {traces : List (Option Trace)} {d : Decoders}
  {refs : References} {Γ : Core.Families.Context} {e : Entry} {arity typeIndex : F}

/-- The exported interface is that of an inductive type, a constructor
or a recursor. Its header holds `arity`, and its type is the digest of
the expression stored at `typeIndex` in this batch. -/
def Tagged (tag : F) (log : Log) (events : List Event) (info : Digest) (arity typeIndex : F) : Prop :=
  ∃ (type : Digest), tag ∈ ([68, 69, 70] : List F) ∧
    Opening log info tag arity type ∧ ((29, typeIndex :: type), (1 : F)) ∈ events

def Member (log : Log) (events : List Event) (info : Digest) (arity typeIndex : F) : Prop :=
  ∃ tag, Tagged tag log events info arity typeIndex

/-- The real type opening of the exported INFO digest. -/
theorem Member.typeOpening {info : Digest} (member : Member log events info arity typeIndex) :
    ∃ type, Slot.TypeOpening log info arity type ∧
      ((29, typeIndex :: type), (1 : F)) ∈ events := by
  obtain ⟨tag, type, kind, opening, hash⟩ := member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at kind
  exact ⟨type, opening.typeOpening (by rcases kind with rfl | rfl | rfl <;> decide), hash⟩

theorem Member.no_value {info ty value : Digest} {n : F} (good : ¬Bad log)
    (member : Member log events info arity typeIndex) :
    ¬Slot.ValueOpening log info n ty value := by
  obtain ⟨tag, type, kind, opening, _⟩ := member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at kind
  exact opening.no_value good (by rcases kind with rfl | rfl | rfl <;> decide)

/-- The hypothesis concerns the member's local syntax. The conclusion
is about the same declaration in any importing batch. -/
theorem Member.entryMeaning (member : Member log events e.info arity typeIndex)
    (good : ¬Bad log) (external : OpenExpr.ExternalReads d refs log traces events)
    (ty : Γ.1.constType (refs.slot e.address) arity.val (readExpr d traces typeIndex) 0) :
    Judgment.EntryMeaning Γ refs log e := by
  obtain ⟨type, typed, hash⟩ := member.typeOpening
  constructor
  · intro header
    exact (Judgment.fact_has_no_type good header typed).elim
  · intro n digest opened
    obtain ⟨rfl, rfl⟩ := opened.unique good typed
    rw [(external.closed hash).eq]
    exact ty
  · intro n t value opened
    exact (member.no_value good opened).elim

open Core.Admission FamilySoundness.NestedPublicContextFold
open FamilySoundness.NestedPublicSourceCertificate (Fact)

theorem family_type {prior : List Declaration} {b : Core.Families.Block}
    {x : Core.Families.Entry} (declared : Declaration.family b ∈ prior) (entry : x ∈ b.entries) :
    Fact.type x.constant.index x.universes x.constant.type 0 ∈ foldFacts prior := by
  induction prior with
  | nil => contradiction
  | cons head tail ih =>
    rw [foldFacts]
    rcases List.mem_cons.mp declared with rfl | old
    · refine List.mem_append_left _ ?_
      simp only [declFacts, familyFacts, List.mem_append, List.mem_flatMap]
      exact Or.inl ⟨x, entry, by simp [entryFacts]⟩
    · exact List.mem_append_right _ (ih old)

theorem nested_type {prior : List Declaration} {p : Core.Families.Nested.PublicBlock}
    {x : Core.Families.Entry} (declared : Declaration.nested p ∈ prior)
    (entry : x ∈ p.original.entries) :
    Fact.type x.constant.index x.universes x.constant.type 0 ∈ foldFacts prior := by
  induction prior with
  | nil => contradiction
  | cons head tail ih =>
    rw [foldFacts]
    rcases List.mem_cons.mp declared with rfl | old
    · refine List.mem_append_left _ ?_
      simp only [declFacts, nestedFacts, List.mem_append]
      refine Or.inr ?_
      simp only [familyFacts, List.mem_append, List.mem_flatMap]
      exact Or.inl ⟨x, entry, by simp [entryFacts]⟩
    · exact List.mem_append_right _ (ih old)

theorem auxiliary_type {prior : List Declaration} {p : Core.Families.Nested.PublicBlock}
    {x : Core.Families.Nested.RecursorRecord} (declared : Declaration.nested p ∈ prior)
    (entry : x ∈ p.auxiliary) :
    Fact.type x.constant.index (p.original.numUniverses + p.original.large.toNat)
      x.constant.type 0 ∈ foldFacts prior := by
  induction prior with
  | nil => contradiction
  | cons head tail ih =>
    rw [foldFacts]
    rcases List.mem_cons.mp declared with rfl | old
    · refine List.mem_append_left _ ?_
      simp only [declFacts, nestedFacts, auxFacts, List.mem_append, List.mem_flatMap]
      exact Or.inl ⟨x, entry, by simp⟩
    · exact List.mem_append_right _ (ih old)

/-- The ways an admitted history declares a block member at a slot with
a universe arity and a type: as an entry of a family, as an entry of the
original block of a nested declaration, as one of its auxiliary
recursors, or through the type fact that any of these publishes. -/
inductive Declared (prior : List Declaration) (slot universes : Nat) (type : VLean.Expr) :
    Prop where
  | family (b : Core.Families.Block) (x : Core.Families.Entry)
      (declared : Declaration.family b ∈ prior) (entry : x ∈ b.entries)
      (index : x.constant.index = slot) (arity : x.universes = universes)
      (ty : x.constant.type = type)
  | nested (p : Core.Families.Nested.PublicBlock) (x : Core.Families.Entry)
      (declared : Declaration.nested p ∈ prior) (entry : x ∈ p.original.entries)
      (index : x.constant.index = slot) (arity : x.universes = universes)
      (ty : x.constant.type = type)
  | auxiliary (p : Core.Families.Nested.PublicBlock) (x : Core.Families.Nested.RecursorRecord)
      (declared : Declaration.nested p ∈ prior) (entry : x ∈ p.auxiliary)
      (index : x.constant.index = slot)
      (arity : p.original.numUniverses + p.original.large.toNat = universes)
      (ty : x.constant.type = type)
  | published (fact : Fact.type slot universes type 0 ∈ foldFacts prior)

theorem Declared.fact {prior : List Declaration} {slot universes : Nat} {type : VLean.Expr}
    (declared : Declared prior slot universes type) :
    Fact.type slot universes type 0 ∈ foldFacts prior := by
  cases declared with
  | family b x mem entry index arity ty =>
    subst index arity ty
    exact family_type mem entry
  | nested p x mem entry index arity ty =>
    subst index arity ty
    exact nested_type mem entry
  | auxiliary p x mem entry index arity ty =>
    subst index arity ty
    exact auxiliary_type mem entry
  | published fact => exact fact

/-- Reuse the published facts of the whole admitted history. The block
may have been published many steps before this export. -/
theorem Member.entryMeaning_of_admits {prior : List Declaration}
    (member : Member log events e.info arity typeIndex)
    (good : ¬Bad log) (external : OpenExpr.ExternalReads d refs log traces events)
    (history : Admits prior Γ)
    (declared : Declared prior (refs.slot e.address) arity.val (readExpr d traces typeIndex)) :
    Judgment.EntryMeaning Γ refs log e :=
  member.entryMeaning good external ((admits_inv history).1 _ declared.fact)

variable {key : OracleCircuit} {route : Route} {a : Air} {params : Array F} {r : Frame}
  {out : List Event} {bus : Nat} {occurrence : F} {core : Digest} {p : Plan}

/-- A closed provider exports the member whose arity and type index are
in the planned columns of its row. -/
theorem member_of_closed (checked : checkInterfaces key = true) (airMem : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (planned : plan route.air route.register = some p) (closed : p.closes route = true)
    (compress : UnitCompressLogged log events) :
    Tagged p.tag log events (route.entry params r).info (cell r.cur p.arity)
      (cell r.cur p.typeIndex) :=
  ⟨rowDigest r p.typeDigest, plan_tag planned,
    opening_of_provider checked airMem provider planned closed compress,
    (head_of_provider checked airMem provider planned compress).hash⟩

/-- The export of an inductive type, of a constructor, or of the recursor
of a family without constructors, for a member declared by the history. -/
theorem entryMeaning_of_closed {prior : List Declaration}
    (checked : checkInterfaces key = true) (airMem : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (planned : plan route.air route.register = some p) (closed : p.closes route = true)
    (compress : UnitCompressLogged log events) (good : ¬Bad log)
    (external : OpenExpr.ExternalReads d refs log traces events)
    (history : Admits prior Γ)
    (declared : Declared prior (refs.slot (route.entry params r).address)
      (cell r.cur p.arity).val (readExpr d traces (cell r.cur p.typeIndex))) :
    Judgment.EntryMeaning Γ refs log (route.entry params r) :=
  Member.entryMeaning_of_admits ⟨_, member_of_closed checked airMem provider planned closed compress⟩
    good external history declared

end VLean.K.GroupedExport
