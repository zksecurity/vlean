import Proof.K.History.Evidence.OwnerParent.Count
import Proof.K.History.Evidence.DirectFields
import Proof.K.History.Evidence.StagedFields
import Proof.K.History.Evidence.NestedFields
import Proof.K.History.Direct
import Proof.K.History.NestedPackage
import Proof.K.History.Staged

/-! The constructors that a batch declares itself.

A slot record with a nonzero rank has its source row in the batch. For a
constructor this row is in AIR 212, 214 or 242. Each such row belongs to a
block that the batch decodes: the block of one seal, the block of one direct
header, or the block of one nested header. The constructor is an entry of the
block. The rows also give the pairs and the interface counts of the block, so
the constructor is counted. The block need not be in the history, and nothing
is assumed about its ranks or its judgments. -/
set_option autoImplicit false
namespace VLean.K.History
open Swirl J0 Expressions Core Core.Admission TermAdmission
open Core.Families (Context Block)
open Core.Families.Nested (PublicBlock)
open Family.Parent (PairAt)
open FamilySoundness.NestedPublicSourceCertificate (Fact)
open FamilySoundness.NestedPublicContextFold (foldFacts declFacts familyFacts nestedFacts auxFacts
  blockFacts entryFacts)
open private cases_of_listed from Proof.K.Slot.Kind.Address
open private not_fact from Proof.K.Slot.Kind.Point

variable {key : OracleCircuit} {params : Array F} {log : Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context}

/-- The type that a block publishes at a slot belongs to an entry. -/
theorem entry_of_type {roles : Core.Families.Roles} {B : Block} {i u q : Nat} {ty : VLean.Expr}
    (fact : Fact.type i u ty q ∈ familyFacts roles B) : ∃ e ∈ B.entries, e.constant.index = i := by
  simp only [familyFacts, blockFacts, List.mem_append, List.mem_flatMap] at fact
  rcases fact with ⟨e, mem, own⟩ | ⟨m, _, own⟩
  · refine ⟨e, mem, ?_⟩
    simp only [entryFacts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at own
    rcases own with (((own | own) | own) | own) | own
    · simp_all
    · split at own <;> simp_all
    · simp [Option.bind_eq_some_iff] at own
    · simp [Option.bind_eq_some_iff] at own
    · split at own <;> simp_all
  · simp at own

theorem entry_of_family {B : Block} {i u : Nat} {ty : VLean.Expr}
    (h : GroupedExport.Declared [.family B] i u ty) : ∃ e ∈ B.entries, e.constant.index = i := by
  have fact := h.fact
  simp only [foldFacts, declFacts, List.append_nil] at fact
  exact entry_of_type fact

theorem entry_of_nested {p : PublicBlock} {i u : Nat} {ty : VLean.Expr}
    (h : GroupedExport.Declared [.nested p] i u ty) :
    (∃ e ∈ p.original.entries, e.constant.index = i) ∨ ∃ a ∈ p.auxiliary, a.constant.index = i := by
  have fact := h.fact
  simp only [foldFacts, declFacts, nestedFacts, List.append_nil, List.mem_append] at fact
  rcases fact with aux | own
  · right
    simp only [auxFacts, List.mem_flatMap] at aux
    obtain ⟨a, mem, own⟩ := aux
    refine ⟨a, mem, ?_⟩
    simp_all
  · exact .inl (entry_of_type own)

namespace Batch

/-- The static checks behind the blocks that a batch declares. All of them are
in `PackageChecks`. -/
structure OwnerChecks (key : OracleCircuit) : Prop where
  staged : StagedChecks key
  stagedEvidence : EvidenceChecks key
  direct : Direct.EvidenceChecks key
  nested : NestedChecks key
  fields : FieldChecks key

variable (b : Batch key params log)

/-- **The constructor of a local row.** A slot record at a nonzero rank whose
address has the role of a constructor is counted. -/
theorem counted_of_local (ids : Assignment) (layout : Layout key) (setup : Setup params log)
    (checks : OwnerChecks key)
    {i kind u ty v hv ax rank : F} {tail : List F} {former : Digest} {j : Nat}
    (read : ((7, i :: kind :: u :: ty :: v :: hv :: ax :: rank :: tail), (1 : F)) ∈ b.events)
    (nonzero : rank ≠ 0)
    (pair : PairAt log former (ids.address ((b.localReader ids).slot i)) j) :
    Counted ids log ((b.localReader ids).slot i) := by
  obtain ⟨_, replay⟩ := setup.replay
  have inv := layout.judgments.declarations
  obtain ⟨route, a, r, out, addr, _, origin⟩ := (Slot.owner_of_request b.evaluated inv.owner read).source
    b.evaluated inv.sources replay b.logged setup.good b.producers
  obtain ⟨_, src⟩ := origin.resolve_left fun zero => nonzero zero.1
  have index : (b.localReader ids).slot i = ids.slot (route.entry params r).address := congrArg ids.slot addr
  rw [index] at pair ⊢
  have tag : Slot.Kind.tag log (route.entry params r).address = 54 := by
    obtain ⟨_, _, _, own⟩ := pair
    rw [ids.address_slot] at own
    rw [Slot.Kind.tag, blocks_of_absorb setup.good own]
    rfl
  have families : b.FamilyIds := b.familyIds layout setup checks.nested.identity.names checks.fields.interfaces
  rcases cases_of_listed src.active.listed with fact | single | quot | block
  · exact (not_fact src.listed fact).elim
  · rw [Slot.Kind.point_address_tag b.logged setup.good layout.addresses src.member src.active single] at tag
    simp only [List.mem_cons, List.not_mem_nil, or_false] at single
    rcases single with eq | eq | eq | eq <;> rw [eq] at tag <;> exact absurd tag (by decide)
  · obtain ⟨n, rfl⟩ := Point.Quotient.route_cases src.active.listed quot
    rw [Point.Quotient.entry_address, ← Point.Quotient.member_address replay] at tag
    unfold Point.Quotient.memberPin Point.Quotient.formerPin at tag
    rw [Slot.Kind.quotient_tag replay setup.good] at tag
    exact absurd tag (by decide)
  have here : ((7, cell r.cur route.occurrence :: kind :: u :: ty :: (v :: hv :: ax :: rank :: tail)),
      (1 : F)) ∈ b.events := by rw [src.slot]; exact read
  let x : Package b := ⟨route, a, r, out, kind, u, ty, _, src.member, src.active,
    List.mem_cons_of_mem _ block, here⟩
  have need : x.Needed rank.val := .source rfl (by
    change Slot.SourceRow key params b.events 26 (cell r.cur route.occurrence) [rank] route a r out
    rw [src.slot]; exact src)
  have direct : route.air = 213 ∨ route.air = 214 →
      Counted ids log (ids.slot (route.entry params r).address) := by
    intro air
    obtain ⟨s, serves⟩ := Direct.block_of_package layout setup checks.direct.rules families ids x air
    obtain ⟨e, mem, same⟩ := entry_of_family (serves.seen need (List.mem_singleton_self _))
    change e.constant.index = ids.slot (route.entry params r).address at same
    rw [← same] at pair ⊢
    exact counted_of_entry setup.good (s.evidence layout setup checks.direct)
      (s.fields layout setup checks.direct checks.fields.members checks.fields.recursors).toMemberFields
      (s.bound layout setup checks.direct.rules) mem pair
  simp only [List.mem_cons, List.not_mem_nil, or_false] at block
  rcases block with air | air | air | air
  · have located : LocationChecks key := ⟨checks.staged.assembly.seal_, checks.staged.names⟩
    obtain ⟨_, h, row, _, declared⟩ := b.declared_of_package ids layout setup located x air
    obtain ⟨es, sealed⟩ := b.family_block ids layout setup located row
    obtain ⟨e, mem, same⟩ := entry_of_family (declared sealed (List.mem_singleton_self _))
    change e.constant.index = ids.slot (route.entry params r).address at same
    rw [← same] at pair ⊢
    exact counted_of_entry setup.good (b.staged_evidence ids layout setup checks.stagedEvidence row sealed)
      (b.staged_fields ids layout setup checks.stagedEvidence checks.fields.members
        checks.fields.recursors row sealed).toMemberFields
      (b.family_bound ids layout setup sealed.rows) mem pair
  · exact direct (.inl air)
  · exact direct (.inr air)
  · obtain ⟨_, h, H, _, row, base, _, _, _, declared⟩ :=
      b.nested_publication ids layout setup checks.nested.certificate.formation checks.nested.publication
        x.member x.active air x.read
    have bound := b.nested_bound ids layout setup checks.nested.publication row base
      (b.local_addresses ids) ids.name (fun _ => false)
    rcases entry_of_nested (declared (List.mem_singleton_self _)) with ⟨e, mem, same⟩ | ⟨e, mem, same⟩
    · change e.constant.index = ids.slot (route.entry params r).address at same
      rw [← same] at pair ⊢
      exact counted_of_entry setup.good
        (b.nested_evidence ids layout setup checks.direct.parents row base checks.fields.interfaces
          checks.fields.arities).original
        (b.nested_fields ids layout setup checks.direct.parents row base checks.fields.interfaces
          checks.fields.arities checks.fields.members checks.fields.recursors
          checks.nested.certificate.formation.gates
          checks.nested.certificate.formation.members.members).toMemberFields
        bound.1 mem pair
    · change e.constant.index = ids.slot (route.entry params r).address at same
      rw [← same] at pair
      exact absurd (role_of_pair setup.good pair (bound.2 e mem)) (by decide)

end Batch
end VLean.K.History
