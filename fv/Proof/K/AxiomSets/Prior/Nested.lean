import Proof.K.AxiomSets.Prior.Nested.Rows
import Proof.K.AxiomSets.Prior.Staged.Terms

/-! Every constant in a nested block has a slot record of a smaller final rank
in the same batch, or is a constant of the block itself. This is
`point_references_prior` for the types and the computation rules of a
certified header row.

The certificate infers the type of each member, constructor and recursor, and
the right side of each rule. An inference reads its constants from the view of
the certificate, and this view contains only slots that are complete before the
first rank and the entries of the header tables. The gates of the certificate
release the loops over all entries, so no entry is left out.

The rows give all of this. There is no premise about the admission history,
about the meaning of the certificate, or about the scope of imported judgments:
bus 253 has no import. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets
open Swirl Core.Families Core.Families.Nested Expressions
open Judgment.Application (Store)
open K.Nested
open K.Nested.Header (Row Recovers hdr)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {b : History.Batch key params log}
  {ids : History.Assignment} {H : Header.Tables} {r : Frame} {j : Nat}

namespace Prior.Nested

/-- A closed term that the certificate infers refers only to known slots. -/
private theorem inferred_references (layout : History.Layout key) (setup : History.Setup params log)
    (checks : History.Batch.PackageChecks key)
    (row : Row key params b.w.publicValues b.w.traces b.events hdr j r)
    (base : Recovers key params b.w.publicValues b.w.traces b.events r H)
    (certified : Publication.Certified b.events r) {e : F}
    (closed : (readExpr (b.localReader ids) b.w.traces e).fvb = 0)
    (typed : Inferred b.events (cell r.cur 56) (cell r.cur 80) e) :
    TermAdmission.References (Known b ids H r) (readExpr (b.localReader ids) b.w.traces e) := by
  have facts := b.store ids layout setup
  have typing := checks.nested.certificate.formation.members.typing
  obtain ⟨_, _, _, sent⟩ := typed
  exact TermAdmission.references_mono
    (fun i viewed => known_of_viewed layout setup checks row base certified viewed)
    (references_of_infer ⟨b.evaluated, layout.judgments.expressions, layout.judgments.arrays, facts.agrees⟩
      facts.level facts.levels typing.inference typing.infer closed sent)

/-- The same for a term that enters with instantiated universe parameters. -/
private theorem instantiated_references (layout : History.Layout key) (setup : History.Setup params log)
    (checks : History.Batch.PackageChecks key)
    (row : Row key params b.w.publicValues b.w.traces b.events hdr j r)
    (base : Recovers key params b.w.publicValues b.w.traces b.events r H)
    (certified : Publication.Certified b.events r) {e us out : F}
    (closed : (readExpr (b.localReader ids) b.w.traces e).fvb = 0)
    (inst : ((174, [e, us, out]), (1 : F)) ∈ b.events)
    (typed : Inferred b.events (cell r.cur 56) (cell r.cur 80) out) :
    TermAdmission.References (Known b ids H r) (readExpr (b.localReader ids) b.w.traces e) := by
  have facts := b.store ids layout setup
  have store : Store key params b.w.publicValues b.w.heights b.w.traces b.events (b.localReader ids) :=
    ⟨b.evaluated, layout.judgments.expressions, layout.judgments.arrays, facts.agrees⟩
  have helpers := checks.nested.certificate.formation.members.typing.inference
  have same := Typing.withLevels_eq facts.level facts.levels
  have shape := Substitution.npLInst_of_request (d := b.localReader ids) (same.symm ▸ store) helpers.levels
    helpers.get helpers.levelConcat helpers.levelSubst helpers.levelArray helpers.levelExpr inst
  simp only [Substitution.readTerm, same] at shape
  have refs := inferred_references layout setup checks row base certified
    (by rw [shape, fvb_subst]; exact closed) typed
  rw [shape] at refs
  exact references_of_subst _ refs

end Prior.Nested

open Prior.Nested

/-- **The references of a nested block.** Each constant and each projection
owner in a type or in the right side of a rule has a slot record of final rank
below the last rank of the certificate, or is a constant of the block. -/
theorem nested_references (layout : History.Layout key) (setup : History.Setup params log)
    (checks : History.Batch.PackageChecks key)
    (row : Row key params b.w.publicValues b.w.traces b.events hdr j r)
    (base : Recovers key params b.w.publicValues b.w.traces b.events r H) :
    let p := b.nestedBlock ids H r
    let P (i : Nat) := Prior b ids (cell r.cur 167).val i ∨ ∃ x ∈ p.constants, x.index = i
    (∀ x ∈ p.constants, TermAdmission.References P x.type) ∧
      ∀ t ∈ p.recursors, ∀ q ∈ t.rules, TermAdmission.References P q.rhs := by
  have inv := layout.judgments
  have facts := b.store ids layout setup
  have store : Store key params b.w.publicValues b.w.heights b.w.traces b.events (b.localReader ids) :=
    ⟨b.evaluated, inv.expressions, inv.arrays, facts.agrees⟩
  have formation := checks.nested.certificate.formation
  have header := Publication.header_checked checks.parents.publication
  have pos : 0 < H.members.length := by
    rw [base.members_length]
    exact (Header.header_facts store row).members_pos
  have certified := (b.nested_published ids layout setup row base checks.parents.publication
    (.former (i := ofNat 0) (x := H.members[0]) (List.getElem?_eq_getElem pos))).certified
  have gates := Gates.released_of_certified b.evaluated formation.gates header row certified.certificate
  obtain ⟨types, recursors⟩ := Formation.Syntax.bounds_of_header store formation.tables facts.levels
    ids.name (fun _ => false) row base
  refine ⟨fun x mem => ?_, fun t listed q ruled => ?_⟩
  · -- the type of a constant
    have closed : x.type.fvb = 0 := by
      rcases List.mem_append.mp mem with own | aux
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp own
        rcases List.mem_append.mp he with other | recursor
        · exact (types e other).2.1
        · obtain ⟨⟨m, i⟩, hit, rfl⟩ := List.mem_map.mp recursor
          exact (recursors ⟨m.recursor, _, _⟩ (List.mem_append_left _ (List.mem_map_of_mem
            (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hit))))).1.2.1
      · obtain ⟨t, listed, rfl⟩ := List.mem_map.mp aux
        exact (recursors t (List.mem_append_right _ listed)).1.2.1
    obtain ⟨_, _, _, _, _, _, _, entry, type⟩ := entry_of_constant ids.name (fun _ => false) base mem
    rw [type] at closed ⊢
    cases entry with
    | former at_ =>
      exact instantiated_references layout setup checks row base certified closed
        (Header.member_facts store header inv.get facts.levels row base at_).instantiated
        (member_inferred b.evaluated header row base formation.members.members gates at_)
    | ctor at_ ctorAt =>
      exact instantiated_references layout setup checks row base certified closed
        (Header.ctor_facts b.evaluated header row base at_ ctorAt).instantiated
        (ctor_inferred b.evaluated header row base formation.members.members gates at_ ctorAt)
    | recursor at_ =>
      exact inferred_references layout setup checks row base certified closed
        (recursor_inferred b.evaluated header row base formation.recursor gates at_)
  · -- the right side of a rule
    have closed := (recursors t listed).2 q ruled |>.2.1
    have all := Header.publicBlock_recursors ids.name (fun _ => false) store header inv.get facts.levels row base
    change t ∈ (H.publicBlock (b.localReader ids) b.w.traces r ids.name (fun _ => false)).recursors at listed
    rw [all] at listed
    obtain ⟨x, among, rfl⟩ := List.mem_map.mp listed
    obtain ⟨y, member, rfl⟩ := List.mem_map.mp ruled
    obtain ⟨i, recAt⟩ := List.getElem?_of_mem among
    obtain ⟨n, ruleAt⟩ := List.getElem?_of_mem member
    have index : (ofNat i).val = i := Header.val_ofNat (i := cell r.cur 124) (by
      rw [← base.recs_length]
      exact (List.getElem?_eq_some_iff.mp recAt).1)
    obtain ⟨count, len, _⟩ := (base.recs recAt).row
    have ordinal : (ofNat n).val = n := Header.val_ofNat (i := count) (by
      rw [len]
      exact (List.getElem?_eq_some_iff.mp ruleAt).1)
    exact inferred_references layout setup checks row base certified closed
      (rule_inferred b.evaluated header row base formation.recursor gates (i := ofNat i) (n := ofNat n)
        (by rwa [index]) (by rwa [ordinal]))

/-- **The types and the rules of a nested block** mention only constants of
smaller final rank and constants of the block. `Kept` does not cover the owners
of projections, for which see `nested_references`. -/
theorem nested_kept (layout : History.Layout key) (setup : History.Setup params log)
    (checks : History.Batch.PackageChecks key)
    (row : Row key params b.w.publicValues b.w.traces b.events hdr j r)
    (base : Recovers key params b.w.publicValues b.w.traces b.events r H) :
    let p := b.nestedBlock ids H r
    let P (i : Nat) := Prior b ids (cell r.cur 167).val i ∨ ∃ x ∈ p.constants, x.index = i
    (∀ x ∈ p.constants, CoreSoundness.Locality.Kept P x.type) ∧
      ∀ t ∈ p.recursors, ∀ q ∈ t.rules, CoreSoundness.Locality.Kept P q.rhs := by
  obtain ⟨types, rules⟩ := nested_references (ids := ids) layout setup checks row base
  exact ⟨fun x mem => Prior.Staged.kept_of_references (types x mem),
    fun t listed q ruled => Prior.Staged.kept_of_references (rules t listed q ruled)⟩

end VLean.K.AxiomSets

#print axioms VLean.K.AxiomSets.nested_references
#print axioms VLean.K.AxiomSets.nested_kept
