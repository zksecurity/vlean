import Proof.K.AxiomSets.Prior.Nested
import Proof.EndToEnd.Selection.Nested.Paid.Infer

/-! The literals in the types and the computation rules of a nested block are
paid in each context that pays for the literal requests of its certificate.

The certificate infers the type of each constant and the right side of each
rule, as in `K.AxiomSets.nested_references`. The inference of a literal
requests its slot on bus 248 for the block and the first rank of the
certificate. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested
open Swirl Core.Families Core.Families.Nested
open K K.Expressions K.Nested
open K.Judgment.Application (Store)
open K.Nested.Header (Row Recovers hdr)
open K.AxiomSets.Prior.Nested (Inferred member_inferred ctor_inferred recursor_inferred rule_inferred
  entry_of_constant fvb_subst)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {b : History.Batch key params log}
  {ids : History.Assignment} {H : Header.Tables} {r : Frame} {j : Nat} {Δ : Core.Families.Context}

namespace Paid

/-- A closed term that the certificate infers is safe. -/
private theorem inferred (layout : History.Layout key) (setup : History.Setup params log)
    (checks : History.Batch.PackageChecks key)
    (nat : ∀ id, ((248, [cell r.cur 56, cell r.cur 80, 0, id]), (1 : F)) ∈ b.events → Literal.NatPaid Δ.1)
    (str : ∀ id, ((248, [cell r.cur 56, cell r.cur 80, 1, id]), (1 : F)) ∈ b.events → Literal.StringPaid Δ.1)
    {e : F} (closed : (readExpr (b.localReader ids) b.w.traces e).fvb = 0)
    (typed : Inferred b.events (cell r.cur 56) (cell r.cur 80) e) :
    Literal.Safe Δ.1 (readExpr (b.localReader ids) b.w.traces e) := by
  have facts := b.store ids layout setup
  have typing := checks.nested.certificate.formation.members.typing
  obtain ⟨_, _, _, sent⟩ := typed
  exact safe_of_infer ⟨b.evaluated, layout.judgments.expressions, layout.judgments.arrays, facts.agrees⟩
    facts.level facts.levels typing.inference typing.infer
    (fun ⟨id, asked⟩ => nat id asked) (fun ⟨id, asked⟩ => str id asked) closed sent

/-- The same for a term that enters with instantiated universe parameters. -/
private theorem instantiated (layout : History.Layout key) (setup : History.Setup params log)
    (checks : History.Batch.PackageChecks key)
    (nat : ∀ id, ((248, [cell r.cur 56, cell r.cur 80, 0, id]), (1 : F)) ∈ b.events → Literal.NatPaid Δ.1)
    (str : ∀ id, ((248, [cell r.cur 56, cell r.cur 80, 1, id]), (1 : F)) ∈ b.events → Literal.StringPaid Δ.1)
    {e us out : F} (closed : (readExpr (b.localReader ids) b.w.traces e).fvb = 0)
    (inst : ((174, [e, us, out]), (1 : F)) ∈ b.events)
    (typed : Inferred b.events (cell r.cur 56) (cell r.cur 80) out) :
    Literal.Safe Δ.1 (readExpr (b.localReader ids) b.w.traces e) := by
  have facts := b.store ids layout setup
  have store : Store key params b.w.publicValues b.w.heights b.w.traces b.events (b.localReader ids) :=
    ⟨b.evaluated, layout.judgments.expressions, layout.judgments.arrays, facts.agrees⟩
  have helpers := checks.nested.certificate.formation.members.typing.inference
  have same := Typing.withLevels_eq facts.level facts.levels
  have shape := Substitution.npLInst_of_request (d := b.localReader ids) (same.symm ▸ store) helpers.levels
    helpers.get helpers.levelConcat helpers.levelSubst helpers.levelArray helpers.levelExpr inst
  simp only [Substitution.readTerm, same] at shape
  have safe := inferred (ids := ids) layout setup checks nat str (by rw [shape, fvb_subst]; exact closed) typed
  rw [shape] at safe
  exact safe_of_subst _ safe

end Paid

/-- **The literals of a nested block.** Each literal in a type or in the right
side of a rule has its slot observations in a context that pays for the literal
requests of the certificate. -/
theorem safe_of_requests (layout : History.Layout key) (setup : History.Setup params log)
    (checks : History.Batch.PackageChecks key)
    (row : Row key params b.w.publicValues b.w.traces b.events hdr j r)
    (base : Recovers key params b.w.publicValues b.w.traces b.events r H)
    (nat : ∀ id, ((248, [cell r.cur 56, cell r.cur 80, 0, id]), (1 : F)) ∈ b.events →
      Selection.Literal.NatPaid Δ.1)
    (str : ∀ id, ((248, [cell r.cur 56, cell r.cur 80, 1, id]), (1 : F)) ∈ b.events →
      Selection.Literal.StringPaid Δ.1) :
    let p := b.nestedBlock ids H r
    (∀ c ∈ p.constants, Selection.Literal.Safe Δ.1 c.type) ∧
      ∀ t ∈ p.recursors, ∀ k ∈ t.rules, Selection.Literal.Safe Δ.1 k.rhs := by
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
      exact Paid.instantiated layout setup checks nat str closed
        (Header.member_facts store header inv.get facts.levels row base at_).instantiated
        (member_inferred b.evaluated header row base formation.members.members gates at_)
    | ctor at_ ctorAt =>
      exact Paid.instantiated layout setup checks nat str closed
        (Header.ctor_facts b.evaluated header row base at_ ctorAt).instantiated
        (ctor_inferred b.evaluated header row base formation.members.members gates at_ ctorAt)
    | recursor at_ =>
      exact Paid.inferred layout setup checks nat str closed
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
    exact Paid.inferred layout setup checks nat str closed
      (rule_inferred b.evaluated header row base formation.recursor gates (i := ofNat i) (n := ofNat n)
        (by rwa [index]) (by rwa [ordinal]))

end VLean.EndToEnd.Selection.Nested

#print axioms VLean.EndToEnd.Selection.Nested.safe_of_requests
