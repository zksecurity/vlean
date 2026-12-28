import Proof.EndToEnd.Readback.Match.Recursor.References
import Proof.K.History.Closure
import Proof.K.History.Evidence.RuleHistory

/-! Every recursor of an admitted history refers only to its declarations.

- `family_supported` and `nested_supported`: the type of a recursor and the right
  sides of its rules mention only declared slots, also as owners of projections.
  The nested certificate types these terms in a system without projections.
- `rule_ctor_declared`: the constructor of a rule is declared, also if it belongs
  to an earlier container. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Match.Support
open Core Core.Admission Core.Families TermAdmission
open Core.Families.Nested (PublicBlock SourceGroup RecursorRecord RuleRecord)
open Core.Families.Nested.PublicCheck
open CoreSoundness.Locality (Kept)
open FamilySoundness.NestedPublicSourceCertificate
open K.History (HasRules)

/-- The history declares a constant at this slot. -/
def Declares (ds : List Declaration) (i : Nat) : Prop := ∃ n, (i, n) ∈ historyEntries ds

theorem Declares.cons {ds : List Declaration} {d : Declaration} {i : Nat} (h : Declares ds i) :
    Declares (d :: ds) i :=
  h.imp fun _ mem => List.mem_append_right _ mem

theorem RecursorRefs.mono {A B : Nat → Prop} (sub : ∀ i, A i → B i) {m : Member}
    (h : RecursorRefs A m) : RecursorRefs B m :=
  ⟨references_mono sub h.type, fun c mem => references_mono sub (h.rhs c mem)⟩

theorem family_supported {ds : List Declaration} {Γ : Context} (run : Admits ds Γ) {B : Families.Block}
    (mem : Declaration.family B ∈ ds) : ∀ m ∈ B.members, RecursorRefs (Declares ds) m := by
  induction run with
  | empty => contradiction
  | point _ _ _ ih | quotient _ _ _ ih | nested _ _ _ _ ih =>
    exact fun m hm => (ih ((List.mem_cons.mp mem).resolve_left (by simp)) m hm).mono fun _ => .cons
  | @family prior before after b prev fresh names authentic step ih =>
    rcases List.mem_cons.mp mem with eq | old
    · obtain rfl := Declaration.family.inj eq
      have known := typeInHistory (.family prev fresh names authentic step)
      rw [familyResult step] at known
      exact fun m hm => (family_refs step K.History.Closure.publishedReceives m hm).mono
        fun i typed => (known i).mp typed
    · exact fun m hm => (ih old m hm).mono fun _ => .cons

/-- The term has no projection outside the annotations of its free variables. -/
def NoProj : ConLeche.Expr → Prop
  | .proj .. => False
  | .app a b | .lam a b | .forallE a b => NoProj a ∧ NoProj b
  | .letE t v b => NoProj t ∧ NoProj v ∧ NoProj b
  | .const .. | .bvar _ | .fvar .. | .sort _ | .lit _ => True

theorem noProj_of_instantiate1 (x : ConLeche.Expr) (b : ConLeche.Expr) :
    ∀ k, NoProj (b.instantiate1 x k) → NoProj b := by
  induction b <;> intro k h <;> simp_all [ConLeche.Expr.instantiate1, NoProj] <;> grind

/-- The nested typing rules have no case for a projection. -/
theorem inferAt_noProj {source : Environment} {stage : Context} {ps : List ConLeche.Name}
    {view : ConLeche.Env} {d : Nat} {e ty : ConLeche.Expr} (h : InferAt source stage ps view d e ty) :
    NoProj e := by
  induction h with
  | app _ _ _ _ _ _ _ _ _ _ _ ihf iha => exact ⟨ihf, iha⟩
  | pi _ _ _ _ _ _ _ _ _ _ _ ihd ihr => exact ⟨ihd, noProj_of_instantiate1 _ _ _ ihr⟩
  | lam _ _ _ _ _ _ _ _ _ ihd ihr => exact ⟨ihd, noProj_of_instantiate1 _ _ _ ihr⟩
  | letE _ _ _ _ _ _ _ _ _ _ _ _ _ iha ihv ihb => exact ⟨iha, ihv, noProj_of_instantiate1 _ _ _ ihb⟩
  | _ => trivial

theorem references_of_noProj {P : Nat → Prop} (ps : List ConLeche.Name) {e : Expr} (closed : e.fvb = 0)
    (kept : Kept P e) (free : NoProj (encode ps e)) : References P e := by
  unfold encode at free
  induction e <;> simp_all [References, Kept, CoreSoundness.term, NoProj, Expr.fvb]

/-- The recursor type and its rules refer only to `P`. -/
structure RecordRefs (P : Nat → Prop) (r : RecursorRecord) : Prop where
  type : References P r.constant.type
  rhs : ∀ item ∈ r.rules, References P item.rhs

theorem RecordRefs.mono {A B : Nat → Prop} (sub : ∀ i, A i → B i) {r : RecursorRecord}
    (h : RecordRefs A r) : RecordRefs B r :=
  ⟨references_mono sub h.type, fun c mem => references_mono sub (h.rhs c mem)⟩

theorem nested_refs {roles : Roles} {ann : Nat → Option Nat} {groups : List SourceGroup}
    {before after : Context} {p : PublicBlock} {src : Sources before groups} {w : RelaxedWitness}
    (cert : RelaxedCertificate roles ann groups before p src w after) {r : RecursorRecord}
    (mem : r ∈ p.recursors) : RecordRefs (HasType (p.published before roles)) r := by
  refine ⟨?_, fun item inside => ?_⟩
  · obtain ⟨i, hit⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨u, typed⟩ := cert.streamTyped _
      (List.mem_map_of_mem (List.mk_mem_zipIdx_iff_getElem?.mpr hit))
    exact references_of_noProj (recursorFormals p.original) (cert.bounds.2 r mem).1.2.1
      (K.History.Closure.nestedRecursorKept cert mem) (inferAt_noProj typed)
  · obtain ⟨_, typed⟩ := RelaxedPrefixReferences.rule_typed cert mem inside
    exact references_of_noProj _ ((cert.bounds.2 r mem).2 item inside).2.1
      (RelaxedPrefixReferences.relaxedRuleKept cert mem inside) (inferAt_noProj typed)

theorem nested_supported {ds : List Declaration} {Γ : Context} (run : Admits ds Γ) {p : PublicBlock}
    (mem : Declaration.nested p ∈ ds) : ∀ r ∈ p.recursors, RecordRefs (Declares ds) r := by
  induction run with
  | empty => contradiction
  | point _ _ _ ih | quotient _ _ _ ih | family _ _ _ _ _ ih =>
    exact fun r hr => (ih ((List.mem_cons.mp mem).resolve_left (by simp)) r hr).mono fun _ => .cons
  | @nested prior before after q src w prev names unprotected step ih =>
    rcases List.mem_cons.mp mem with eq | old
    · obtain rfl := Declaration.nested.inj eq
      have known := typeInHistory (.nested prev names unprotected step)
      rw [step.publication] at known
      exact fun r hr => (nested_refs step hr).mono fun i typed => (known i).mp typed
    · exact fun r hr => (ih old r hr).mono fun _ => .cons

theorem rule_ctor_declared {ds : List Declaration} {Γ : Context} (run : Admits ds Γ)
    {d : Declaration} (mem : d ∈ ds) {i : Nat} {items : List RuleRecord} (rules : HasRules i items d)
    {item : RuleRecord} (inside : item ∈ items) : Declares ds item.ctor := by
  obtain ⟨j, hit⟩ := List.mem_iff_getElem?.mp inside
  exact (typeInHistory run _).mp ((owned run).1.recItem _ _ _ _ _ (rules.published hit run mem)).2

end VLean.EndToEnd.Match.Support
