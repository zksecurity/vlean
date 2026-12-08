import Proof.Families.NestedSourceEnv
import Proof.Families.NestedLiteralWalk
import Proof.TermAdmission.HistoryNames
import Proof.TermAdmission.PublicHistoryFold
import Spec.Rules.Families.NestedLiteral

/-!
# Inert heads of the public literal check, in the target environment

A raw slot whose fixed `isInd` column is set belongs to a former of an earlier family block or of
an earlier nested block's original, from the published fixed columns alone. At a history model the
former is stored as an inductive former. The raw inert terms then translate to weak-head normal
forms of the target environment, given that the stored former names are no `Nat` operation.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedInertBridge
open VLean.Core VLean.Core.Admission VLean.Core.Families VLean.CoreSoundness VLean.TermAdmission
open VLean.FamilySoundness.NestedSourceEnv

/-! ## The `isInd` column -/

theorem isInd_published {roles : Roles} {Γ : Context} {b : Block} {i : Nat}
    (h : (published roles Γ b).2.isInd i = true) :
    Γ.2.isInd i = true ∨ ∃ m ∈ b.members, m.former.index = i := by
  unfold published withTypes at h
  simp only at h
  cases hf : b.entries.find? (fun e => e.constant.index == i) with
  | none => rw [hf] at h; exact .inl (by simpa using h)
  | some e =>
    rw [hf] at h
    have mem := List.mem_of_find?_eq_some hf
    have idx : e.constant.index = i := by simpa using List.find?_some hf
    rcases entry_cases mem with ⟨j, m, hm, rfl⟩ | ⟨j, k, m, d, hm, hd, rfl⟩ | ⟨j, m, hm, rfl⟩
    · exact .inr ⟨m, List.mem_of_getElem? hm, idx⟩
    · simp at h
    · simp at h

theorem isInd_nested {roles : Roles} {Γ : Context} {p : Nested.PublicBlock} {i : Nat}
    (h : (p.published Γ roles).2.isInd i = true) :
    Γ.2.isInd i = true ∨ ∃ m ∈ p.original.members, m.former.index = i := by
  unfold Nested.PublicBlock.published Nested.PublicBlock.auxTypes at h
  simp only at h
  cases hf : p.auxiliary.find? (fun r => r.constant.index == i) with
  | none =>
    rw [hf] at h
    exact isInd_published (by simpa using h)
  | some a => rw [hf] at h; simp at h

theorem Origin.cons {ds : List Declaration} {d : Declaration} {b : Block} (o : Origin ds b) :
    Origin (d :: ds) b := by
  rcases o with fam | ⟨p, mem, eq⟩
  · exact .inl (List.mem_cons_of_mem _ fam)
  · exact .inr ⟨p, List.mem_cons_of_mem _ mem, eq⟩

/-- **A fixed inductive slot is a former of an earlier block.** -/
theorem isInd_origin {ds : List Declaration} {Γ : Context} (h : Admits ds Γ) {i : Nat}
    (ind : Γ.2.isInd i = true) :
    ∃ b, Origin ds b ∧ ∃ m ∈ b.members, m.former.index = i := by
  induction h with
  | empty => simp [Admission.empty, RecursorRows.emptyDeclarations] at ind
  | point _ _ step ih =>
    cases step
    obtain ⟨b, o, r⟩ := ih ind
    exact ⟨b, Origin.cons o, r⟩
  | @quotient _ _ _ d _ _ step ih =>
    cases step
    obtain ⟨b, o, r⟩ := ih ind
    exact ⟨b, Origin.cons o, r⟩
  | @family prior before after b' _ _ _ _ step ih =>
    rw [familyResult step] at ind
    rcases isInd_published ind with old | ⟨m, hm, idx⟩
    · obtain ⟨b, o, r⟩ := ih old
      exact ⟨b, Origin.cons o, r⟩
    · exact ⟨b', .inl (List.mem_cons_self ..), m, hm, idx⟩
  | @nested prior before after p src w _ _ _ step ih =>
    rw [step.publication] at ind
    rcases isInd_nested ind with old | ⟨m, hm, idx⟩
    · obtain ⟨b, o, r⟩ := ih old
      exact ⟨b, Origin.cons o, r⟩
    · exact ⟨p.original, .inr ⟨p, List.mem_cons_self .., rfl⟩, m, hm, idx⟩

/-- **The former stored for a fixed inductive slot of a history model.** -/
theorem isInd_stored {V : Type _} [ConLeche.SetTheory V] {ds : List Declaration} {Γ : Context}
    {n : Names} {a : Nat → List Nat → V} {base : ConLeche.Env}
    (s : HistoryModel V ds Γ n a base) (ready : s.NestedReady) (h : Admits ds Γ) {i : Nat}
    (ind : Γ.2.isInd i = true) :
    ∃ cv caps, s.env.find? (n.constant i) = some (.indInfo cv caps) := by
  obtain ⟨b, o, m, hm, rfl⟩ := isInd_origin h ind
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hm
  obtain ⟨cv, caps, hit, -⟩ := (BlockStored.of_origin s ready o).former j m hj
  exact ⟨cv, caps, hit⟩

/-! ## The `kind` column: axiom and opaque slots -/

/-- A staged block's `kind` column marks no new slot as an axiom or opaque constant, whatever it types. -/
theorem kind_withTypes {Γ : Context} {b : Block} {roles : Roles} {entries : List Entry} {i : Nat}
    (h : (withTypes Γ b roles entries).1.kind i = .axiomSlot ∨
      (withTypes Γ b roles entries).1.kind i = .opaqueSlot) :
    Γ.1.kind i = .axiomSlot ∨ Γ.1.kind i = .opaqueSlot := by
  unfold withTypes at h
  simp only at h
  cases hf : b.entries.find? (fun e => e.constant.index == i) with
  | none => rw [hf] at h; simpa using h
  | some e =>
    rw [hf] at h
    rcases e with ⟨c, pos, u⟩
    cases pos <;> simp [Entry.kind] at h

theorem kind_auxTypes {Γ : Context} {p : Nested.PublicBlock} {typed : Bool} {i : Nat}
    (h : (p.auxTypes Γ typed).1.kind i = .axiomSlot ∨ (p.auxTypes Γ typed).1.kind i = .opaqueSlot) :
    Γ.1.kind i = .axiomSlot ∨ Γ.1.kind i = .opaqueSlot := by
  unfold Nested.PublicBlock.auxTypes at h
  simp only at h
  cases hf : p.auxiliary.find? (fun r => r.constant.index == i) with
  | none => rw [hf] at h; simpa using h
  | some a => rw [hf] at h; simp at h

/-- A published block's `kind` column marks no slot as an axiom or opaque constant. -/
theorem kind_published {roles : Roles} {Γ : Context} {b : Block} {i : Nat}
    (h : (published roles Γ b).1.kind i = .axiomSlot ∨ (published roles Γ b).1.kind i = .opaqueSlot) :
    Γ.1.kind i = .axiomSlot ∨ Γ.1.kind i = .opaqueSlot := by
  unfold published withTypes at h
  simp only at h
  cases hf : b.entries.find? (fun e => e.constant.index == i) with
  | none => rw [hf] at h; simpa using h
  | some e =>
    rw [hf] at h
    rcases e with ⟨c, pos, u⟩
    cases pos <;> simp [Entry.kind] at h

theorem kind_nested {roles : Roles} {Γ : Context} {p : Nested.PublicBlock} {i : Nat}
    (h : (p.published Γ roles).1.kind i = .axiomSlot ∨ (p.published Γ roles).1.kind i = .opaqueSlot) :
    Γ.1.kind i = .axiomSlot ∨ Γ.1.kind i = .opaqueSlot := by
  unfold Nested.PublicBlock.published Nested.PublicBlock.auxTypes at h
  simp only at h
  cases hf : p.auxiliary.find? (fun r => r.constant.index == i) with
  | none => rw [hf] at h; exact kind_published (roles := roles) (b := p.original) (by simpa using h)
  | some a => rw [hf] at h; simp at h

/-- **An axiom or opaque slot is an earlier point of that value kind.** -/
theorem kind_origin {ds : List Declaration} {Γ : Context} (h : Admits ds Γ) {i : Nat}
    (k : Γ.1.kind i = .axiomSlot ∨ Γ.1.kind i = .opaqueSlot) :
    ∃ p, Declaration.point p ∈ ds ∧ p.index = i ∧
      (p.value.kind = .axiomSlot ∨ p.value.kind = .opaqueSlot) := by
  induction h with
  | empty => simp [Admission.empty] at k
  | @point prior before after d previous names step ih =>
    cases step
    by_cases hi : i = d.index
    · subst hi
      refine ⟨d, List.mem_cons_self .., rfl, ?_⟩
      simpa [publishPoint, publish] using k
    · have old : before.1.kind i = .axiomSlot ∨ before.1.kind i = .opaqueSlot := by
        simpa [publishPoint, publish, hi] using k
      obtain ⟨p, mem, idx, kd⟩ := ih old
      exact ⟨p, List.mem_cons_of_mem _ mem, idx, kd⟩
  | @quotient prior before after d previous names step ih =>
    cases step
    by_cases hi : i = d.index
    · subst hi
      rcases d with ⟨j, part, e, f, mk⟩
      cases part <;> simp [publishQuotient, publish] at k
    · have old : before.1.kind i = .axiomSlot ∨ before.1.kind i = .opaqueSlot := by
        rcases d with ⟨j, part, e, f, mk⟩
        cases part <;> simpa [publishQuotient, publish, hi] using k
      obtain ⟨p, mem, idx, kd⟩ := ih old
      exact ⟨p, List.mem_cons_of_mem _ mem, idx, kd⟩
  | @family prior before after b' _ _ _ _ step ih =>
    rw [familyResult step] at k
    obtain ⟨p, mem, idx, kd⟩ := ih (kind_published k)
    exact ⟨p, List.mem_cons_of_mem _ mem, idx, kd⟩
  | @nested prior after p c shadow layout aux _ _ _ _ _ step ih =>
    rw [step.publication] at k
    obtain ⟨q, mem, idx, kd⟩ := ih (kind_nested (roles := Reserved.roles (canonical prior)) k)
    exact ⟨q, List.mem_cons_of_mem _ mem, idx, kd⟩

/-- **The entry stored for an axiom or opaque slot of a history model is an axiom entry.** -/
theorem axiom_stored {V : Type _} [ConLeche.SetTheory V] {ds : List Declaration} {Γ : Context}
    {n : Names} {a : Nat → List Nat → V} {base : ConLeche.Env}
    (s : HistoryModel V ds Γ n a base) (h : Admits ds Γ) {i : Nat}
    (k : Γ.1.kind i = .axiomSlot ∨ Γ.1.kind i = .opaqueSlot) :
    ∃ cv, s.env.find? (n.constant i) = some (.axiomInfo cv) := by
  obtain ⟨p, mem, rfl, kd⟩ := kind_origin h k
  exact s.pointKinds p mem kd

/-! ## Translating inert terms -/

open VLean.Families.NestedLiteralWhnf VLean.Families.NestedLiteralWalk in
theorem spine_const {env : ConLeche.Env} (nm : Names) {ci : ConLeche.ConstantInfo} {i : Nat}
    {us : List Level} {e : Expr} {args : List Expr} (s : Spine e (.const i us) args)
    (found : env.find? (nm.constant i) = some ci) (kind : InertKind ci)
    (notNat : ¬ NatOpName (nm.constant i)) :
    InertSpine env (nm.constant i) (us.map (level nm)) (term nm id e) := by
  generalize hh : (Expr.const i us) = h at s
  induction s with
  | spine_head e _ => subst hh; exact .const _ _ ci found kind notNat
  | spine_app f a h args _ ih => exact .app (ih hh) _

open VLean.Families.NestedLiteralWalk in
theorem spine_fvar (nm : Names) {i : Nat} {ty : Expr} {e : Expr} {args : List Expr}
    (s : Spine e (.fvar i ty) args) : FvarSpine (term nm id e) := by
  generalize hh : (Expr.fvar i ty) = h at s
  induction s with
  | spine_head e _ => subst hh; exact .fvar _ _
  | spine_app f a h args _ ih => exact .app (ih hh) _

open VLean.Families.NestedLiteralWhnf VLean.Families.NestedLiteralWalk in
/-- **An inert raw term translates to a weak-head normal form of the target.** The inert family
heads must be stored as inductive formers that are no `Nat` operation. -/
theorem Inert.translate {stage : Context} {env : ConLeche.Env} (nm : Names)
    (formers : ∀ i, stage.2.isInd i = true →
      (∃ cv caps, env.find? (nm.constant i) = some (.indInfo cv caps)) ∧ ¬ NatOpName (nm.constant i))
    (axioms : ∀ i, (stage.1.kind i = .axiomSlot ∨ stage.1.kind i = .opaqueSlot) →
      (∃ cv, env.find? (nm.constant i) = some (.axiomInfo cv)) ∧ ¬ NatOpName (nm.constant i))
    {e : Expr} (h : Nested.PublicCheck.Inert stage e) : WalkWhnf env (term nm id e) := by
  cases h with
  | sort u => exact .inl (.sort _)
  | pi a b => exact .inl (.forallE _ _)
  | lam a b => exact .inl (.lam _ _)
  | fvar e i ty args spine => exact .inr (spine_fvar nm spine)
  | family e i arity provider us args template spine typed inductiveSlot =>
    obtain ⟨⟨cv, caps, found⟩, notNat⟩ := formers i inductiveSlot
    exact .inl (.spine (spine_const nm spine found trivial notNat))
  | constant e i arity provider us args template spine typed stuck noEliminator noNatOp =>
    obtain ⟨⟨cv, found⟩, notNat⟩ := axioms i stuck
    exact .inl (.spine (spine_const nm spine found trivial notNat))

open VLean.Families.NestedLiteralWhnf VLean.Families.NestedLiteralWalk in
/-- **The inert terms of a history model's stage translate to target weak-head normal forms**, given
that the former names are no `Nat` operation. -/
theorem Inert.translate_history {V : Type _} [ConLeche.SetTheory V] {ds : List Declaration}
    {Γ : Context} {n : Names} {a : Nat → List Nat → V} {base : ConLeche.Env}
    (s : HistoryModel V ds Γ n a base) (ready : s.NestedReady) (h : Admits ds Γ)
    (ps : List ConLeche.Name) (nonNat : ∀ i, Γ.2.isInd i = true → ¬ NatOpName (n.constant i))
    (nonNatAxiom : ∀ i, (Γ.1.kind i = .axiomSlot ∨ Γ.1.kind i = .opaqueSlot) → ¬ NatOpName (n.constant i))
    {e : Expr} (inert : Nested.PublicCheck.Inert Γ e) :
    WalkWhnf s.env (term (declarationNames n ps) id e) :=
  Inert.translate (declarationNames n ps)
    (fun i ind => ⟨isInd_stored s ready h ind, nonNat i ind⟩)
    (fun i k => ⟨axiom_stored s h k, nonNatAxiom i k⟩) inert

/-! ## The former names are no `Nat` operation -/

open VLean.Families.NestedLiteralWhnf in
theorem natOpName_str {c : ConLeche.Name} (h : NatOpName c) :
    ∃ t, c = ConLeche.natName.str t := by
  unfold NatOpName at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;> exact ⟨_, rfl⟩

open VLean.Families.NestedLiteralWhnf in
theorem not_natOp_num (p : ConLeche.Name) (k : Nat) : ¬ NatOpName (.num p k) := by
  intro h
  obtain ⟨t, e⟩ := natOpName_str h
  cases e

open VLean.Families.NestedLiteralWhnf in
theorem not_natOp_scoped (root : Nat) (k : ConLeche.Name) :
    ¬ NatOpName (scopeNestedName root k) := by
  intro h
  obtain ⟨t, e⟩ := natOpName_str h
  cases k with
  | anonymous => simp [scopeNestedName, ConLeche.natName] at e
  | num p j => simp [scopeNestedName] at e
  | str p u =>
    simp only [scopeNestedName, ConLeche.Name.str.injEq] at e
    obtain ⟨e1, -⟩ := e
    cases p with
    | anonymous => simp [scopeNestedName, ConLeche.natName] at e1
    | num q j => simp [scopeNestedName, ConLeche.natName] at e1
    | str q v =>
      simp only [scopeNestedName, ConLeche.natName, ConLeche.Name.str.injEq] at e1
      exact scopeNestedName_ne_anon root q e1.1

open VLean.Families.NestedLiteralWhnf in
/-- A name stored as an inductive former differs from a name the base keeps as another kind. -/
theorem former_ne_kept {env base : ConLeche.Env} (keep : VLean.TermAdmission.Keeps base env)
    {c : ConLeche.Name} {ci : ConLeche.ConstantInfo} (hb : base.find? c = some ci)
    {k : ConLeche.Name} {cv : ConLeche.ConstantVal} {caps : ConLeche.IndCaps}
    (stored : env.find? k = some (.indInfo cv caps)) (kind : ∀ cv caps, ci ≠ .indInfo cv caps) :
    k ≠ c := by
  rintro rfl
  have := (keep _ _ hb).symm.trans stored
  exact kind cv caps (Option.some.inj this)

end VLean.FamilySoundness.NestedInertBridge
