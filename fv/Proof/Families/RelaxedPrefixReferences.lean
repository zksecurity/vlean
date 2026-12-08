import Proof.Families.NestedPublicLookup
import Proof.CoreSoundness.LocalFull
import Proof.TermAdmission.Publication
import Spec.TermAdmission.Translation

/-!
# The relaxed certificate's rule references are typed constants

The old nested step certifies every recursor rule's right-hand side with a core `Check` at a staged
context with the shadow's hidden slots excluded (`step.recursors`, `step.hidden`). The relaxed certificate
has positive finite typing instead: the stream rule is typed at the rules' bundle (`streamRules`, whose
agreement case carries the typing of the stream's right-hand side, or whose equality case is the generated
right-hand side typed by `generatedRules`). The publication is unmarked.

* `inferAt_refs`: **a public typing derivation only names stored constants**: every constant of the typed
  term is found in the stage's view (the derivation's leaves; bound variables instantiated by free
  variables only add);
* `lookup_rulesBundle`: a stored constant of the rules' view is typed at the rules' stage, hence in the
  published context (`Mono`);
* `relaxedRuleKept`: every right-hand side of the block's recursors `Kept` in `HasType` of the published
  context;
* `relaxedRecItemKept`: a published recursor row is an old row or one with kept right-hand side.

`KeptRuleOrigin` is the replacement disjunct of the prefix-reference rule origin: it lifts along later
steps (`liftKeptRuleOrigin`) and converts to the closing `Kept` (`keptRuleOrigin_kept`).
-/

set_option autoImplicit false
namespace VLean.Core.Families.RelaxedPrefixReferences
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested VLean.Core.Families.Nested.PublicCheck
open VLean.CoreSoundness VLean.CoreSoundness.Locality VLean.TermAdmission Admission
open VLean.FamilySoundness.NestedPublicSourceCertificate

/-! ## A typing derivation names only stored constants -/

/-- The constants a term names, free-variable annotations and literals excluded. -/
def ConstsIn (Q : ConLeche.Name → Prop) : ConLeche.Expr → Prop
  | .const c _ => Q c
  | .proj _ _ t => ConstsIn Q t
  | .app a b => ConstsIn Q a ∧ ConstsIn Q b
  | .lam a b => ConstsIn Q a ∧ ConstsIn Q b
  | .forallE a b => ConstsIn Q a ∧ ConstsIn Q b
  | .letE t v b => ConstsIn Q t ∧ ConstsIn Q v ∧ ConstsIn Q b
  | .bvar _ | .fvar _ _ | .sort _ | .lit _ => True

theorem constsIn_of_instantiate1 (Q : ConLeche.Name → Prop) (x : ConLeche.Expr) :
    ∀ (b : ConLeche.Expr) (k : Nat), ConstsIn Q (b.instantiate1 x k) → ConstsIn Q b
  | .bvar _, _, _ => trivial
  | .fvar _ _, _, _ => trivial
  | .sort _, _, _ => trivial
  | .lit _, _, _ => trivial
  | .const c us, k, h => by simpa [ConLeche.Expr.instantiate1, ConstsIn] using h
  | .app a b, k, h => by
    simp only [ConLeche.Expr.instantiate1, ConstsIn] at h
    exact ⟨constsIn_of_instantiate1 Q x a k h.1, constsIn_of_instantiate1 Q x b k h.2⟩
  | .lam a b, k, h => by
    simp only [ConLeche.Expr.instantiate1, ConstsIn] at h
    exact ⟨constsIn_of_instantiate1 Q x a k h.1, constsIn_of_instantiate1 Q x b (k + 1) h.2⟩
  | .forallE a b, k, h => by
    simp only [ConLeche.Expr.instantiate1, ConstsIn] at h
    exact ⟨constsIn_of_instantiate1 Q x a k h.1, constsIn_of_instantiate1 Q x b (k + 1) h.2⟩
  | .letE t v b, k, h => by
    simp only [ConLeche.Expr.instantiate1, ConstsIn] at h
    exact ⟨constsIn_of_instantiate1 Q x t k h.1, constsIn_of_instantiate1 Q x v k h.2.1,
      constsIn_of_instantiate1 Q x b (k + 1) h.2.2⟩
  | .proj s i t, k, h => by
    simp only [ConLeche.Expr.instantiate1, ConstsIn] at h
    exact constsIn_of_instantiate1 Q x t k h

/-- **A public typing names only stored constants.** -/
theorem inferAt_refs {source : Environment} {stage : Context} {ps : List ConLeche.Name}
    {view : ConLeche.Env} {d : Nat} {e ty : ConLeche.Expr} (h : InferAt source stage ps view d e ty) :
    ConstsIn (fun c => (view.find? c).isSome = true) e := by
  induction h with
  | sort _ _ => trivial
  | fvar _ _ _ _ => trivial
  | const _ c us ci stored _ => simp [ConstsIn, stored]
  | app _ _ _ _ _ _ _ _ _ _ _ ihf iha => exact ⟨ihf, iha⟩
  | pi _ _ _ _ _ _ _ _ _ _ _ ihd ihr => exact ⟨ihd, constsIn_of_instantiate1 _ _ _ _ ihr⟩
  | lam _ _ _ _ _ _ _ _ _ ihd ihr => exact ⟨ihd, constsIn_of_instantiate1 _ _ _ _ ihr⟩
  | letE _ _ _ _ _ _ _ _ _ _ _ _ _ iha ihv ihb => exact ⟨iha, ihv, constsIn_of_instantiate1 _ _ _ _ ihb⟩
  | nat _ _ _ _ _ _ _ _ _ => trivial
  | string _ _ _ _ _ _ _ _ => trivial

/-- A closed public term, encoded, keeps exactly the constants its encoding names. -/
theorem kept_of_encode {Q : ConLeche.Name → Prop} {P : Nat → Prop}
    (hQ : ∀ i, Q (indexNames.constant i) → P i) (ps : List ConLeche.Name) :
    ∀ e : Expr, e.fvb = 0 → ConstsIn Q (encode ps e) → Kept P e := by
  intro e
  induction e <;> intro hf h <;>
    simp_all [encode, VLean.CoreSoundness.term, ConstsIn, Kept, Expr.fvb, declarationNames]

/-! ## The rules' view is typed in the published context -/

section View
variable {before : Context} {groups : List SourceGroup} (roles : Roles) (src : Sources before groups)
  (p : PublicBlock)

theorem mono_staged_published : Mono (ruleStage before p roles) (p.published before roles) :=
  fun _ _ _ _ h => h

theorem lookup_rulesBundle (w : RelaxedWitness) :
    Lookup (ruleStage before p roles) (rulesBundle roles src p w).view := by
  have hctor : Lookup (ruleStage before p roles) (ctorView src p) := by
    refine lookup_extendView (lookup_mono ?_ (lookup_sources src)) ?_
    · exact fun i a t q h =>
        mono_auxTypes p _ true i a t q (mono_withTypes before p.original roles _ i a t q h)
    · intro c hc
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      obtain ⟨a, t, q, hq⟩ := withTypes_type before p.original roles
        (entries := p.original.entries) (e := e) (by
          unfold Block.entries
          simp only [List.mem_append]
          rcases List.mem_append.mp he with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h))
      exact ⟨a, t, q, mono_auxTypes p _ true _ _ _ _ hq⟩
  refine lookup_append (stage := ruleStage before p roles) (view := ctorView src p) hctor ?_
  intro ci hci i hn
  obtain ⟨cv, hcv, rfl⟩ := List.mem_map.mp hci
  obtain ⟨x, hx, hxn⟩ := generatedConsts_named p _ _ (shape_recs_named p w.sort) cv hcv
  have := indexNames_constant_inj (hn.symm.trans hxn)
  subst this
  exact recursor_typed roles p x hx

/-- A constant of the rules' view named by a slot is typed in the published context. -/
theorem view_typed (w : RelaxedWitness) {i : Nat}
    (h : ((rulesBundle roles src p w).view.find? (indexNames.constant i)).isSome = true) :
    HasType (p.published before roles) i := by
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨a, t, q, hq⟩ := lookup_rulesBundle roles src p w i ci hci
  exact ⟨a, t, q, mono_staged_published roles p _ _ _ _ hq⟩

end View

/-! ## The block's rule right-hand sides -/

/-- The stream's rule record of a public rule. -/
def ruleOf (rs : List ConLeche.Name) (row : RuleRecord) : ConLeche.RecRule :=
  { ctor := indexNames.constant row.ctor, nfields := row.numFields, fire := .plain, rhs := encode rs row.rhs }

section Rules
variable {roles : Roles} {annotations : Nat → Option Nat} {groups : List SourceGroup} {before : Context}
  {p : PublicBlock} {src : Sources before groups} {w : RelaxedWitness} {after : Context}

/-- Every right-hand side of the block's recursors is typed at the rules' bundle. -/
theorem rule_typed (cert : RelaxedCertificate roles annotations groups before p src w after)
    {rec : RecursorRecord} (hrec : rec ∈ p.recursors) {item : RuleRecord} (hitem : item ∈ rec.rules) :
    ∃ ty, (rulesBundle roles src p w).infer before.1 0 (encode (recursorFormals p.original) item.rhs) ty := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hrec
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hitem
  have hlen : i < (shape p w.sort).recs.length := by
    have := (List.getElem?_eq_some_iff.mp hi).1
    simpa [shape] using this
  obtain ⟨rc, hrc⟩ : ∃ rc, (shape p w.sort).recs[i]? = some rc := ⟨_, List.getElem?_eq_getElem hlen⟩
  have hrules : rc.rules = rec.rules.map (ruleOf (recursorFormals p.original)) := by
    have h2 := hrc
    simp only [shape, List.getElem?_map, List.getElem?_zipIdx, hi, Option.map_some] at h2
    rw [← Option.some.inj h2]; rfl
  have hrcdef : rc.rules[j]? = some (ruleOf (recursorFormals p.original) item) := by
    rw [hrules, List.getElem?_map, hj]; rfl
  obtain ⟨gens, hgens⟩ : ∃ gens, w.gens[i]? = some gens := by
    have : i < w.gens.length := by rw [cert.generatedLengths.2]; exact hlen
    exact ⟨_, List.getElem?_eq_getElem this⟩
  obtain ⟨c, hc⟩ : ∃ c, w.read.recCls[i]? = some c := by
    have : i < w.read.recCls.length := by rw [← cert.records]; exact hlen
    exact ⟨_, List.getElem?_eq_getElem this⟩
  obtain ⟨hl, hrules⟩ := cert.streamRules i rc gens hrc hgens
  obtain ⟨g, hg⟩ : ∃ g, gens[j]? = some g := by
    have : j < gens.length := by
      rw [← hl]; exact (List.getElem?_eq_some_iff.mp hrcdef).1
    exact ⟨_, List.getElem?_eq_getElem this⟩
  rcases hrules j _ g hrcdef hg with heq | agree
  · -- the generated right-hand side, typed by `generatedRules`
    obtain ⟨hl2, hgr⟩ := cert.generatedRules i rc c gens hrc hc hgens
    obtain ⟨x, hx⟩ : ∃ x, (w.gen.ctors.getD c [])[j]? = some x := by
      have : j < (w.gen.ctors.getD c []).length := by
        rw [hl2]; exact (List.getElem?_eq_some_iff.mp hg).1
      exact ⟨_, List.getElem?_eq_getElem this⟩
    obtain ⟨-, -, -, -, -, ty, hty⟩ := hgr j x g hx hg
    have heq' : encode (recursorFormals p.original) item.rhs = g := heq
    rw [heq']; exact ⟨ty, hty⟩
  · obtain ⟨ts, tg, hs, -⟩ := agree.typed
    exact ⟨ts, hs⟩

/-- **Every right-hand side of the block's recursors is `Kept` in the published context's types.** -/
theorem relaxedRuleKept (cert : RelaxedCertificate roles annotations groups before p src w after)
    {rec : RecursorRecord} (hrec : rec ∈ p.recursors) {item : RuleRecord} (hitem : item ∈ rec.rules) :
    Kept (HasType (p.published before roles)) item.rhs := by
  obtain ⟨ty, hty⟩ := rule_typed cert hrec hitem
  have refs := inferAt_refs hty
  have fvb : item.rhs.fvb = 0 := by
    have syn : ∀ r ∈ p.recursors, Syntax (p.original.numUniverses + p.original.large.toNat) r.constant.type ∧
        ∀ row ∈ r.rules, Syntax (p.original.numUniverses + p.original.large.toNat) row.rhs :=
      cert.bounds.2
    exact (syn rec hrec).2 item hitem |>.2.1
  exact kept_of_encode (Q := fun c => ((rulesBundle roles src p w).view.find? c).isSome = true)
    (fun i h => view_typed roles src p w h) _ item.rhs fvb refs

/-- **A published recursor row is an old row, or has `Kept` right-hand side.** -/
theorem relaxedRecItemKept (cert : RelaxedCertificate roles annotations groups before p src w after)
    {r j f k : Nat} {rhs : Expr} (h : (p.published before roles).2.recItem r j f k rhs) :
    before.2.recItem r j f k rhs ∨ Kept (HasType (p.published before roles)) rhs := by
  rcases h with h | ⟨rec, hm, item, hi, rfl, rfl, rfl, rfl⟩
  · exact .inl h
  · exact .inr (relaxedRuleKept cert hm (List.mem_iff_getElem?.mpr ⟨_, hi⟩))

end Rules

/-! ## The origin of a rule, with kept references -/

/-- A rule right-hand side whose references are typed constants of `Γ`. -/
def KeptRuleOrigin (Γ : Context) (rhs : Expr) : Prop := Kept (HasType Γ) rhs

theorem liftKeptRuleOrigin {Γ after : Context} {rhs : Expr}
    (keep : ∀ i, HasType Γ i → HasType after i) (h : KeptRuleOrigin Γ rhs) : KeptRuleOrigin after rhs := by
  unfold KeptRuleOrigin at *
  induction rhs <;> simp_all [Kept] <;> grind

/-- A kept origin gives the closing `Kept` of the prefix-reference theorem. -/
theorem keptRuleOrigin_kept {Γ : Context} {P : Nat → Prop} (present : ∀ i, HasType Γ i → P i)
    {rhs : Expr} (h : KeptRuleOrigin Γ rhs) : Kept P rhs := by
  unfold KeptRuleOrigin at h
  induction rhs <;> simp_all [Kept] <;> grind

end VLean.Core.Families.RelaxedPrefixReferences
