import Spec.Rules.Families.NestedAgreement
import Spec.CoreSoundness.Translation
import Proof.Families.NestedClassAgreement

/-!
# Restored recursive fields as literal positional signatures

`ReadsRestoredFields` (`Spec/Rules/Families/NestedAgreement`) reads a recursive field as
`ds former indices` through a restored public term `e`: `fieldPiSpine e = (tele, leaf)`, `leaf` a
spine of `former`, `ds` and `indices` the annotation-erased domains and terminal indices past the
former's `np` parameters. Here the translation `term n idx e` is shown to read at the signature
`restoredSignature n idx np ds former indices` in the positional form of
`NestedClassAgreement.shapeOf` (`ReadsSignature`: the `∀` telescope of the signature's length,
the leaf's head, and equal `shapeOf`). No walk provenance is used: the con-leche field is related
to `term n idx e` by the caller.

Remaining hypotheses of `copiedFieldsSignatures`: `AllCopiedFieldsAgree`, the layout and copy
lookups, uniqueness of `PublicParameterCount` for the former (`hnp`), and one shared free-variable
renumbering `idx` for both copies.
-/

set_option autoImplicit false
namespace VLean.Families.NestedRestoredSignatures
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested VLean.CoreSoundness
open VLean.Families.NestedClassAgreement (FieldShape shapeOf)

/-- Erasing free-variable annotations commutes with the translation. -/
theorem eraseFVarTys_term (n : Names) (idx : Nat → Nat) :
    ∀ e : VLean.Expr, (term n idx e).eraseFVarTys = term n idx (eraseFieldAnnotations e) := by
  intro e
  induction e with
  | fvar i t => simp [term, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars,
      eraseFieldAnnotations, level]
  | app f a ihf iha =>
    simp only [ConLeche.Expr.eraseFVarTys, term, ConLeche.Expr.replaceFVars,
      eraseFieldAnnotations] at ihf iha ⊢
    rw [ihf, iha]
  | pi a b iha ihb =>
    simp only [ConLeche.Expr.eraseFVarTys, term, ConLeche.Expr.replaceFVars,
      eraseFieldAnnotations] at iha ihb ⊢
    rw [iha, ihb]
  | lam a b iha ihb =>
    simp only [ConLeche.Expr.eraseFVarTys, term, ConLeche.Expr.replaceFVars,
      eraseFieldAnnotations] at iha ihb ⊢
    rw [iha, ihb]
  | letE a v b iha ihv ihb =>
    simp only [ConLeche.Expr.eraseFVarTys, term, ConLeche.Expr.replaceFVars,
      eraseFieldAnnotations] at iha ihv ihb ⊢
    rw [iha, ihv, ihb]
  | proj c i e ih =>
    simp only [ConLeche.Expr.eraseFVarTys, term, ConLeche.Expr.replaceFVars,
      eraseFieldAnnotations] at ih ⊢
    rw [ih]
  | _ => simp [term, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars, eraseFieldAnnotations]

/-- A field's `Π` spine translates to a `∀` telescope of the same length. -/
theorem stripPis_term (n : Names) (idx : Nat → Nat) :
    ∀ (e : VLean.Expr) {tele : List VLean.Expr} {leaf : VLean.Expr},
      fieldPiSpine e = (tele, leaf) →
      (term n idx e).stripPis tele.length = some (tele.map (term n idx), term n idx leaf)
  | .pi A B, tele, leaf, h => by
    simp only [fieldPiSpine, Prod.mk.injEq] at h
    obtain ⟨hs, hl⟩ := h
    cases hB : fieldPiSpine B with
    | mk ds r =>
      rw [hB] at hs hl
      simp only at hs hl
      subst hs hl
      have := stripPis_term n idx B hB
      simp [term, ConLeche.Expr.stripPis, this]
  | .bvar _, tele, leaf, h | .fvar _ _, tele, leaf, h | .sort _, tele, leaf, h
  | .const _ _, tele, leaf, h | .app _ _, tele, leaf, h | .lam _ _, tele, leaf, h
  | .letE _ _ _, tele, leaf, h | .proj _ _ _, tele, leaf, h | .natLit _, tele, leaf, h
  | .strLit _, tele, leaf, h => by
    simp only [fieldPiSpine, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [ConLeche.Expr.stripPis]

theorem term_not_app (n : Names) (idx : Nat → Nat) {e : VLean.Expr} (h : ∀ f a : VLean.Expr, e ≠ .app f a) :
    ∀ f a, term n idx e ≠ ConLeche.Expr.app f a := by
  cases e <;> simp [term]
  exact absurd rfl (h _ _)

/-- A spine translates to the spine of the translated head and arguments. -/
theorem spine_term (n : Names) (idx : Nat → Nat) {e h : VLean.Expr} {args : List VLean.Expr}
    (sp : Spine e h args) :
    (term n idx e).getAppFn = term n idx h ∧ (term n idx e).getAppArgs = args.map (term n idx) := by
  induction sp with
  | spine_head e hne =>
    have := term_not_app n idx hne
    cases ht : term n idx e <;> simp_all [ConLeche.Expr.getAppFn, ConLeche.Expr.getAppArgs]
  | spine_app f a h args _ ih =>
    obtain ⟨h1, h2⟩ := ih
    simp [term, ConLeche.Expr.getAppFn, ConLeche.Expr.getAppArgs, h1, h2]

/-- **The literal signature of a restored recursive field**: the former, its terminal arity,
the erased domains and the erased terminal indices, translated. Universes and parameters do not
enter. -/
def restoredSignature (n : Names) (idx : Nat → Nat) (np : Nat) (ds : List VLean.Expr)
    (former : Nat) (indices : List VLean.Expr) : FieldShape np :=
  ⟨n.constant former, np + indices.length, ds.map (term n idx), indices.map (term n idx)⟩

/-- The positional reading of a con-leche field at a signature: a `∀` telescope of the
signature's length ending at a spine of the signature's head whose `shapeOf` is the signature. -/
def ReadsSignature {np : Nat} (sig : FieldShape np) (field : ConLeche.Expr) : Prop :=
  ∃ tele' leaf us, field.stripPis sig.telescope.length = some (tele', leaf) ∧
    leaf.getAppFn = .const sig.head us ∧ shapeOf np tele' sig.head leaf = sig

/-- **A restored public field translates to its literal signature**, at any renumbering of
free variables. -/
theorem readsSignature_term (n : Names) (idx : Nat → Nat) {np : Nat} {e : VLean.Expr}
    {tele : List VLean.Expr} {leaf : VLean.Expr} {former : Nat} {levels : List VLean.Level}
    {args ds indices : List VLean.Expr}
    (split : fieldPiSpine e = (tele, leaf)) (sp : Spine leaf (.const former levels) args)
    (hnp : np ≤ args.length) (hds : ds = tele.map eraseFieldAnnotations)
    (hind : indices = (args.drop np).map eraseFieldAnnotations) :
    ReadsSignature (restoredSignature n idx np ds former indices) (term n idx e) := by
  subst hds hind
  obtain ⟨hf, ha⟩ := spine_term n idx sp
  have hs := stripPis_term n idx e split
  refine ⟨tele.map (term n idx), term n idx leaf, levels.map (level n), ?_, ?_, ?_⟩
  · simpa [restoredSignature] using hs
  · simpa [restoredSignature, term] using hf
  · simp only [shapeOf, restoredSignature, ha, List.map_map,
      List.length_map, List.map_drop, List.length_drop, FieldShape.mk.injEq]
    have hfun : (ConLeche.Expr.eraseFVarTys ∘ term n idx) = (term n idx ∘ eraseFieldAnnotations) :=
      funext fun x => eraseFVarTys_term n idx x
    rw [hfun]
    exact ⟨trivial, by omega, rfl, rfl⟩

/-- **One recursive reading, translated.** -/
theorem readsRestoredField_signature (n : Names) (idx : Nat → Nat) {c : Compiler} {p : PublicBlock}
    {r : Restoration} {params recursiveFields : List VLean.Expr} {field walked : VLean.Expr}
    {ds : List VLean.Expr} {former : Nat} {indices : List VLean.Expr}
    (h : ReadsRestoredField c p r params recursiveFields field walked (.recursive ds former indices)) :
    ∃ np, PublicParameterCount c p former np ∧ ∃ e, Restore r params walked e ∧
      ReadsSignature (restoredSignature n idx np ds former indices) (term n idx e) := by
  obtain ⟨-, e, tele, leaf, levels, args, np, hr, split, sp, hpc, hnp, hds, hind⟩ := h
  exact ⟨np, hpc, e, hr, readsSignature_term n idx split sp hnp hds hind⟩

/-- **Every recursive field of a constructor reading, translated.** -/
theorem readsRestoredFields_signature (n : Names) (idx : Nat → Nat) {c : Compiler} {p : PublicBlock}
    {shadow : Block} {aux : List Auxiliary} {layout : MutualLayout}
    {ctor : MutualConstructorLayout} {shapes : List RestoredFieldShape}
    (h : ReadsRestoredFields c p shadow aux layout ctor shapes) {i : Nat} {field walked : VLean.Expr}
    {ds : List VLean.Expr} {former : Nat} {indices : List VLean.Expr}
    (hf : ctor.fields[i]? = some field) (hw : ctor.walked[i]? = some walked)
    (hs : shapes[i]? = some (.recursive ds former indices)) :
    ∃ np, PublicParameterCount c p former np ∧
      ∃ e, Restore (restoration c p shadow aux) layout.params walked e ∧
        ReadsSignature (restoredSignature n idx np ds former indices) (term n idx e) :=
  readsRestoredField_signature n idx (h.2.2 i field walked _ hf hw hs)

/-- **The paired copies of a constructor have one signature per recursive field.** Two copies of
one source former read the same field shapes (`AllCopiedFieldsAgree`), so both of their restored
fields translate to the same literal signature, at the parameter count of the former. The
parameter count of a former must be unique (`hnp`); the free-variable renumbering is shared. -/
theorem copiedFieldsSignatures (n : Names) (idx : Nat → Nat) {c : Compiler} {p : PublicBlock}
    {shadow : Block} {layout : MutualLayout} {aux : List Auxiliary}
    (agree : AllCopiedFieldsAgree c p shadow layout aux)
    (hnp : ∀ former a b, PublicParameterCount c p former a → PublicParameterCount c p former b → a = b)
    {i j k : Nat} {a b : Auxiliary} {ma mb : MutualMemberLayout} {ca cb : MutualConstructorLayout}
    (lt : i < j) (atA : aux[i]? = some a) (atB : aux[j]? = some b)
    (same : a.source.former.index = b.source.former.index) (valid : k < a.source.ctors.length)
    (mA : layout.members[p.original.members.length + i]? = some ma)
    (mB : layout.members[p.original.members.length + j]? = some mb)
    (cA : ma.ctors[k]? = some ca) (cB : mb.ctors[k]? = some cb) :
    ∃ shapes : List RestoredFieldShape, ∀ (f : Nat) ds former indices fieldA walkedA fieldB walkedB,
      shapes[f]? = some (.recursive ds former indices) →
      ca.fields[f]? = some fieldA → ca.walked[f]? = some walkedA →
      cb.fields[f]? = some fieldB → cb.walked[f]? = some walkedB →
      ∃ np, PublicParameterCount c p former np ∧
        (∃ e, Restore (restoration c p shadow aux) layout.params walkedA e ∧
          ReadsSignature (restoredSignature n idx np ds former indices) (term n idx e)) ∧
        (∃ e, Restore (restoration c p shadow aux) layout.params walkedB e ∧
          ReadsSignature (restoredSignature n idx np ds former indices) (term n idx e)) := by
  obtain ⟨ma', mb', ca', cb', shapes, maHit, mbHit, caHit, cbHit, -, -, -, -, -, read₁, read₂⟩ :=
    agree i j k a b lt atA atB same valid
  obtain rfl : ma' = ma := Option.some.inj (maHit.symm.trans mA)
  obtain rfl : mb' = mb := Option.some.inj (mbHit.symm.trans mB)
  obtain rfl : ca' = ca := Option.some.inj (caHit.symm.trans cA)
  obtain rfl : cb' = cb := Option.some.inj (cbHit.symm.trans cB)
  refine ⟨shapes, fun f ds former indices fieldA walkedA fieldB walkedB hs hfa hwa hfb hwb => ?_⟩
  obtain ⟨npA, pcA, eA, rA, sigA⟩ := readsRestoredFields_signature n idx read₁ hfa hwa hs
  obtain ⟨npB, pcB, eB, rB, sigB⟩ := readsRestoredFields_signature n idx read₂ hfb hwb hs
  obtain rfl : npB = npA := hnp former _ _ pcB pcA
  exact ⟨npB, pcB, ⟨eA, rA, sigA⟩, ⟨eB, rB, sigB⟩⟩

/-- Two fields read at one signature have the equal `shapeOf` the uniform-fields walk compares. -/
theorem shapeOf_eq_of_readsSignature {np : Nat} {sig : FieldShape np} {f g : ConLeche.Expr}
    (hf : ReadsSignature sig f) (hg : ReadsSignature sig g) :
    ∃ t₁ l₁ u₁ t₂ l₂ u₂, f.stripPis sig.telescope.length = some (t₁, l₁) ∧
      l₁.getAppFn = .const sig.head u₁ ∧ g.stripPis sig.telescope.length = some (t₂, l₂) ∧
      l₂.getAppFn = .const sig.head u₂ ∧ shapeOf np t₁ sig.head l₁ = shapeOf np t₂ sig.head l₂ := by
  obtain ⟨t₁, l₁, u₁, s₁, h₁, e₁⟩ := hf
  obtain ⟨t₂, l₂, u₂, s₂, h₂, e₂⟩ := hg
  exact ⟨t₁, l₁, u₁, t₂, l₂, u₂, s₁, h₁, s₂, h₂, e₁.trans e₂.symm⟩

end VLean.Families.NestedRestoredSignatures
