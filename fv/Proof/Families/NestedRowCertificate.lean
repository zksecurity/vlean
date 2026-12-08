import Proof.Families.NestedWalkedGenerator
import Proof.Families.NestedKeySelectionCertificate

/-!
# The selected row premises, decided

`rowCertB env p formerTys g rd c x T e` is a finite Boolean check of one recorded row `e` of class
`c`'s public constructor `x` against a reference telescope `T` (the walked datum `x.tyN`, or the
declared specialization `x.tyD`). It checks:

* the constructor names agree;
* the erased telescopes are related field by field (`teleRelB (specsOf g x) (ER T) (ER e.ty)`);
* the class's minor-premise slot reads successfully (`classMinorSlot`, a finite parser read of the
  class reading), the row's own opening has `x.nF` fields, and `classFieldsOf` over it is `x.kinds`;
* for every recursive field of `x.kinds`, at the canonical erased opening, the leaf is headed by the
  callee class's inductive, its parameters applied at that head mention a block member (`nestOcc`),
  and `keyMatchLiteralB` holds for the callee class at the leaf's levels and parameters.

`rowCertB_sound` shows success gives both `RowRef p g rd c x T e` and `RowMatchLiteral env p
formerTys g x e`. No checker operation, `whnf`, `isDefEq`, `inferType` or `LiteralInfer` is involved;
the slot and the field kinds are pure finite parser reads, and the equations with the statement's
universally quantified slot read follow from the function being a function.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRowCertificate
open ConLeche VLean.FamilySoundness.NestedWalkedGenerator VLean.FamilySoundness.NestedPublicRows
  VLean.FamilySoundness.NestedPublicGenerator VLean.FamilySoundness.NestedKeySelectionCertificate
  VLean.FamilySoundness.NestedLiteralMatching
open VLean.Families.NestedGeneratedRule (ER)

/-- **The leaf reading of one recursive field, decided.** -/
def leafB (env : Env) (p : BlockShape) (formerTys : List ConLeche.Expr) (g : ClassGen) (x : ClassCtor)
    (e : NestCtorNf) (i t tele : Nat) : Bool :=
  match canonLeaf (p.nP + p.k) x.nF e.ty i tele with
  | none => false
  | some (_, l) =>
    match l.getAppFn with
    | .const n us =>
      n == (g.cls.getD t default).ind &&
        (ConLeche.Expr.mkAppN (.const (g.cls.getD t default).ind us)
          (l.getAppArgs.take (g.cls.getD t default).nPc)).nestOcc p.memberNames 0 0 &&
        keyMatchLiteralB env p formerTys (g.cls.getD t default) us
          (l.getAppArgs.take (g.cls.getD t default).nPc)
    | _ => false

/-- **The kinds reading, decided**: the slot, the row's opening and `classFieldsOf`. -/
def kindsB (p : BlockShape) (rd : ClassRead) (c : Nat) (x : ClassCtor) (e : NestCtorNf) : Bool :=
  match classMinorSlot (m := CheckM) rd c x.cv.name with
  | .error _ => false
  | .ok (_, ihs) =>
    match openPisAtFvars x.nF e.ty (p.nP + p.k) with
    | none => false
    | some (fvs, _) =>
      match classFieldsOf (m := CheckM) p x.cv.name ihs 0 fvs with
      | .ok ks => ks == x.kinds
      | .error _ => false

/-- **A selected row, decided.** -/
def rowCertB (env : Env) (p : BlockShape) (formerTys : List ConLeche.Expr) (g : ClassGen)
    (rd : ClassRead) (c : Nat) (x : ClassCtor) (T : ConLeche.Expr) (e : NestCtorNf) : Bool :=
  e.ctor == x.cv.name && teleRelB (specsOf g x) (ER T) (ER e.ty) && kindsB p rd c x e &&
    (List.range x.kinds.length).all fun i =>
      match x.kinds.getD i .ordinary with
      | .ordinary => true
      | .recursive t tele => leafB env p formerTys g x e i t tele

theorem leafB_sound {env : Env} {p : BlockShape} {formerTys : List ConLeche.Expr} {g : ClassGen}
    {x : ClassCtor} {e : NestCtorNf} {i t tele : Nat} (h : leafB env p formerTys g x e i t tele = true) :
    ∃ bs l us, canonLeaf (p.nP + p.k) x.nF e.ty i tele = some (bs, l) ∧
      l.getAppFn = .const (g.cls.getD t default).ind us ∧
      (ConLeche.Expr.mkAppN (.const (g.cls.getD t default).ind us)
        (l.getAppArgs.take (g.cls.getD t default).nPc)).nestOcc p.memberNames 0 0 = true ∧
      KeyMatchLiteral env p formerTys (g.cls.getD t default) us
        (l.getAppArgs.take (g.cls.getD t default).nPc) := by
  unfold leafB at h
  cases hc : canonLeaf (p.nP + p.k) x.nF e.ty i tele with
  | none => simp [hc] at h
  | some q =>
    obtain ⟨bs, l⟩ := q
    simp only [hc] at h
    cases hf : l.getAppFn <;> simp only [hf] at h <;> try (simp at h; done)
    rename_i n us
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hn, hocc⟩, hkm⟩ := h
    subst hn
    exact ⟨bs, l, us, rfl, hf, hocc, keyMatchLiteralB_sound _ _ _ _ hkm⟩

theorem kindsB_sound {p : BlockShape} {rd : ClassRead} {c : Nat} {x : ClassCtor} {e : NestCtorNf}
    (h : kindsB p rd c x e = true) :
    ∀ s ihs, classMinorSlot (m := CheckM) rd c x.cv.name = .ok (s, ihs) →
      ∃ fvs r, openPisAtFvars x.nF e.ty (p.nP + p.k) = some (fvs, r) ∧
        classFieldsOf (m := CheckM) p x.cv.name ihs 0 fvs = .ok x.kinds := by
  intro s ihs hs
  unfold kindsB at h
  cases hslot : classMinorSlot (m := CheckM) rd c x.cv.name with
  | error _ => simp [hslot] at h
  | ok q =>
    obtain ⟨s0, ihs0⟩ := q
    rw [hslot] at hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hs)
    simp only [hslot] at h
    cases hop : openPisAtFvars x.nF e.ty (p.nP + p.k) with
    | none => simp [hop] at h
    | some q =>
      obtain ⟨fvs, r⟩ := q
      simp only [hop] at h
      cases hk : classFieldsOf (m := CheckM) p x.cv.name ihs0 0 fvs with
      | error _ => simp [hk] at h
      | ok ks =>
        simp only [hk, beq_iff_eq] at h
        subst h
        exact ⟨fvs, r, rfl, hk⟩

/-- **A decided row is a public row against the reference telescope and a literal class match.** -/
theorem rowCertB_sound {env : Env} {p : BlockShape} {formerTys : List ConLeche.Expr} {g : ClassGen}
    {rd : ClassRead} {c : Nat} {x : ClassCtor} {T : ConLeche.Expr} {e : NestCtorNf}
    (h : rowCertB env p formerTys g rd c x T e = true) :
    RowRef p g rd c x T e ∧ RowMatchLiteral env p formerTys g x e := by
  unfold rowCertB at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hctor, htele⟩, hkinds⟩, hleaf⟩ := h
  have leaf : ∀ (i t tele : Nat), x.kinds.getD i .ordinary = .recursive t tele →
      leafB env p formerTys g x e i t tele = true := by
    intro i t tele hk
    have hi : i < x.kinds.length := by
      rcases Nat.lt_or_ge i x.kinds.length with hi | hn
      · exact hi
      · exfalso
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hn] at hk
        simp at hk
    have := hleaf i hi
    rw [hk] at this
    exact this
  refine ⟨⟨hctor, htele, kindsB_sound hkinds, fun i t tele hk => ?_⟩, fun i t tele hk => ?_⟩
  · obtain ⟨bs, l, us, hc, hh, hocc, -⟩ := leafB_sound (leaf i t tele hk)
    exact ⟨bs, l, us, hc, hh, hocc⟩
  · obtain ⟨bs, l, us, hc, hh, -, hkm⟩ := leafB_sound (leaf i t tele hk)
    exact ⟨bs, l, us, hc, hh, hkm⟩

/-- The row against the walked datum of the public constructor. -/
theorem rowCertB_sound_tyN {env : Env} {p : BlockShape} {formerTys : List ConLeche.Expr} {g : ClassGen}
    {rd : ClassRead} {c : Nat} {x : ClassCtor} {e : NestCtorNf}
    (h : rowCertB env p formerTys g rd c x x.tyN e = true) :
    RowRef p g rd c x x.tyN e ∧ RowMatchLiteral env p formerTys g x e :=
  rowCertB_sound h

/-- The row against the declared specialization: the earlier public row. -/
theorem rowCertB_sound_tyD {env : Env} {p : BlockShape} {formerTys : List ConLeche.Expr} {g : ClassGen}
    {rd : ClassRead} {c : Nat} {x : ClassCtor} {e : NestCtorNf}
    (h : rowCertB env p formerTys g rd c x x.tyD e = true) :
    RowRef p g rd c x x.tyD e ∧ RowMatchLiteral env p formerTys g x e :=
  rowCertB_sound h

/-- The four clauses of `rowCertB` separately, for diagnosing a failure: constructor name, telescope
relation, kinds reading, leaf readings. -/
def rowDiag (env : Env) (p : BlockShape) (formerTys : List ConLeche.Expr) (g : ClassGen)
    (rd : ClassRead) (c : Nat) (x : ClassCtor) (T : ConLeche.Expr) (e : NestCtorNf) :
    Bool × Bool × Bool × Bool :=
  (e.ctor == x.cv.name, teleRelB (specsOf g x) (ER T) (ER e.ty), kindsB p rd c x e,
    (List.range x.kinds.length).all fun i =>
      match x.kinds.getD i .ordinary with
      | .ordinary => true
      | .recursive t tele => leafB env p formerTys g x e i t tele)

theorem rowCertB_iff_diag {env : Env} {p : BlockShape} {formerTys : List ConLeche.Expr} {g : ClassGen}
    {rd : ClassRead} {c : Nat} {x : ClassCtor} {T : ConLeche.Expr} {e : NestCtorNf} :
    rowCertB env p formerTys g rd c x T e = true ↔
      (let d := rowDiag env p formerTys g rd c x T e; d.1 && d.2.1 && d.2.2.1 && d.2.2.2) = true := by
  simp [rowCertB, rowDiag, Bool.and_assoc]

/-- **Every recorded row of a class's constructor, decided.** -/
def rowsCertB (env : Env) (p : BlockShape) (formerTys : List ConLeche.Expr) (g : ClassGen)
    (rd : ClassRead) (c : Nat) (x : ClassCtor) (T : ConLeche.Expr) (es : List NestCtorNf) : Bool :=
  es.all fun e => rowCertB env p formerTys g rd c x T e

theorem rowsCertB_sound {env : Env} {p : BlockShape} {formerTys : List ConLeche.Expr} {g : ClassGen}
    {rd : ClassRead} {c : Nat} {x : ClassCtor} {T : ConLeche.Expr} {es : List NestCtorNf}
    (h : rowsCertB env p formerTys g rd c x T es = true) :
    ∀ e ∈ es, RowRef p g rd c x T e ∧ RowMatchLiteral env p formerTys g x e := by
  intro e he
  exact rowCertB_sound (List.all_eq_true.mp h e he)

end VLean.FamilySoundness.NestedRowCertificate
