import Spec.Rules.Families.NestedPublicNormalization
import Proof.Families.NestedSourceView

/-!
# Decoding encoded terms, and finite rigid and inert readings

`encode ps` sends a raw term to a con-leche term: a constant slot `i` becomes the numeric name
`.num .anonymous i` and a level parameter index the name at that index of `ps`. `decodeLevel ps` and
`decodeExpr ps` are finite partial inverses: a success re-encodes exactly (`decodeExpr_sound`). No
converse is claimed.

On the decoded raw term, `rawRigidB` and `rawInertB` read the head from the stage's fixed `isInd`
column and the view's positive constant lookup (any stored constant at that name: a theorem entry of
the new formers is enough, no `indInfo` tag is read). `encodedRigidB` and `encodedInertB` combine the
decoding with the closedness test. Soundness (`encodedRigidB_sound`, `encodedInertB_sound`) uses only
that the view is a source view of the stage's source environment, which supplies each looked-up
constant's type fact; the head read is the numeric slot.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedDecodeView
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested.PublicCheck VLean.CoreSoundness
  VLean.FamilySoundness.NestedSourceView

/-! ## Decoding -/

/-- The index of a level-parameter name in `ps`. -/
def paramIndex (ps : List ConLeche.Name) (n : ConLeche.Name) : Option Nat :=
  (List.range ps.length).find? fun i => ps[i]? == some n

theorem paramIndex_sound {ps : List ConLeche.Name} {n : ConLeche.Name} {i : Nat}
    (h : paramIndex ps n = some i) : ps[i]? = some n := by
  unfold paramIndex at h
  have := List.find?_some h
  simpa using this

def decodeLevel (ps : List ConLeche.Name) : ConLeche.Level → Option Level
  | .zero => some .zero
  | .param n => (paramIndex ps n).map .param
  | .succ u => (decodeLevel ps u).map .succ
  | .max u v => do pure (.max (← decodeLevel ps u) (← decodeLevel ps v))
  | .imax u v => do pure (.imax (← decodeLevel ps u) (← decodeLevel ps v))

def decodeLevels (ps : List ConLeche.Name) : List ConLeche.Level → Option (List Level)
  | [] => some []
  | u :: us => do pure ((← decodeLevel ps u) :: (← decodeLevels ps us))

/-- The numeric slot a constant name encodes. -/
def decodeConst : ConLeche.Name → Option Nat
  | .num .anonymous i => some i
  | _ => none

def decodeExpr (ps : List ConLeche.Name) : ConLeche.Expr → Option Expr
  | .bvar i => some (.bvar i)
  | .fvar i t => do pure (.fvar i (← decodeExpr ps t))
  | .sort u => do pure (.sort (← decodeLevel ps u))
  | .const n us => do pure (.const (← decodeConst n) (← decodeLevels ps us))
  | .app f a => do pure (.app (← decodeExpr ps f) (← decodeExpr ps a))
  | .lam a b => do pure (.lam (← decodeExpr ps a) (← decodeExpr ps b))
  | .forallE a b => do pure (.pi (← decodeExpr ps a) (← decodeExpr ps b))
  | .letE t v b => do pure (.letE (← decodeExpr ps t) (← decodeExpr ps v) (← decodeExpr ps b))
  | .lit (.natVal n) => some (.natLit n)
  | .lit (.strVal s) => some (.strLit s)
  | .proj s i e => do pure (.proj (← decodeConst s) i (← decodeExpr ps e))

theorem decodeLevel_sound (ps : List ConLeche.Name) :
    ∀ {l : ConLeche.Level} {u : Level}, decodeLevel ps l = some u →
      level (declarationNames indexNames ps) u = l
  | .zero, u, h => by simp [decodeLevel] at h; subst h; rfl
  | .param n, u, h => by
    simp only [decodeLevel, Option.map_eq_some_iff] at h
    obtain ⟨i, hi, rfl⟩ := h
    have := paramIndex_sound hi
    simp [level, declarationNames, this]
  | .succ v, u, h => by
    simp only [decodeLevel, Option.map_eq_some_iff] at h
    obtain ⟨w, hw, rfl⟩ := h
    simp [level, decodeLevel_sound ps hw]
  | .max a b, u, h => by
    simp only [decodeLevel, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    simp [level, decodeLevel_sound ps hx, decodeLevel_sound ps hy]
  | .imax a b, u, h => by
    simp only [decodeLevel, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    simp [level, decodeLevel_sound ps hx, decodeLevel_sound ps hy]

theorem decodeLevels_sound (ps : List ConLeche.Name) :
    ∀ {ls : List ConLeche.Level} {us : List Level}, decodeLevels ps ls = some us →
      us.map (level (declarationNames indexNames ps)) = ls
  | [], us, h => by simp [decodeLevels] at h; subst h; rfl
  | l :: ls, us, h => by
    simp only [decodeLevels, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨x, hx, ys, hys, rfl⟩ := h
    simp [decodeLevel_sound ps hx, decodeLevels_sound ps hys]

theorem decodeConst_sound {n : ConLeche.Name} {i : Nat} (h : decodeConst n = some i) :
    indexNames.constant i = n := by
  cases n with
  | num p k =>
    cases p with
    | anonymous => simp [decodeConst] at h; subst h; rfl
    | _ => simp [decodeConst] at h
  | _ => simp [decodeConst] at h

/-- **A successful decoding re-encodes exactly.** -/
theorem decodeExpr_sound (ps : List ConLeche.Name) :
    ∀ {e : ConLeche.Expr} {r : Expr}, decodeExpr ps e = some r → encode ps r = e
  | .bvar i, r, h => by simp [decodeExpr] at h; subst h; rfl
  | .fvar i t, r, h => by
    simp only [decodeExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨x, hx, rfl⟩ := h
    have := decodeExpr_sound ps hx
    simp only [encode] at this ⊢
    simp [term, this]
  | .sort u, r, h => by
    simp only [decodeExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨x, hx, rfl⟩ := h
    simp [encode, term, decodeLevel_sound ps hx]
  | .const n us, r, h => by
    simp only [decodeExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨i, hi, xs, hxs, rfl⟩ := h
    simp only [encode, term]
    rw [show (declarationNames indexNames ps).constant i = n from decodeConst_sound hi,
      decodeLevels_sound ps hxs]
  | .app f a, r, h => by
    simp only [decodeExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    have h1 := decodeExpr_sound ps hx
    have h2 := decodeExpr_sound ps hy
    simp only [encode] at h1 h2 ⊢
    simp [term, h1, h2]
  | .lam a b, r, h => by
    simp only [decodeExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    have h1 := decodeExpr_sound ps hx
    have h2 := decodeExpr_sound ps hy
    simp only [encode] at h1 h2 ⊢
    simp [term, h1, h2]
  | .forallE a b, r, h => by
    simp only [decodeExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    have h1 := decodeExpr_sound ps hx
    have h2 := decodeExpr_sound ps hy
    simp only [encode] at h1 h2 ⊢
    simp [term, h1, h2]
  | .letE t v b, r, h => by
    simp only [decodeExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := h
    have h1 := decodeExpr_sound ps hx
    have h2 := decodeExpr_sound ps hy
    have h3 := decodeExpr_sound ps hz
    simp only [encode] at h1 h2 h3 ⊢
    simp [term, h1, h2, h3]
  | .lit (.natVal n), r, h => by simp [decodeExpr] at h; subst h; rfl
  | .lit (.strVal s), r, h => by simp [decodeExpr] at h; subst h; rfl
  | .proj s i e, r, h => by
    simp only [decodeExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨c, hc, x, hx, rfl⟩ := h
    have h1 := decodeExpr_sound ps hx
    simp only [encode] at h1 ⊢
    simp only [term]
    rw [show (declarationNames indexNames ps).constant c = s from decodeConst_sound hc, h1]

/-! ## Head support -/

/-- **What the head readings need of a view**: every inductive slot of the stage that the view stores
(at any kind) has a type fact in the stage's source environment. A source view of the stage supplies
it; a view of computed entries (the generated recursors, whose types are not published at the stage)
need only supply it for the formers. -/
def HeadSupport (stage : Context) (view : ConLeche.Env) : Prop :=
  ∀ (i : Nat) (ci : ConLeche.ConstantInfo),
    (stage.2.isInd i = true ∨ stage.1.kind i = .axiomSlot ∨ stage.1.kind i = .opaqueSlot) →
    view.find? (indexNames.constant i) = some ci → ∃ (arity : Nat) (t : Expr) (q : Nat),
      stage.1.constType i arity t q

/-- A source view of the stage's source environment has head support. -/
theorem headSupport_of_sourceView {stage : Context} {view : ConLeche.Env}
    (hv : SourceView stage.1 indexNames view) : HeadSupport stage view := by
  intro i ci _ hci
  obtain ⟨c, arity, q, t, hkey, hct, -⟩ := hv _ ci hci
  have hc : c = i := by simpa [indexNames] using hkey.symm
  subst hc
  exact ⟨arity, t, q, hct⟩

/-! ## Heads -/

/-- The head of a raw application spine. -/
def rawHead : Expr → Expr
  | .app f _ => rawHead f
  | e => e

theorem spine_rawHead : ∀ e : Expr, ∃ args, Spine e (rawHead e) args
  | .app f x => by
    obtain ⟨args, h⟩ := spine_rawHead f
    exact ⟨args ++ [x], by simpa only [rawHead] using Spine.spine_app f x _ args h⟩
  | .bvar _ => ⟨[], by simp only [rawHead]; exact Spine.spine_head _ (by intro f a h; cases h)⟩
  | .fvar _ _ => ⟨[], by simp only [rawHead]; exact Spine.spine_head _ (by intro f a h; cases h)⟩
  | .sort _ => ⟨[], by simp only [rawHead]; exact Spine.spine_head _ (by intro f a h; cases h)⟩
  | .const _ _ => ⟨[], by simp only [rawHead]; exact Spine.spine_head _ (by intro f a h; cases h)⟩
  | .lam _ _ => ⟨[], by simp only [rawHead]; exact Spine.spine_head _ (by intro f a h; cases h)⟩
  | .pi _ _ => ⟨[], by simp only [rawHead]; exact Spine.spine_head _ (by intro f a h; cases h)⟩
  | .letE _ _ _ => ⟨[], by simp only [rawHead]; exact Spine.spine_head _ (by intro f a h; cases h)⟩
  | .proj _ _ _ => ⟨[], by simp only [rawHead]; exact Spine.spine_head _ (by intro f a h; cases h)⟩
  | .natLit _ => ⟨[], by simp only [rawHead]; exact Spine.spine_head _ (by intro f a h; cases h)⟩
  | .strLit _ => ⟨[], by simp only [rawHead]; exact Spine.spine_head _ (by intro f a h; cases h)⟩

/-- A spine head that is a free variable, or a numeric slot that is an inductive slot of the stage
and stored in the view (at any constant kind). -/
def headB (stage : Context) (view : ConLeche.Env) (e : Expr) : Bool :=
  match rawHead e with
  | .fvar _ _ => true
  | .const i _ => stage.2.isInd i && (view.find? (indexNames.constant i)).isSome
  | _ => false

theorem headB_cases {stage : Context} {view : ConLeche.Env} (hv : HeadSupport stage view)
    {e : Expr} (h : headB stage view e = true) :
    (∃ i ty args, Spine e (.fvar i ty) args) ∨
      ∃ i arity q us args t, Spine e (.const i us) args ∧ stage.1.constType i arity t q ∧
        stage.2.isInd i = true := by
  obtain ⟨args, sp⟩ := spine_rawHead e
  unfold headB at h
  cases hh : rawHead e with
  | fvar i ty => rw [hh] at sp; exact Or.inl ⟨i, ty, args, sp⟩
  | const i us =>
    rw [hh] at sp h
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨ind, ci, hci⟩ := h
    obtain ⟨arity, t, q, hct⟩ := hv i ci (Or.inl ind) hci
    exact Or.inr ⟨i, arity, q, us, args, t, sp, hct, ind⟩
  | _ => rw [hh] at h; simp at h

/-- A spine head that is an axiom or opaque slot without eliminator or `Nat` class, stored in the view. -/
def constHeadB (stage : Context) (view : ConLeche.Env) (e : Expr) : Bool :=
  match rawHead e with
  | .const i _ =>
    (match stage.1.kind i with | .axiomSlot | .opaqueSlot => true | _ => false) &&
      stage.1.eliminator i == false && stage.1.natOpClass i == 0 &&
      (view.find? (indexNames.constant i)).isSome
  | _ => false

theorem constHeadB_cases {stage : Context} {view : ConLeche.Env} (hv : HeadSupport stage view)
    {e : Expr} (h : constHeadB stage view e = true) :
    ∃ i arity q us args t, Spine e (.const i us) args ∧ stage.1.constType i arity t q ∧
      (stage.1.kind i = .axiomSlot ∨ stage.1.kind i = .opaqueSlot) ∧ stage.1.eliminator i = false ∧
      stage.1.natOpClass i = 0 := by
  obtain ⟨args, sp⟩ := spine_rawHead e
  unfold constHeadB at h
  cases hh : rawHead e with
  | const i us =>
    rw [hh] at sp h
    simp only [Bool.and_eq_true, Option.isSome_iff_exists, beq_iff_eq] at h
    obtain ⟨⟨⟨hk, he⟩, hn⟩, ci, hci⟩ := h
    have kind : stage.1.kind i = .axiomSlot ∨ stage.1.kind i = .opaqueSlot := by
      cases hkk : stage.1.kind i <;> simp [hkk] at hk <;> simp
    obtain ⟨arity, t, q, hct⟩ := hv i ci (Or.inr kind) hci
    exact ⟨i, arity, q, us, args, t, sp, hct, kind, he, hn⟩
  | _ => rw [hh] at h; simp at h

/-! ## Rigid and inert readings -/

/-- A raw term that is a `∀`, a free-variable spine or the spine of a stored inductive slot. -/
def rawRigidB (stage : Context) (view : ConLeche.Env) : Expr → Bool
  | .pi _ _ => true
  | e => headB stage view e

/-- The same together with sorts and `λ`s. -/
def rawInertB (stage : Context) (view : ConLeche.Env) : Expr → Bool
  | .sort _ | .pi _ _ | .lam _ _ => true
  | e => headB stage view e || constHeadB stage view e

theorem rawRigidB_sound {stage : Context} {view : ConLeche.Env} (hv : HeadSupport stage view)
    {e : Expr} (h : rawRigidB stage view e = true) : RigidTerm stage e := by
  cases e with
  | pi a b => exact .pi a b
  | _ =>
    rcases headB_cases hv (by simpa [rawRigidB] using h) with ⟨i, ty, args, sp⟩ |
      ⟨i, arity, q, us, args, t, sp, ct, ind⟩
    · exact .fvar _ i ty args sp
    · exact .family _ i arity q us args t sp ct ind

theorem rawInertB_sound {stage : Context} {view : ConLeche.Env} (hv : HeadSupport stage view)
    {e : Expr} (h : rawInertB stage view e = true) : Inert stage e := by
  cases e with
  | sort u => exact .sort u
  | pi a b => exact .pi a b
  | lam a b => exact .lam a b
  | _ =>
    have h' := h
    simp only [rawInertB, Bool.or_eq_true] at h'
    rcases h' with hh | hc
    · rcases headB_cases hv hh with ⟨i, ty, args, sp⟩ | ⟨i, arity, q, us, args, t, sp, ct, ind⟩
      · exact .fvar _ i ty args sp
      · exact .family _ i arity q us args t sp ct ind
    · obtain ⟨i, arity, q, us, args, t, sp, ct, kind, he, hn⟩ := constHeadB_cases hv hc
      exact .constant _ i arity q us args t sp ct kind he hn

/-- **A closed encoded rigid term, decided**: the decoding of the term is rigid at the stage. -/
def encodedRigidB (stage : Context) (view : ConLeche.Env) (ps : List ConLeche.Name)
    (e : ConLeche.Expr) : Bool :=
  e.looseBVarsBounded 0 &&
    match decodeExpr ps e with
    | some r => rawRigidB stage view r
    | none => false

theorem encodedRigidB_sound {stage : Context} {view : ConLeche.Env}
    (hv : HeadSupport stage view) {ps : List ConLeche.Name} {e : ConLeche.Expr}
    (h : encodedRigidB stage view ps e = true) : EncodedRigid stage ps e := by
  unfold encodedRigidB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hc, hd⟩ := h
  cases hr : decodeExpr ps e with
  | none => simp [hr] at hd
  | some r =>
    rw [hr] at hd
    exact ⟨hc, r, decodeExpr_sound ps hr, rawRigidB_sound hv hd⟩

/-- **An encoded inert term, decided.** -/
def encodedInertB (stage : Context) (view : ConLeche.Env) (ps : List ConLeche.Name)
    (e : ConLeche.Expr) : Bool :=
  match decodeExpr ps e with
  | some r => rawInertB stage view r
  | none => false

theorem encodedInertB_sound {stage : Context} {view : ConLeche.Env}
    (hv : HeadSupport stage view) {ps : List ConLeche.Name} {e : ConLeche.Expr}
    (h : encodedInertB stage view ps e = true) : RawInert stage ps e := by
  unfold encodedInertB at h
  cases hr : decodeExpr ps e with
  | none => simp [hr] at h
  | some r =>
    rw [hr] at h
    exact ⟨r, decodeExpr_sound ps hr, rawInertB_sound hv h⟩

end VLean.FamilySoundness.NestedDecodeView
