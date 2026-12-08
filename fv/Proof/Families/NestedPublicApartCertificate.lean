import Spec.Rules.Families.NestedPublicSelection
import Proof.Families.NestedPublicInferCertificate
import Proof.Families.NestedPublicCompareCertificate
import Proof.Families.NestedKeySelectionCertificate

/-!
# The finite producer of the public apartness and key selection

`apartAtB` decides `ApartAt` (and `argsApartAtB` decides `ApartArgsAt`) by a bounded descent: a pair of
rigid terms is apart by a direct head or length separation, by two different atomic heads of
sort-telescope types whose own sorts are positively nonzero, or by equal heads and spines whose
arguments are equal up to sort levels until one apart pair. Every typing is `inferAtTypeG`. The
predicates the Spec states are read directly: `ApartInert` from the stage's `isInd` column and the view's
lookup (the type fact comes from `HeadSupport`), `nonProofHead`, `endsInSort`, and
`Level.isEquiv u .zero = some false`.

`paramApartAtB`, `paramsApartAtB` and `keyApartAtB` decide `ParamApartAt`, `ParamsApartAt` and
`KeyApartAt`. The universe-apart branch of `KeyApartAt` requires `Level.isEquivList M.lvls us = some false`,
never `(… == some true) = false`.

Soundness assumes `HeadSupport stage view` and that the literal slots come from literal-basis entries.
No checker operation is run.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicApartCertificate
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested.PublicCheck VLean.CoreSoundness
  VLean.FamilySoundness.NestedDecodeView VLean.FamilySoundness.NestedViewCertificate
  VLean.FamilySoundness.NestedPublicInferCertificate VLean.FamilySoundness.NestedPublicCompareCertificate

section Apart
variable (natSlot strSlot : Option Nat) (stage : Context) (view : ConLeche.Env)
  (ps : List ConLeche.Name) (nfuel tfuel d : Nat)

/-- A free-variable or staged-family spine, decided. -/
def apartInertB : ConLeche.Expr → Bool
  | .fvar _ _ => true
  | .const n _ =>
    match decodeConst n with
    | some i => stage.2.isInd i && (view.find? n).isSome
    | none => false
  | .app f _ => apartInertB f
  | _ => false

/-- The head or length separations, decided. -/
def directAtB : ConLeche.Expr → ConLeche.Expr → Bool
  | .fvar i _, .fvar j _ => i != j
  | .const n _, .const m _ => n != m
  | .fvar _ _, .const _ _ => true
  | .const _ _, .fvar _ _ => true
  | .fvar _ _, .app _ _ => true
  | .app _ _, .fvar _ _ => true
  | .const _ _, .app _ _ => true
  | .app _ _, .const _ _ => true
  | .app f a, .app g b => (ConLeche.Expr.app f a).getAppArgs.length != (ConLeche.Expr.app g b).getAppArgs.length
  | _, _ => false

/-- A term typed by a sort, decided. -/
def sortTypedAtB (e : ConLeche.Expr) : Bool :=
  match inferAtTypeG natSlot strSlot stage view ps nfuel tfuel d e with
  | some (.sort _) => true
  | _ => false

/-- `ApartPairAt`'s standing facts, decided. -/
def pairAtB (x y : ConLeche.Expr) : Bool :=
  apartInertB stage view x && apartInertB stage view y && !(x == y) && sortTypedAtB natSlot strSlot stage view ps nfuel tfuel d x &&
    sortTypedAtB natSlot strSlot stage view ps nfuel tfuel d y && (nonProofHead view x || nonProofHead view y)

/-- `ApartHeadData`, decided: the head's type is a telescope into a sort whose own sort is nonzero. -/
def headDataAtB (h : ConLeche.Expr) : Bool :=
  match inferAtTypeG natSlot strSlot stage view ps nfuel tfuel d h with
  | some T =>
    endsInSort T &&
      match inferAtTypeG natSlot strSlot stage view ps nfuel tfuel d T with
      | some (.sort u) => ConLeche.Level.isEquiv u .zero == some false
      | _ => false
  | none => false

/-- `ApartHeadsAt`, decided. -/
def headsAtB (h1 h2 : ConLeche.Expr) : Bool :=
  apartInertB stage view h1 && apartInertB stage view h2 && !(h1 == h2) && directAtB h1 h2 &&
    (nonProofHead view h1 || nonProofHead view h2) && headDataAtB natSlot strSlot stage view ps nfuel tfuel d h1 &&
    headDataAtB natSlot strSlot stage view ps nfuel tfuel d h2

mutual
/-- **`ApartAt`, decided** by a bounded descent. -/
def apartAtB : Nat → ConLeche.Expr → ConLeche.Expr → Bool
  | 0, _, _ => false
  | n + 1, x, y =>
    (pairAtB natSlot strSlot stage view ps nfuel tfuel d x y && directAtB x y) ||
    (match x, y with
      | .app f a, .app g b =>
        pairAtB natSlot strSlot stage view ps nfuel tfuel d x y &&
          ((ConLeche.Expr.app f a).getAppArgs.length == (ConLeche.Expr.app g b).getAppArgs.length) &&
          headsAtB natSlot strSlot stage view ps nfuel tfuel d (ConLeche.Expr.app f a).getAppFn
            (ConLeche.Expr.app g b).getAppFn
      | _, _ => false) ||
    (pairAtB natSlot strSlot stage view ps nfuel tfuel d x y && x.getAppFn == y.getAppFn &&
      x.getAppArgs.length == y.getAppArgs.length &&
      argsApartAtB n x.getAppArgs y.getAppArgs)

/-- **`ApartArgsAt`, decided**: equal up to sort levels until one apart pair. -/
def argsApartAtB : Nat → List ConLeche.Expr → List ConLeche.Expr → Bool
  | 0, _, _ => false
  | n + 1, a :: as, b :: bs =>
    apartAtB n a b || (levelShapeB a b && argsApartAtB n as bs)
  | _, _, _ => false
end

end Apart

/-! ## Soundness -/

section Sound
variable {source : Environment} {natSlot strSlot : Option Nat}
  (hNatE : ∀ s, natSlot = some s → ∃ x : NatEntry source, x.slot = s)
  (hStrE : ∀ s, strSlot = some s → ∃ x : StringEntry source, x.slot = s)
  {stage : Context} {view : ConLeche.Env} (hv : HeadSupport stage view)
  {ps : List ConLeche.Name} {nfuel tfuel d : Nat}

include hv in
theorem apartInertB_sound : ∀ {e : ConLeche.Expr}, apartInertB stage view e = true → ApartInert stage e
  | .fvar i t, _ => .fvar i t
  | .app f a, h => .app a (apartInertB_sound (by simpa [apartInertB] using h))
  | .const n us, h => by
    simp only [apartInertB] at h
    cases hd : decodeConst n with
    | none => simp [hd] at h
    | some i =>
      simp only [hd, Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨ind, ci, hci⟩ := h
      have hn := decodeConst_sound hd
      subst hn
      obtain ⟨arity, t, q, hct⟩ := hv i ci (Or.inl ind) hci
      exact .family i arity q t us hct ind
  | .bvar _, h | .sort _, h | .lam _ _, h | .forallE _ _, h | .letE _ _ _, h | .lit _, h
  | .proj _ _ _, h => by simp [apartInertB] at h

theorem directAtB_sound {x y : ConLeche.Expr} (h : directAtB x y = true) : DirectApart x y := by
  cases x <;> cases y <;> simp [directAtB] at h
  · exact .fvars h
  · exact .fvarConst
  · exact .fvarApp
  · exact .constFvar
  · exact .consts h
  · exact .constApp
  · exact .appFvar
  · exact .appConst
  · exact .lengths h

include hNatE hStrE hv in
theorem sortTypedAtB_sound {e : ConLeche.Expr}
    (h : sortTypedAtB natSlot strSlot stage view ps nfuel tfuel d e = true) :
    ∃ u, InferAt source stage ps view d e (.sort u) := by
  unfold sortTypedAtB at h
  split at h
  · rename_i u hu
    exact ⟨u, inferAtTypeG_sound natSlot strSlot hNatE hStrE hv nfuel _ _ _ _ hu⟩
  · contradiction

include hNatE hStrE hv in
theorem pairAtB_sound {x y : ConLeche.Expr}
    (h : pairAtB natSlot strSlot stage view ps nfuel tfuel d x y = true) :
    ApartPairAt source stage ps view d x y := by
  unfold pairAtB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨ix, iy⟩, ne⟩, tx⟩, ty⟩, np⟩ := h
  exact ⟨apartInertB_sound hv ix, apartInertB_sound hv iy, ne, sortTypedAtB_sound hNatE hStrE hv tx,
    sortTypedAtB_sound hNatE hStrE hv ty, np⟩

include hNatE hStrE hv in
theorem headDataAtB_sound {h : ConLeche.Expr}
    (hd : headDataAtB natSlot strSlot stage view ps nfuel tfuel d h = true) :
    ApartHeadData source stage ps view d h := by
  unfold headDataAtB at hd
  split at hd
  · rename_i T hT
    simp only [Bool.and_eq_true] at hd
    obtain ⟨he, hs⟩ := hd
    split at hs
    · rename_i u hu
      simp only [beq_iff_eq] at hs
      exact ⟨T, u, inferAtTypeG_sound natSlot strSlot hNatE hStrE hv nfuel _ _ _ _ hT, he,
        inferAtTypeG_sound natSlot strSlot hNatE hStrE hv nfuel _ _ _ _ hu, hs⟩
    · simp at hs
  · contradiction

include hNatE hStrE hv in
theorem headsAtB_sound {h1 h2 : ConLeche.Expr}
    (h : headsAtB natSlot strSlot stage view ps nfuel tfuel d h1 h2 = true) :
    ApartHeadsAt source stage ps view d h1 h2 := by
  unfold headsAtB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨i1, i2⟩, ne⟩, D⟩, np⟩, d1⟩, d2⟩ := h
  exact ⟨apartInertB_sound hv i1, apartInertB_sound hv i2, ne, directAtB_sound D, np,
    headDataAtB_sound hNatE hStrE hv d1, headDataAtB_sound hNatE hStrE hv d2⟩

include hNatE hStrE hv in
theorem apart_args_sound : ∀ n : Nat,
    (∀ x y, apartAtB natSlot strSlot stage view ps nfuel tfuel d n x y = true →
      ApartAt source stage ps view d x y) ∧
    (∀ as bs, argsApartAtB natSlot strSlot stage view ps nfuel tfuel d n as bs = true →
      ApartArgsAt source stage ps view d as bs) := by
  intro n
  induction n with
  | zero => exact ⟨fun x y h => by simp [apartAtB] at h, fun as bs h => by simp [argsApartAtB] at h⟩
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · intro x y h
      unfold apartAtB at h
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with (⟨hp, hd⟩ | h2) | ⟨⟨⟨hp, hfn⟩, hlen⟩, ha⟩
      · exact .direct (pairAtB_sound hNatE hStrE hv hp) (directAtB_sound hd)
      · cases x <;> cases y <;> simp at h2
        rename_i f a g b
        obtain ⟨⟨hp, hlen⟩, hh⟩ := h2
        exact .heads (pairAtB_sound hNatE hStrE hv hp) hlen (headsAtB_sound hNatE hStrE hv hh)
      · exact .spine (pairAtB_sound hNatE hStrE hv hp) hfn hlen (ih.2 _ _ ha)
    · intro as bs h
      cases as with
      | nil => simp [argsApartAtB] at h
      | cons a as =>
        cases bs with
        | nil => simp [argsApartAtB] at h
        | cons b bs =>
          simp only [argsApartAtB, Bool.or_eq_true, Bool.and_eq_true] at h
          rcases h with h | ⟨hs, hr⟩
          · exact .here (ih.1 a b h)
          · exact .skip (levelShapeB_sound hs) (ih.2 as bs hr)

include hNatE hStrE hv in
theorem apartAtB_sound {n : Nat} {x y : ConLeche.Expr}
    (h : apartAtB natSlot strSlot stage view ps nfuel tfuel d n x y = true) :
    ApartAt source stage ps view d x y :=
  (apart_args_sound hNatE hStrE hv n).1 x y h

include hNatE hStrE hv in
theorem argsApartAtB_sound {n : Nat} {as bs : List ConLeche.Expr}
    (h : argsApartAtB natSlot strSlot stage view ps nfuel tfuel d n as bs = true) :
    ApartArgsAt source stage ps view d as bs :=
  (apart_args_sound hNatE hStrE hv n).2 as bs h

end Sound

/-! ## Parameters and keys -/

section Keys
open VLean.FamilySoundness.NestedKeySelectionCertificate
  (paramPairLitB paramPairLitB_sound scopeB aliasPairB aliasPairB_sound)

/-- The Spec alias pair from the producer's: the same facts. -/
theorem aliasPairAt_of_literal {env : ConLeche.Env} {N C : ConLeche.Name}
    (h : VLean.FamilySoundness.NestedAliasCompare.AliasPair env N C) : AliasPair env N C :=
  ⟨h.ne, h.notZero, h.alias, h.family, h.sameSort⟩

/-- `ParamPairLit` (Spec), decided by the literal-pair producer. -/
theorem paramPairLitAt_sound {view : ConLeche.Env} {absM : ConLeche.Expr → ConLeche.Expr}
    {pfvs : List ConLeche.Expr} {a b : ConLeche.Expr} (h : paramPairLitB view absM pfvs a b = true) :
    ParamPairLit view absM pfvs a b := by
  obtain ⟨ha, hb, hfa, hfb, eq⟩ := paramPairLitB_sound view absM pfvs h
  refine ⟨ha, hb, hfa, hfb, ?_⟩
  rcases eq with eq | ⟨N, C, pair, hat⟩
  · exact Or.inl eq
  · exact Or.inr ⟨N, C, aliasPairAt_of_literal pair, hat⟩

variable (natSlot strSlot : Option Nat) (stage : Context) (view : ConLeche.Env)
  (ps : List ConLeche.Name) (nfuel tfuel : Nat) (absM : ConLeche.Expr → ConLeche.Expr)
  (pfvs : List ConLeche.Expr) (d afuel : Nat)

/-- **`ParamApartAt`, decided**: not closed over the openers, or closed and rigidly apart. -/
def paramApartAtB (a b : ConLeche.Expr) : Bool :=
  !(a.bvarB == 0 && b.bvarB == 0 && decide (a.fvarB ≤ pfvs.length) && decide (b.fvarB ≤ pfvs.length)) ||
    (a.bvarB == 0 && b.bvarB == 0 && decide (a.fvarB ≤ pfvs.length) && decide (b.fvarB ≤ pfvs.length) &&
      apartAtB natSlot strSlot stage view ps nfuel tfuel d afuel
        (absM (ConLeche.targetCanonParams pfvs a)) (absM (ConLeche.targetCanonParams pfvs b)))

/-- **`ParamsApartAt`, decided**: literal pairs up to one apart pair, or lists of different lengths. -/
def paramsApartAtB : List ConLeche.Expr → List ConLeche.Expr → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => true
  | a :: as, b :: bs =>
    paramApartAtB natSlot strSlot stage view ps nfuel tfuel absM pfvs d afuel a b ||
      (paramPairLitB view absM pfvs a b && paramsApartAtB as bs)

end Keys

section KeySound
open VLean.FamilySoundness.NestedKeySelectionCertificate (paramPairLitB absOf)
variable {source : Environment} {natSlot strSlot : Option Nat}
  (hNatE : ∀ s, natSlot = some s → ∃ x : NatEntry source, x.slot = s)
  (hStrE : ∀ s, strSlot = some s → ∃ x : StringEntry source, x.slot = s)
  {stage : Context} {view : ConLeche.Env} (hv : HeadSupport stage view)
  {ps : List ConLeche.Name} {nfuel tfuel : Nat} {absM : ConLeche.Expr → ConLeche.Expr}
  {pfvs : List ConLeche.Expr} {d afuel : Nat}

include hNatE hStrE hv in
theorem paramApartAtB_sound {a b : ConLeche.Expr}
    (h : paramApartAtB natSlot strSlot stage view ps nfuel tfuel absM pfvs d afuel a b = true) :
    ParamApartAt source stage ps view absM pfvs d a b := by
  unfold paramApartAtB at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at h
  rcases h with h | ⟨⟨⟨⟨ha, hb⟩, hfa⟩, hfb⟩, hap⟩
  · exact .open_ (by simpa using h)
  · exact .rigid ha hb hfa hfb (apartAtB_sound hNatE hStrE hv hap)

include hNatE hStrE hv in
theorem paramsApartAtB_sound {as bs : List ConLeche.Expr}
    (h : paramsApartAtB natSlot strSlot stage view ps nfuel tfuel absM pfvs d afuel as bs = true) :
    ParamsApartAt source stage ps view absM pfvs d as bs := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => simp [paramsApartAtB] at h
    | cons b bs => exact .shortL
  | cons a as ih =>
    cases bs with
    | nil => exact .shortR
    | cons b bs =>
      simp only [paramsApartAtB, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | ⟨hm, ht⟩
      · exact .here (paramApartAtB_sound hNatE hStrE hv h)
      · exact .skip (paramPairLitAt_sound hm) (ih ht)

end KeySound

section Key
open VLean.FamilySoundness.NestedKeySelectionCertificate (absOf)

/-- **`KeyApartAt`, decided**: the levels are positively NOT equivalent (`isEquivList = some false`), or
they are positively equivalent and the parameters are apart. -/
def keyApartAtB (natSlot strSlot : Option Nat) (stage : Context) (view : ConLeche.Env)
    (ps : List ConLeche.Name) (nfuel tfuel afuel : Nat) (p : ConLeche.BlockShape)
    (formerTys : List ConLeche.Expr) (M : ConLeche.TargetMajor) (us : List ConLeche.Level)
    (ds : List ConLeche.Expr) : Bool :=
  (ConLeche.Level.isEquivList M.lvls us == some false) ||
    (ConLeche.Level.isEquivList M.lvls us == some true &&
      paramsApartAtB natSlot strSlot stage view ps nfuel tfuel (absOf p formerTys M) M.pfvs
        (M.pfvs.length + formerTys.length) afuel M.ds ds)

theorem keyApartAtB_sound {source : Environment} {natSlot strSlot : Option Nat}
    (hNatE : ∀ s, natSlot = some s → ∃ x : NatEntry source, x.slot = s)
    (hStrE : ∀ s, strSlot = some s → ∃ x : StringEntry source, x.slot = s)
    {stage : Context} {view : ConLeche.Env} (hv : HeadSupport stage view)
    {ps : List ConLeche.Name} {nfuel tfuel afuel : Nat} {p : ConLeche.BlockShape}
    {formerTys : List ConLeche.Expr} {M : ConLeche.TargetMajor} {us : List ConLeche.Level}
    {ds : List ConLeche.Expr}
    (h : keyApartAtB natSlot strSlot stage view ps nfuel tfuel afuel p formerTys M us ds = true) :
    KeyApartAt source stage ps view p formerTys M us ds := by
  unfold keyApartAtB at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, paramsApartAtB_sound hNatE hStrE hv h2⟩

end Key

end VLean.FamilySoundness.NestedPublicApartCertificate
