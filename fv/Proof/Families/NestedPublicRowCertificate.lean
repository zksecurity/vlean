import Spec.Rules.Families.NestedPublicSelection
import Proof.Families.NestedPublicApartCertificate
import Proof.Families.NestedRowCertificate

/-!
# The finite producer of the public row selection

`keyMatchAtB` decides the Spec's `KeyMatch` and is both sound and complete for it
(`keyMatchAtB_iff`): its literal parameter pairs are `ParamPairLit` exactly, alias pairs included. The
completeness is what lets a row's conditional `RowRefAt` clause be decided: a class whose key match
holds is found to match, and a failure to match is never read as apartness.

`rowAtB` decides `RowRefAt p g rd c x T e` together with `RowMatch` (the recursive leaves match their
callee classes), reading the Spec's own `teleRelB`, `specsOf` and `canonLeaf`.

`rowSelectB` decides `RowSelectAt` for one recorded row, `rowsSelectB` for a table: every class
carrying the row's constructor either matches the row's key (`keyMatchAtB`) or is apart from it
(`keyApartAtB`, universe-apart branch `isEquivList = some false`), and every public constructor `x` of
every class whose key matches carries the row against `x.tyN` with the leaf matches.

Soundness assumes `HeadSupport stage view` and literal slots from literal-basis entries (the apartness
gaps), nothing else; no checker operation is run.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicRowCertificate
open VLean.Core VLean.Core.Families VLean.CoreSoundness
  VLean.FamilySoundness.NestedDecodeView VLean.FamilySoundness.NestedViewCertificate
  VLean.FamilySoundness.NestedPublicApartCertificate VLean.FamilySoundness.NestedKeySelectionCertificate
  VLean.FamilySoundness.NestedRowCertificate

private abbrev SpecAlias := @VLean.Core.Families.Nested.PublicCheck.AliasPair
private abbrev SpecPairLit := @VLean.Core.Families.Nested.PublicCheck.ParamPairLit
private abbrev SpecPairsLit := @VLean.Core.Families.Nested.PublicCheck.PairsLit

/-! ## The literal key match, sound and complete -/

theorem aliasPairB_complete {env : ConLeche.Env} {N C : ConLeche.Name}
    (h : VLean.Core.Families.Nested.PublicCheck.AliasPair env N C) : aliasPairB env N C = true := by
  obtain ⟨hne, hz, ⟨cvN, hint, s, e1, hlN, e3⟩, ⟨cvC, caps, t, e2, hlC, e4⟩, hs⟩ := h
  have hst : s = t := hs cvN cvC hint caps s t e1 e3 e2 e4
  subst hst
  unfold aliasPairB
  simp [e1, e2, e3, e4, hne, hz, hlN, hlC]

theorem scopeB_complete {pfvs : List ConLeche.Expr} {a : ConLeche.Expr}
    (h1 : a.bvarB = 0) (h2 : a.fvarB ≤ pfvs.length) : scopeB pfvs a = true := by
  simp [scopeB, h1, h2]

theorem paramPairLitB_complete {env : ConLeche.Env} {absM : ConLeche.Expr → ConLeche.Expr}
    {pfvs : List ConLeche.Expr} {a b : ConLeche.Expr} (h : SpecPairLit env absM pfvs a b) :
    paramPairLitB env absM pfvs a b = true := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold paramPairLitB
  rw [scopeB_complete h1 h3, scopeB_complete h2 h4]
  simp only [Bool.true_and, Bool.or_eq_true, beq_iff_eq]
  rcases h5 with h5 | ⟨N, C, hp, ho⟩
  · exact Or.inl h5
  · right
    rcases ho with ⟨x1, x2⟩ | ⟨x1, x2⟩
    · rw [x1, x2]
      simp [aliasPairB_complete hp]
    · rw [x1, x2]
      simp [aliasPairB_complete hp]

theorem pairsLitB_complete {env : ConLeche.Env} {absM : ConLeche.Expr → ConLeche.Expr}
    {pfvs : List ConLeche.Expr} :
    ∀ {as bs : List ConLeche.Expr}, SpecPairsLit env absM pfvs as bs → pairsLitB env absM pfvs as bs = true
  | [], [], _ => rfl
  | [], _ :: _, ⟨hl, _⟩ => by simp at hl
  | _ :: _, [], ⟨hl, _⟩ => by simp at hl
  | a :: as, b :: bs, ⟨hl, hp⟩ => by
    simp only [pairsLitB, Bool.and_eq_true]
    exact ⟨paramPairLitB_complete (hp 0 a b rfl rfl),
      pairsLitB_complete ⟨by simpa using hl, fun i a' b' ha hb =>
        hp (i + 1) a' b' (by simpa using ha) (by simpa using hb)⟩⟩

theorem pairsLitB_sound' {env : ConLeche.Env} {absM : ConLeche.Expr → ConLeche.Expr}
    {pfvs : List ConLeche.Expr} :
    ∀ {as bs : List ConLeche.Expr}, pairsLitB env absM pfvs as bs = true → SpecPairsLit env absM pfvs as bs
  | [], [], _ => ⟨rfl, fun i a b ha _ => by simp at ha⟩
  | [], _ :: _, h => by simp [pairsLitB] at h
  | _ :: _, [], h => by simp [pairsLitB] at h
  | a :: as, b :: bs, h => by
    simp only [pairsLitB, Bool.and_eq_true] at h
    obtain ⟨hl, hp⟩ := pairsLitB_sound' h.2
    refine ⟨by simp [hl], fun i a' b' ha hb => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb
      subst ha; subst hb
      exact paramPairLitAt_sound h.1
    | succ i => exact hp i a' b' (by simpa using ha) (by simpa using hb)

/-- **`KeyMatch`, decided.** -/
def keyMatchAtB (view : ConLeche.Env) (p : ConLeche.BlockShape) (formerTys : List ConLeche.Expr)
    (M : ConLeche.TargetMajor) (us : List ConLeche.Level) (ds : List ConLeche.Expr) : Bool :=
  keyMatchLiteralB view p formerTys M us ds

theorem keyMatchAtB_iff {view : ConLeche.Env} {p : ConLeche.BlockShape} {formerTys : List ConLeche.Expr}
    {M : ConLeche.TargetMajor} {us : List ConLeche.Level} {ds : List ConLeche.Expr} :
    keyMatchAtB view p formerTys M us ds = true ↔
      VLean.Core.Families.Nested.PublicCheck.KeyMatch view p formerTys M us ds := by
  unfold keyMatchAtB keyMatchLiteralB
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun h => ⟨h.1, pairsLitB_sound' h.2⟩, fun h => ⟨h.1, pairsLitB_complete h.2⟩⟩

theorem keyMatchAtB_sound {view : ConLeche.Env} {p : ConLeche.BlockShape} {formerTys : List ConLeche.Expr}
    {M : ConLeche.TargetMajor} {us : List ConLeche.Level} {ds : List ConLeche.Expr}
    (h : keyMatchAtB view p formerTys M us ds = true) :
    VLean.Core.Families.Nested.PublicCheck.KeyMatch view p formerTys M us ds := keyMatchAtB_iff.mp h

theorem keyMatchAtB_complete {view : ConLeche.Env} {p : ConLeche.BlockShape}
    {formerTys : List ConLeche.Expr} {M : ConLeche.TargetMajor} {us : List ConLeche.Level}
    {ds : List ConLeche.Expr}
    (h : VLean.Core.Families.Nested.PublicCheck.KeyMatch view p formerTys M us ds) :
    keyMatchAtB view p formerTys M us ds = true := keyMatchAtB_iff.mpr h

/-! ## One row against the walked datum -/

section Row
open VLean.Core.Families.Nested.PublicCheck (RowRefAt RowMatch RowSelectAt KeyApartAt)

/-- **A recursive field's leaf, decided**: the canonical leaf is headed by the callee class's family,
mentions a block member, and matches the callee class's key. -/
def leafAtB (view : ConLeche.Env) (p : ConLeche.BlockShape) (formerTys : List ConLeche.Expr)
    (g : ConLeche.ClassGen) (x : ConLeche.ClassCtor) (e : ConLeche.NestCtorNf) (i t tele : Nat) : Bool :=
  match VLean.Core.Families.Nested.PublicCheck.canonLeaf (p.nP + p.k) x.nF e.ty i tele with
  | none => false
  | some (_, l) =>
    match l.getAppFn with
    | .const n us =>
      n == (g.cls.getD t default).ind &&
        (ConLeche.Expr.mkAppN (.const (g.cls.getD t default).ind us)
          (l.getAppArgs.take (g.cls.getD t default).nPc)).nestOcc p.memberNames 0 0 &&
        keyMatchAtB view p formerTys (g.cls.getD t default) us
          (l.getAppArgs.take (g.cls.getD t default).nPc)
    | _ => false

theorem leafAtB_sound {view : ConLeche.Env} {p : ConLeche.BlockShape} {formerTys : List ConLeche.Expr}
    {g : ConLeche.ClassGen} {x : ConLeche.ClassCtor} {e : ConLeche.NestCtorNf} {i t tele : Nat}
    (h : leafAtB view p formerTys g x e i t tele = true) :
    ∃ bs l us, VLean.Core.Families.Nested.PublicCheck.canonLeaf (p.nP + p.k) x.nF e.ty i tele = some (bs, l) ∧
      l.getAppFn = .const (g.cls.getD t default).ind us ∧
      (ConLeche.Expr.mkAppN (.const (g.cls.getD t default).ind us)
        (l.getAppArgs.take (g.cls.getD t default).nPc)).nestOcc p.memberNames 0 0 = true ∧
      VLean.Core.Families.Nested.PublicCheck.KeyMatch view p formerTys (g.cls.getD t default) us
        (l.getAppArgs.take (g.cls.getD t default).nPc) := by
  unfold leafAtB at h
  cases hc : VLean.Core.Families.Nested.PublicCheck.canonLeaf (p.nP + p.k) x.nF e.ty i tele with
  | none => simp [hc] at h
  | some q =>
    obtain ⟨bs, l⟩ := q
    simp only [hc] at h
    cases hf : l.getAppFn <;> simp only [hf] at h <;> try (simp at h; done)
    rename_i n us
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hn, hocc⟩, hkm⟩ := h
    subst hn
    exact ⟨bs, l, us, rfl, hf, hocc, keyMatchAtB_sound hkm⟩

/-- **`RowRefAt` together with `RowMatch`, decided.** -/
def rowAtB (view : ConLeche.Env) (p : ConLeche.BlockShape) (formerTys : List ConLeche.Expr)
    (g : ConLeche.ClassGen) (rd : ConLeche.ClassRead) (c : Nat) (x : ConLeche.ClassCtor)
    (T : ConLeche.Expr) (e : ConLeche.NestCtorNf) : Bool :=
  e.ctor == x.cv.name &&
    VLean.Core.Families.Nested.PublicCheck.teleRelB (VLean.Core.Families.Nested.PublicCheck.specsOf g x)
      T.eraseFVarTys e.ty.eraseFVarTys &&
    kindsB p rd c x e &&
    (List.range x.kinds.length).all fun i =>
      match x.kinds.getD i .ordinary with
      | .ordinary => true
      | .recursive t tele => leafAtB view p formerTys g x e i t tele

theorem rowAtB_sound {view : ConLeche.Env} {p : ConLeche.BlockShape} {formerTys : List ConLeche.Expr}
    {g : ConLeche.ClassGen} {rd : ConLeche.ClassRead} {c : Nat} {x : ConLeche.ClassCtor}
    {T : ConLeche.Expr} {e : ConLeche.NestCtorNf}
    (h : rowAtB view p formerTys g rd c x T e = true) :
    RowRefAt p g rd c x T e ∧ RowMatch view p formerTys g x e := by
  unfold rowAtB at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hctor, htele⟩, hkinds⟩, hleaf⟩ := h
  have leaf : ∀ (i t tele : Nat), x.kinds.getD i .ordinary = .recursive t tele →
      leafAtB view p formerTys g x e i t tele = true := by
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
  · obtain ⟨bs, l, us, hc, hh, hocc, -⟩ := leafAtB_sound (leaf i t tele hk)
    exact ⟨bs, l, us, hc, hh, hocc⟩
  · obtain ⟨bs, l, us, hc, hh, -, hkm⟩ := leafAtB_sound (leaf i t tele hk)
    exact ⟨bs, l, us, hc, hh, hkm⟩

/-! ## One recorded row against every class and public constructor -/

variable (natSlot strSlot : Option Nat) (stage : Context) (view : ConLeche.Env)
  (ps : List ConLeche.Name) (nfuel tfuel afuel : Nat) (p : ConLeche.BlockShape)

/-- **`RowSelectAt` for one recorded row, decided.** The first clause is a key match or a key apartness
per class carrying the constructor; the second is the row's agreement with each public constructor of
a class whose key matches (a match decided by `keyMatchAtB`, complete for `KeyMatch`). -/
def rowSelectB (g : ConLeche.ClassGen) (rd : ConLeche.ClassRead) (Ms : List ConLeche.TargetMajor)
    (e : ConLeche.NestCtorNf) : Bool :=
  Ms.all (fun M =>
    !(M.ctors.any (·.1.name == e.ctor)) ||
      keyMatchAtB view p (p.formers.map (·.type)) M e.lvls e.ds ||
      keyApartAtB natSlot strSlot stage view ps nfuel tfuel afuel p (p.formers.map (·.type)) M e.lvls e.ds) &&
  (List.range g.ctors.length).all fun c =>
    (g.ctors.getD c []).all fun x =>
      !(e.ctor == x.cv.name) ||
        !(keyMatchAtB view p (p.formers.map (·.type)) (Ms.getD c default) e.lvls e.ds) ||
        rowAtB view p (p.formers.map (·.type)) g rd c x x.tyN e

theorem rowSelectB_sound {source : Environment}
    (hNatE : ∀ s, natSlot = some s → ∃ x : NatEntry source, x.slot = s)
    (hStrE : ∀ s, strSlot = some s → ∃ x : StringEntry source, x.slot = s)
    (hv : HeadSupport stage view) {g : ConLeche.ClassGen} {rd : ConLeche.ClassRead}
    {Ms : List ConLeche.TargetMajor} {e : ConLeche.NestCtorNf}
    (h : rowSelectB natSlot strSlot stage view ps nfuel tfuel afuel p g rd Ms e = true) :
    RowSelectAt source stage ps view p g rd Ms e := by
  unfold rowSelectB at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun M hM hc => ?_, fun c x hx hctor hkm => ?_⟩
  · rcases h1 M hM with (h | h) | h
    · simp [hc] at h
    · exact Or.inl (keyMatchAtB_sound h)
    · exact Or.inr (keyApartAtB_sound hNatE hStrE hv h)
  · have hc : c < g.ctors.length := by
      rcases Nat.lt_or_ge c g.ctors.length with hlt | hge
      · exact hlt
      · exfalso
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge] at hx
        simp at hx
    have := h2 c hc x hx
    rcases this with (this | this) | this
    · simp [hctor] at this
    · rw [keyMatchAtB_complete hkm] at this
      simp at this
    · exact rowAtB_sound this

/-- **A table of rows, decided.** -/
def rowsSelectB (g : ConLeche.ClassGen) (rd : ConLeche.ClassRead) (Ms : List ConLeche.TargetMajor)
    (es : List ConLeche.NestCtorNf) : Bool :=
  es.all fun e => rowSelectB natSlot strSlot stage view ps nfuel tfuel afuel p g rd Ms e

theorem rowsSelectB_sound {source : Environment}
    (hNatE : ∀ s, natSlot = some s → ∃ x : NatEntry source, x.slot = s)
    (hStrE : ∀ s, strSlot = some s → ∃ x : StringEntry source, x.slot = s)
    (hv : HeadSupport stage view) {g : ConLeche.ClassGen} {rd : ConLeche.ClassRead}
    {Ms : List ConLeche.TargetMajor} {es : List ConLeche.NestCtorNf}
    (h : rowsSelectB natSlot strSlot stage view ps nfuel tfuel afuel p g rd Ms es = true) :
    ∀ e ∈ es, RowSelectAt source stage ps view p g rd Ms e := fun e he =>
  rowSelectB_sound natSlot strSlot stage view ps nfuel tfuel afuel p hNatE hStrE hv
    (List.all_eq_true.mp h e he)

end Row

end VLean.FamilySoundness.NestedPublicRowCertificate
