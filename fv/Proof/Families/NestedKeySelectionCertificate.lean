import Proof.Families.NestedRigidCertificate
import Proof.Families.NestedUnarySelection

/-!
# Finite producers of the class selection

For a class `M` and a recorded key `(us, ds)`, `keyMatchLiteralB` decides the literal match
(`KeyMatchLiteral`: positive level equivalence and, per parameter, the same moved and abstracted
term or an alias of its target), and `keyApartB` decides the apartness (`KeyApart`: the levels are
not positively equivalent, or the parameters agree literally up to one that is out of scope or
rigidly unequal, or the lists differ in length). `selectionCheck` certifies every row of a class's
constructors as one or the other and returns the selected classes. Neither check runs a conversion
function of the checker to accept: only lookups, `levelType` walks (literal typing with the arguments compared up to sort levels), `Level.isEquiv` readings and
syntactic comparisons. Aliases are decided by `aliasPairB` (the `AliasPair` facts).
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedKeySelectionCertificate
open ConLeche VLean.FamilySoundness.NestedAliasCompare VLean.FamilySoundness.NestedLiteralMatching
  VLean.FamilySoundness.NestedUnarySelection VLean.FamilySoundness.NestedRigidCertificate
  VLean.FamilySoundness.NestedLiteralInference
open VLean.FamilySoundness.NestedLevelInference (levelType levelType_sound)

/-- The checker's terms, names and levels (the enclosing namespaces also bind these). -/
private abbrev Expr := ConLeche.Expr
private abbrev Name := ConLeche.Name
private abbrev Level := ConLeche.Level

/-! ## Aliases -/

/-- `AliasPair env N C`, decided. -/
def aliasPairB (env : Env) (N C : Name) : Bool :=
  N != C && C != natZeroName &&
    (match env.find? N, env.find? C with
      | some (.defnInfo cvN (.const C' []) _), some (.indInfo cvC _) =>
        C' == C && cvN.levelParams.isEmpty && cvC.levelParams.isEmpty &&
          (match cvN.type, cvC.type with
            | .sort s, .sort t => s == t
            | _, _ => false)
      | _, _ => false)

theorem aliasPairB_sound {env : Env} {N C : Name} (h : aliasPairB env N C = true) :
    AliasPair env N C := by
  unfold aliasPairB at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨hne, hz⟩, h⟩ := h
  split at h
  · rename_i cvN C' hint cvC caps e1 e2
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
    obtain ⟨⟨⟨hC', hlN⟩, hlC⟩, h⟩ := h
    subst hC'
    split at h
    · rename_i s t e3 e4
      simp only [beq_iff_eq] at h
      subst h
      refine ⟨hne, hz, ⟨cvN, hint, s, e1, hlN, e3⟩, ⟨cvC, caps, s, e2, hlC, e4⟩, ?_⟩
      intro cvN' cvC' hint' caps' s' t' a1 a2 a3 a4
      rw [e1] at a1; rw [e2] at a3
      cases a1; cases a3
      rw [e3] at a2; rw [e4] at a4
      cases a2; cases a4
      rfl
    · contradiction
  · contradiction

/-! ## The moved and abstracted parameters -/

section Params

variable (env : Env) (absM : Expr → Expr) (pfvs : List Expr)

/-- A parameter closed over the openers. -/
def scopeB (a : Expr) : Bool := a.bvarB == 0 && decide (a.fvarB ≤ pfvs.length)

/-- **The literal pair of `ParamPairLit`, decided.** -/
def paramPairLitB (a b : Expr) : Bool :=
  scopeB pfvs a && scopeB pfvs b &&
    (absM (targetCanonParams pfvs a) == absM (targetCanonParams pfvs b) ||
      match absM (targetCanonParams pfvs a), absM (targetCanonParams pfvs b) with
      | .const N [], .const C [] => aliasPairB env N C || aliasPairB env C N
      | _, _ => false)

theorem scopeB_sound {a : Expr} (h : scopeB pfvs a = true) : a.bvarB = 0 ∧ a.fvarB ≤ pfvs.length := by
  simpa [scopeB] using h

theorem aliasLit_sound {am bm : Expr}
    (h : (match am, bm with
      | .const N [], .const C [] => aliasPairB env N C || aliasPairB env C N
      | _, _ => false) = true) :
    ∃ N C, AliasPair env N C ∧
      ((am = .const N [] ∧ bm = .const C []) ∨ (am = .const C [] ∧ bm = .const N [])) := by
  cases am <;> cases bm <;> try (simp at h; done)
  rename_i n us m vs
  cases us <;> cases vs <;> try (simp at h; done)
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact ⟨n, m, aliasPairB_sound h, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨m, n, aliasPairB_sound h, Or.inr ⟨rfl, rfl⟩⟩

theorem paramPairLitB_sound {a b : Expr} (h : paramPairLitB env absM pfvs a b = true) :
    ParamPairLit env absM pfvs a b := by
  unfold paramPairLitB at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨ha, hb⟩, h⟩ := h
  obtain ⟨ha1, ha2⟩ := scopeB_sound pfvs ha
  obtain ⟨hb1, hb2⟩ := scopeB_sound pfvs hb
  refine ⟨ha1, hb1, ha2, hb2, ?_⟩
  rcases h with h | h
  · exact Or.inl h
  · right
    exact aliasLit_sound env h

/-- **The literal parameter lists**, decided. -/
def pairsLitB : List Expr → List Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => paramPairLitB env absM pfvs a b && pairsLitB as bs
  | _, _ => false

theorem pairsLitB_sound : ∀ {as bs : List Expr}, pairsLitB env absM pfvs as bs = true →
    PairsLit env absM pfvs as bs
  | [], [], _ => .nil
  | a :: as, b :: bs, h => by
    simp only [pairsLitB, Bool.and_eq_true] at h
    exact .cons (paramPairLitB_sound env absM pfvs h.1) (pairsLitB_sound h.2)
  | [], _ :: _, h => by simp [pairsLitB] at h
  | _ :: _, [], h => by simp [pairsLitB] at h

/-- **One apart parameter pair, decided**: not closed over the openers, or closed, moved and
abstracted to different terms that are both literally typed and rigidly apart. -/
def paramApartB (fuel n d : Nat) (a b : Expr) : Bool :=
  !(a.bvarB == 0 && b.bvarB == 0 && decide (a.fvarB ≤ pfvs.length) &&
      decide (b.fvarB ≤ pfvs.length)) ||
    (scopeB pfvs a && scopeB pfvs b &&
      !(absM (targetCanonParams pfvs a) == absM (targetCanonParams pfvs b)) &&
      (levelType env fuel d (absM (targetCanonParams pfvs a))).isSome &&
      (levelType env fuel d (absM (targetCanonParams pfvs b))).isSome &&
      apartCheck env fuel d n (absM (targetCanonParams pfvs a)) (absM (targetCanonParams pfvs b)))

theorem paramApartB_sound {fuel n d : Nat} {a b : Expr}
    (h : paramApartB env absM pfvs fuel n d a b = true) : ParamApart env absM pfvs d a b := by
  unfold paramApartB at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with h | ⟨⟨⟨⟨⟨sa, sb⟩, ne⟩, ta⟩, tb⟩, ap⟩
  · exact .open_ h
  · obtain ⟨ha1, ha2⟩ := scopeB_sound pfvs sa
    obtain ⟨hb1, hb2⟩ := scopeB_sound pfvs sb
    obtain ⟨tya, hta⟩ := Option.isSome_iff_exists.mp ta
    obtain ⟨tyb, htb⟩ := Option.isSome_iff_exists.mp tb
    exact .rigidTy lvlTy_ok ha1 hb1 ha2 hb2 ne (levelType_sound hta) (levelType_sound htb)
      (rigidApart_of_check ap)

/-- **The parameter lists apart, decided**: pairs matched literally up to one apart pair, or of
different lengths. -/
def paramsApartB (fuel n d : Nat) : List Expr → List Expr → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => true
  | a :: as, b :: bs =>
    paramApartB env absM pfvs fuel n d a b ||
      (paramPairLitB env absM pfvs a b && paramsApartB fuel n d as bs)

theorem paramsApartB_sound {fuel n d : Nat} :
    ∀ {as bs : List Expr}, paramsApartB env absM pfvs fuel n d as bs = true →
      ParamsApart env absM pfvs d as bs
  | [], [], h => by simp [paramsApartB] at h
  | [], _ :: _, _ => .shortL
  | _ :: _, [], _ => .shortR
  | a :: as, b :: bs, h => by
    simp only [paramsApartB, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hm, ht⟩
    · exact .here (paramApartB_sound env absM pfvs h)
    · exact .skip (paramPairLitB_sound env absM pfvs hm) (paramsApartB_sound ht)

end Params

/-! ## A class against a recorded key -/

section Key

variable (env : Env) (p : BlockShape) (formerTys : List Expr) (M : TargetMajor)

/-- The member abstraction a class compares its parameters under. -/
def absOf : Expr → Expr :=
  targetAbs p.memberNames (p.lps.map .param) (targetHoles formerTys M.pfvs.length)

/-- **`KeyMatchLiteral`, decided.** -/
def keyMatchLiteralB (us : List Level) (ds : List Expr) : Bool :=
  Level.isEquivList M.lvls us == some true && pairsLitB env (absOf p formerTys M) M.pfvs M.ds ds

theorem keyMatchLiteralB_sound {us : List Level} {ds : List Expr}
    (h : keyMatchLiteralB env p formerTys M us ds = true) : KeyMatchLiteral env p formerTys M us ds := by
  unfold keyMatchLiteralB at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1, pairsLitB_sound env _ M.pfvs h.2⟩

/-- **`KeyApart`, decided**: the levels are not positively equivalent, or they are and the
parameters are apart. -/
def keyApartB (fuel n : Nat) (us : List Level) (ds : List Expr) : Bool :=
  !(Level.isEquivList M.lvls us == some true) ||
    paramsApartB env (absOf p formerTys M) M.pfvs fuel n (M.pfvs.length + formerTys.length) M.ds ds

theorem keyApartB_sound {fuel n : Nat} {us : List Level} {ds : List Expr}
    (h : keyApartB env p formerTys M fuel n us ds = true) : KeyApart env p formerTys M us ds := by
  unfold keyApartB at h
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h
  by_cases hl : (Level.isEquivList M.lvls us == some true) = true
  · right
    refine ⟨by simpa using hl, ?_⟩
    rcases h with h | h
    · simp [hl] at h
    · exact paramsApartB_sound env _ M.pfvs h
  · left
    simpa using hl

end Key

/-! ## The selection -/

section Select

variable (env : Env) (p : BlockShape) (formerTys : List Expr) (fuel n : Nat)

/-- The verdict on one row of a class's constructors: matched (selected), apart (not selected), or
neither (no certificate). A row of another constructor needs none. -/
def rowVerdict (M : TargetMajor) (e : NestCtorNf) : Option Bool :=
  if M.ctors.any (·.1.name == e.ctor) then
    if keyMatchLiteralB env p formerTys M e.lvls e.ds then some true
    else if keyApartB env p formerTys M fuel n e.lvls e.ds then some false
    else none
  else some false

/-- The rows a class selects, each certified. -/
def rowsCheck (M : TargetMajor) : List NestCtorNf → Option (List NestCtorNf)
  | [] => some []
  | e :: es => do
    let rest ← rowsCheck M es
    match rowVerdict env p formerTys fuel n M e with
    | none => none
    | some true => some (e :: rest)
    | some false => some rest

open Classical in
theorem rowsCheck_sound (M : TargetMajor) : ∀ {table rows : List NestCtorNf},
    rowsCheck env p formerTys fuel n M table = some rows →
      (∀ e ∈ table, M.ctors.any (·.1.name == e.ctor) = true →
        KeyMatchLiteral env p formerTys M e.lvls e.ds ∨ KeyApart env p formerTys M e.lvls e.ds) ∧
      rows = keyRows env p formerTys M table
  | [], rows, h => by
    simp only [rowsCheck] at h
    cases h
    exact ⟨by simp, rfl⟩
  | e :: es, rows, h => by
    simp only [rowsCheck, bind, Option.bind] at h
    cases hr : rowsCheck env p formerTys fuel n M es with
    | none => simp [hr] at h
    | some rest =>
      simp only [hr] at h
      have ih := rowsCheck_sound M hr
      by_cases has : M.ctors.any (·.1.name == e.ctor) = true
      · by_cases hm : keyMatchLiteralB env p formerTys M e.lvls e.ds = true
        · have hv : rowVerdict env p formerTys fuel n M e = some true := by
            simp [rowVerdict, has, hm]
          rw [hv] at h
          simp only [Option.some.injEq] at h
          subst h
          have m := keyMatchLiteralB_sound env p formerTys M hm
          refine ⟨?_, ?_⟩
          · intro x hx hxs
            rcases List.mem_cons.mp hx with rfl | hx
            · exact Or.inl m
            · exact ih.1 x hx hxs
          · have dm : decide (KeyMatchLiteral env p formerTys M e.lvls e.ds) = true := by simpa using m
            simp [keyRows, List.filter_cons, has, dm, ih.2]
        · by_cases ha : keyApartB env p formerTys M fuel n e.lvls e.ds = true
          · have hv : rowVerdict env p formerTys fuel n M e = some false := by
              simp [rowVerdict, has, hm, ha]
            rw [hv] at h
            simp only [Option.some.injEq] at h
            subst h
            have a := keyApartB_sound env p formerTys M ha
            refine ⟨?_, ?_⟩
            · intro x hx hxs
              rcases List.mem_cons.mp hx with rfl | hx
              · exact Or.inr a
              · exact ih.1 x hx hxs
            · have dm : decide (KeyMatchLiteral env p formerTys M e.lvls e.ds) = false := by
                simpa using not_match_of_apart a
              simp [keyRows, List.filter_cons, has, dm, ih.2]
          · have hv : rowVerdict env p formerTys fuel n M e = none := by
              simp [rowVerdict, has, hm, ha]
            rw [hv] at h
            simp at h
      · have hv : rowVerdict env p formerTys fuel n M e = some false := by
          simp [rowVerdict, has]
        rw [hv] at h
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨?_, ?_⟩
        · intro x hx hxs
          rcases List.mem_cons.mp hx with rfl | hx
          · exact absurd hxs has
          · exact ih.1 x hx hxs
        · simp [keyRows, List.filter_cons, has, ih.2]

/-- **The selection check**: every class's rows, certified, with the classes carrying their
selected rows. -/
def selectionCheck (table : List NestCtorNf) : List TargetMajor → Option (List TargetMajor)
  | [] => some []
  | M :: Ms => do
    let rows ← rowsCheck env p formerTys fuel n M table
    let rest ← selectionCheck table Ms
    some ({ M with nfs := rows } :: rest)

open Classical in
theorem selectionCheck_sound (table : List NestCtorNf) : ∀ {Ms Ms' : List TargetMajor},
    selectionCheck env p formerTys fuel n table Ms = some Ms' →
      SelectsTable env p formerTys Ms table ∧ Ms' = selectedByKey env p formerTys table Ms
  | [], Ms', h => by
    simp only [selectionCheck] at h
    cases h
    exact ⟨fun M hM => by simp at hM, rfl⟩
  | M :: Ms, Ms', h => by
    simp only [selectionCheck, bind, Option.bind] at h
    cases hr : rowsCheck env p formerTys fuel n M table with
    | none => simp [hr] at h
    | some rows =>
      simp only [hr] at h
      cases ht : selectionCheck env p formerTys fuel n table Ms with
      | none => simp [ht] at h
      | some rest =>
        simp only [ht, Option.some.injEq] at h
        subst h
        have h1 := rowsCheck_sound env p formerTys fuel n M hr
        have h2 := selectionCheck_sound table ht
        refine ⟨?_, ?_⟩
        · intro N hN e he has
          rcases List.mem_cons.mp hN with rfl | hN
          · exact h1.1 e he has
          · exact h2.1 N hN e he has
        · simp [selectedByKey, ← h1.2]
          exact h2.2

/-- **The selection is the checker's own**: `classesNfs` returns the certified selection. -/
theorem classesNfs_of_selectionCheck (table : List NestCtorNf) {Ms Ms' : List TargetMajor}
    (h : selectionCheck env p formerTys fuel n table Ms = some Ms') :
    classesNfs (pureOps .verified) env p formerTys table Ms = .ok Ms' := by
  have := selectionCheck_sound env p formerTys fuel n table h
  rw [this.2]
  exact classesNfs_of_select table Ms this.1

end Select

end VLean.FamilySoundness.NestedKeySelectionCertificate
