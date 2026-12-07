import Proof.Families.PrefixClosing
import ConLeche.Verify.Subst
import ConLeche.Kernel.Inductives.Positivity
import ConLeche.Verify.Inductives.DirectGen

/-
Syntactic helpers for the indexed family's public reads: opening a telescope at closed arguments is
one `instantiateLift` (`instPisWith_eq_instantiateLift`), and closing such a substituted term over
the fields and the prefix, then lifting past the later prefix binders, is the substitution of the
prefix's parameter variables (`closeSubst_eq`).
-/
set_option autoImplicit false
namespace VLean.TermAdmission
open VLean.Core VLean.CoreSoundness

/-- The residual of `instPisWith` is the telescope's body under the binder-by-binder fold. -/
theorem instPisWith_eq_instSeqLift : ∀ (xs : List ConLeche.Expr) {e : ConLeche.Expr}
    {bs : List ConLeche.Expr} {B r : ConLeche.Expr},
    (∀ a ∈ xs, a.looseBVarsBounded 0 = true) → e.stripPis xs.length = some (bs,B) →
    ConLeche.instPisWith xs e = some r → r = ConLeche.Expr.instSeqLift xs (xs.length - 1) B
  | [], e, bs, B, r, _, st, h => by
    simp only [List.length_nil,ConLeche.Expr.stripPis,Option.some.injEq,Prod.mk.injEq] at st
    obtain ⟨-,rfl⟩ := st
    simp only [ConLeche.instPisWith,Option.some.injEq] at h
    simp [ConLeche.Expr.instSeqLift,h]
  | a :: as, e, bs, B, r, hc, st, h => by
    cases e <;> simp only [List.length_cons,ConLeche.Expr.stripPis,reduceCtorEq] at st
    case forallE dom body =>
    obtain ⟨⟨bs0,B0⟩,hs,eq⟩ := Option.map_eq_some_iff.mp st
    obtain ⟨-,rfl⟩ := Prod.mk.inj eq
    obtain ⟨bs',hs',-⟩ := ConLeche.stripPis_instantiate1_full (v := a) as.length 0 hs
    simp only [ConLeche.instPisWith] at h
    have ih := instPisWith_eq_instSeqLift as (fun x hx => hc x (List.mem_cons_of_mem _ hx)) hs' h
    rw [ih]
    simp only [List.length_cons,ConLeche.Expr.instSeqLift,Nat.add_sub_cancel,Nat.zero_add]
    rw [ConLeche.Expr.instantiate1Lift_eq_instantiate1 (hc a List.mem_cons_self)]

/-- **Opening a telescope at closed arguments is one simultaneous substitution**, innermost first. -/
theorem instPisWith_eq_instantiateLift (xs : List ConLeche.Expr) {e : ConLeche.Expr}
    {bs : List ConLeche.Expr} {B r : ConLeche.Expr}
    (hc : ∀ a ∈ xs, a.looseBVarsBounded 0 = true) (st : e.stripPis xs.length = some (bs,B))
    (h : ConLeche.instPisWith xs e = some r) : r = B.instantiateLift xs.reverse 0 := by
  rw [instPisWith_eq_instSeqLift xs hc st h,ConLeche.Expr.instSeqLift_eq_instantiateLift]


section Leaf
open ConLeche.Expr

theorem bindLocalsAt_bvar (s : Nat) (ds : List Nat) (i : Nat) :
    bindLocalsAt s ds (.bvar i) = .bvar i := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [bindLocalsAt,ih,abstract1]

theorem bindLocalsAt_sort (s : Nat) (ds : List Nat) (u : ConLeche.Level) :
    bindLocalsAt s ds (.sort u) = .sort u := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [bindLocalsAt,ih,abstract1]

theorem bindLocalsAt_const (s : Nat) (ds : List Nat) (n : ConLeche.Name) (us : List ConLeche.Level) :
    bindLocalsAt s ds (.const n us) = .const n us := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [bindLocalsAt,ih,abstract1]

theorem bindLocalsAt_lit (s : Nat) (ds : List Nat) (l : ConLeche.Literal) :
    bindLocalsAt s ds (.lit l) = .lit l := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [bindLocalsAt,ih,abstract1]

theorem bindLocalsAt_lam (s : Nat) (ds : List Nat) (A B : ConLeche.Expr) :
    bindLocalsAt s ds (.lam A B) = .lam (bindLocalsAt s ds A) (bindLocalsAt (s+1) ds B) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [bindLocalsAt,ih,abstract1]
    congr 2; omega

theorem bindLocalsAt_letE (s : Nat) (ds : List Nat) (A v B : ConLeche.Expr) :
    bindLocalsAt s ds (.letE A v B) =
      .letE (bindLocalsAt s ds A) (bindLocalsAt s ds v) (bindLocalsAt (s+1) ds B) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [bindLocalsAt,ih,abstract1]
    congr 2; omega

theorem bindLocalsAt_proj (s : Nat) (ds : List Nat) (n : ConLeche.Name) (i : Nat) (e : ConLeche.Expr) :
    bindLocalsAt s ds (.proj n i e) = .proj n i (bindLocalsAt s ds e) := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [bindLocalsAt,ih,abstract1]

/-- **The leaf identity**: closing the substituted term over the fields and then the prefix, and
lifting past the later prefix binders, is the substitution of the prefix's parameter variables. -/
theorem closeSubst_eq (nf np pad : Nat) (fk Q : List Nat) (V Ev : List ConLeche.Expr)
    (hfk : fk.Nodup) (hfkl : fk.length = nf) (hQ : Q.Nodup)
    (hVf : ∀ k, k < nf → ∃ dd a, fk[nf-1-k]? = some dd ∧ V[k]? = some (.fvar dd a))
    (hVp : ∀ k, k < np → ∃ dd a, Q[np-1-k]? = some dd ∧ V[nf+k]? = some (.fvar dd a) ∧ dd ∉ fk)
    (hVl : V.length = np + nf)
    (hEv : ∀ k, k < np → Ev[k]? = some (.bvar (Q.length+pad-1-(np-1-k)))) :
    ∀ (r : ConLeche.Expr) (d : Nat), r.looseBVarsBounded (np+nf+d) = true → r.hasFvar = false →
      (bindLocalsAt (nf+d) Q (bindLocalsAt d fk (r.instantiateLift V d))).liftLooseBVars pad (nf+d) =
        r.instantiateLift Ev (nf+d) := by
  intro r
  induction r with
  | bvar j =>
    intro d hb _
    simp only [ConLeche.Expr.looseBVarsBounded,decide_eq_true_eq] at hb
    by_cases h1 : j < d
    · have hl : ConLeche.Expr.instantiateLift (.bvar j) V d = .bvar j := by
        simp [ConLeche.Expr.instantiateLift,h1]
      have hr : ConLeche.Expr.instantiateLift (.bvar j) Ev (nf+d) = .bvar j := by
        simp [ConLeche.Expr.instantiateLift,show j < nf + d by omega]
      rw [hl,hr,bindLocalsAt_bvar,bindLocalsAt_bvar]
      simp [ConLeche.Expr.liftLooseBVars,show ¬ (nf + d ≤ j) by omega]
    by_cases h2 : j - d < nf
    · obtain ⟨dd,a,hf,hV⟩ := hVf (j-d) h2
      obtain ⟨hlen,hge⟩ := List.getElem?_eq_some_iff.mp hV
      have hl : ConLeche.Expr.instantiateLift (.bvar j) V d = .fvar dd a := by
        simp [ConLeche.Expr.instantiateLift,h1,hlen,hge,ConLeche.Expr.liftLooseBVars]
      have hr : ConLeche.Expr.instantiateLift (.bvar j) Ev (nf+d) = .bvar j := by
        simp [ConLeche.Expr.instantiateLift,show j < nf + d by omega]
      have hb2 : d + fk.length - 1 - (nf - 1 - (j - d)) = j := by omega
      rw [hl,hr,bindLocalsAt_fvar_at d hfk hf,hb2,bindLocalsAt_bvar]
      simp [ConLeche.Expr.liftLooseBVars,show ¬ (nf + d ≤ j) by omega]
    by_cases h3 : j - d - nf < np
    · obtain ⟨dd,a,hq,hV,hnot⟩ := hVp (j-d-nf) h3
      have e : nf + (j-d-nf) = j - d := by omega
      rw [e] at hV
      obtain ⟨hlen,hge⟩ := List.getElem?_eq_some_iff.mp hV
      have hl : ConLeche.Expr.instantiateLift (.bvar j) V d = .fvar dd a := by
        simp [ConLeche.Expr.instantiateLift,h1,hlen,hge,ConLeche.Expr.liftLooseBVars]
      have hlt : np - 1 - (j-d-nf) < Q.length := (List.getElem?_eq_some_iff.mp hq).1
      obtain ⟨hlenE,hgeE⟩ := List.getElem?_eq_some_iff.mp (hEv (j-d-nf) h3)
      have hr : ConLeche.Expr.instantiateLift (.bvar j) Ev (nf+d) =
          .bvar (nf + d + (Q.length+pad-1-(np-1-(j-d-nf)))) := by
        have e2 : j - (nf + d) = j - d - nf := by omega
        have h4 : ¬ j < nf + d := by omega
        simp only [ConLeche.Expr.instantiateLift,h4,↓reduceIte,e2,hlenE,↓reduceDIte,hgeE]
        simp [ConLeche.Expr.liftLooseBVars]
        omega
      rw [hl,hr,bindLocalsAt_fvar_free _ _ _ _ hnot,bindLocalsAt_fvar_at (nf+d) hQ hq]
      simp only [ConLeche.Expr.liftLooseBVars]
      simp only [show nf + d + Q.length - 1 - (np - 1 - (j - d - nf)) ≥ nf + d by omega,↓reduceIte]
      congr 1
      omega
    · omega
  | fvar i t => intro d _ h; simp [ConLeche.Expr.hasFvar] at h
  | sort u =>
    intro d _ _
    simp [ConLeche.Expr.instantiateLift,bindLocalsAt_sort,ConLeche.Expr.liftLooseBVars]
  | const n us =>
    intro d _ _
    simp [ConLeche.Expr.instantiateLift,bindLocalsAt_const,ConLeche.Expr.liftLooseBVars]
  | lit l =>
    intro d _ _
    simp [ConLeche.Expr.instantiateLift,bindLocalsAt_lit,ConLeche.Expr.liftLooseBVars]
  | app f a ihf iha =>
    intro d hb hf
    simp only [ConLeche.Expr.looseBVarsBounded,Bool.and_eq_true] at hb
    simp only [ConLeche.Expr.hasFvar,Bool.or_eq_false_iff] at hf
    simp only [ConLeche.Expr.instantiateLift,bindLocalsAt_app,ConLeche.Expr.liftLooseBVars,
      ihf d hb.1 hf.1,iha d hb.2 hf.2]
  | lam t b iht ihb =>
    intro d hb hf
    simp only [ConLeche.Expr.looseBVarsBounded,Bool.and_eq_true] at hb
    simp only [ConLeche.Expr.hasFvar,Bool.or_eq_false_iff] at hf
    have := ihb (d+1) (by rw [show np+nf+(d+1) = np+nf+d+1 by omega]; exact hb.2) hf.2
    simp only [ConLeche.Expr.instantiateLift,bindLocalsAt_lam,ConLeche.Expr.liftLooseBVars,
      iht d hb.1 hf.1]
    rw [show nf + d + 1 = nf + (d+1) by omega,this]
  | forallE t b iht ihb =>
    intro d hb hf
    simp only [ConLeche.Expr.looseBVarsBounded,Bool.and_eq_true] at hb
    simp only [ConLeche.Expr.hasFvar,Bool.or_eq_false_iff] at hf
    have := ihb (d+1) (by rw [show np+nf+(d+1) = np+nf+d+1 by omega]; exact hb.2) hf.2
    simp only [ConLeche.Expr.instantiateLift,bindLocalsAt_forallE,ConLeche.Expr.liftLooseBVars,
      iht d hb.1 hf.1]
    rw [show nf + d + 1 = nf + (d+1) by omega,this]
  | letE t v b iht ihv ihb =>
    intro d hb hf
    simp only [ConLeche.Expr.looseBVarsBounded,Bool.and_eq_true] at hb
    simp only [ConLeche.Expr.hasFvar,Bool.or_eq_false_iff] at hf
    have := ihb (d+1) (by rw [show np+nf+(d+1) = np+nf+d+1 by omega]; exact hb.2) hf.2
    simp only [ConLeche.Expr.instantiateLift,bindLocalsAt_letE,ConLeche.Expr.liftLooseBVars,
      iht d hb.1.1 hf.1.1,ihv d hb.1.2 hf.1.2]
    rw [show nf + d + 1 = nf + (d+1) by omega,this]
  | proj n i e ih =>
    intro d hb hf
    simp only [ConLeche.Expr.looseBVarsBounded] at hb
    simp only [ConLeche.Expr.hasFvar] at hf
    simp only [ConLeche.Expr.instantiateLift,bindLocalsAt_proj,ConLeche.Expr.liftLooseBVars,ih d hb hf]

/-- A closed telescope's stripped body is scoped by the binders and free of `fvar`s. -/
theorem stripPis_body_scope : ∀ (k : Nat) {e : ConLeche.Expr} {bs : List ConLeche.Expr} {B : ConLeche.Expr},
    e.stripPis k = some (bs,B) → ∀ j, e.looseBVarsBounded j = true →
      B.looseBVarsBounded (j+k) = true ∧ (e.hasFvar = false → B.hasFvar = false)
  | 0, e, bs, B, h, j, hb => by
    simp only [ConLeche.Expr.stripPis,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨-,rfl⟩ := h
    exact ⟨hb,id⟩
  | k+1, e, bs, B, h, j, hb => by
    cases e <;> simp only [ConLeche.Expr.stripPis,reduceCtorEq] at h
    case forallE A X =>
    obtain ⟨⟨bs0,B0⟩,hs,eq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨-,rfl⟩ := Prod.mk.inj eq
    simp only [ConLeche.Expr.looseBVarsBounded,Bool.and_eq_true] at hb
    obtain ⟨h1,h2⟩ := stripPis_body_scope k hs (j+1) hb.2
    refine ⟨by rw [show j+(k+1) = j+1+k by omega]; exact h1,fun hf => ?_⟩
    simp only [ConLeche.Expr.hasFvar,Bool.or_eq_false_iff] at hf
    exact h2 hf.2

theorem looseBVarsBounded_mkAppN_args {k : Nat} : ∀ {xs : List ConLeche.Expr} {f : ConLeche.Expr},
    (ConLeche.Expr.mkAppN f xs).looseBVarsBounded k = true →
      f.looseBVarsBounded k = true ∧ ∀ x ∈ xs, x.looseBVarsBounded k = true := by
  intro xs
  induction xs with
  | nil => intro f h; exact ⟨h,by simp⟩
  | cons y ys ih =>
    intro f h
    obtain ⟨h1,h2⟩ := ih (f := .app f y) h
    simp only [ConLeche.Expr.looseBVarsBounded,Bool.and_eq_true] at h1
    exact ⟨h1.1,fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ h1.2) (h2 x)⟩

theorem hasFvar_mkAppN_args : ∀ {xs : List ConLeche.Expr} {f : ConLeche.Expr},
    (ConLeche.Expr.mkAppN f xs).hasFvar = false →
      f.hasFvar = false ∧ ∀ x ∈ xs, x.hasFvar = false := by
  intro xs
  induction xs with
  | nil => intro f h; exact ⟨h,by simp⟩
  | cons y ys ih =>
    intro f h
    obtain ⟨h1,h2⟩ := ih (f := .app f y) h
    simp only [ConLeche.Expr.hasFvar,Bool.or_eq_false_iff] at h1
    exact ⟨h1.1,fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ h1.2) (h2 x)⟩

end Leaf

end VLean.TermAdmission
