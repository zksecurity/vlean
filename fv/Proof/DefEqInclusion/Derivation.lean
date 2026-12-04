import Proof.DefEqInclusion.Binders

set_option autoImplicit false

namespace VLean.Inclusion

variable {p : Buses} {names : Names} {env : ConLeche.Env}

private abbrev Related (env : ConLeche.Env) (names : Names) (a b : Expr) :=
  ∀ (r : Nat → Nat) (k : Nat), Scoped (fun i => r i < k) a → Scoped (fun i => r i < k) b →
    ConLeche.Rules.DefEq env k (term names r a) (term names r b)

private theorem optional {a b : Expr} (ih : a ≠ b → Related env names a b) :
    Related env names a b := by
  by_cases eq : a = b
  · subst b
    exact fun _ _ _ _ => .refl
  · exact ih eq

private theorem reduces (ag : Agreement p names env) {a b : Expr} {r : Nat → Nat} {k : Nat}
    (h : a = b ∨ p.red a b) (s : Scoped (fun i => r i < k) a) :
    ConLeche.Rules.Red env k (term names r a) (term names r b) := by
  rcases h with rfl | step
  · exact .refl
  · exact ag.reduction _ _ _ _ step s

private theorem reductScope (ag : Agreement p names env) {a b : Expr} {P : Nat → Prop}
    (h : a = b ∨ p.red a b) (s : Scoped P a) : Scoped P b := by
  rcases h with rfl | step
  · exact s
  · exact ag.redScope _ _ _ step s

theorem transport (ag : Agreement p names env) {a b : Expr} {mode : Bool}
    (h : p.strengthened a b mode) : Related env names a b := by
  unfold Buses.strengthened at h
  induction h with
  | defeq_symm a b strict mode rev out ih =>
    exact fun r k sa sb => .symm (ih r k sb sa)
  | defeq_red a a' b strict mode step tail terminal out ih
  | defeq_red_ev a a' b _ _ _ _ _ _ strict mode _ step tail _ out ih =>
    intro r k sa sb
    exact .redL (ag.reduction _ _ _ _ step sa) (optional ih r k (ag.redScope _ _ _ step sa) sb)
  | defeq_app f x g y _ _ _ _ _ _ _ ih jh
  | defeq_app_ev f x g y _ _ _ _ _ _ _ _ ih jh =>
    intro r k sa sb
    exact .app (optional ih r k sa.1 sb.1) (optional jh r k sa.2 sb.2)
  | defeq_sort u v n _ _ hu hv _ =>
    exact fun _ _ _ _ => .sort (ag.sorts _ _ _ hu hv)
  | defeq_const c us vs _ _ _ hs _ =>
    exact fun _ _ _ _ => .const (ag.constants _ _ hs)
  | defeq_pi a a' s t s' t' d _ _ _ fl fr hs ht _ _ ih jh =>
    intro r k sl sr
    obtain ⟨fa, fs⟩ := Nat.max_le.mp fl
    obtain ⟨_, ft⟩ := Nat.max_le.mp fr
    obtain ⟨es, ss⟩ := opened ag hs sl.2 sl.1 fs fa
    obtain ⟨et, st⟩ := opened ag ht sr.2 sl.1 ft fa
    apply ConLeche.Rules.DefEq.symm
    apply ConLeche.Rules.DefEq.forallE (.symm (optional ih r k sl.1 sr.1))
    rw [← es, ← et]
    exact .symm (optional jh _ _ ss st)
  | defeq_lam a a' s t s' t' d _ _ _ fl fr hs ht _ u v hu hv _ _ ih jh th =>
    intro r k sl sr
    obtain ⟨fa, fs⟩ := Nat.max_le.mp fl
    obtain ⟨_, ft⟩ := Nat.max_le.mp fr
    obtain ⟨es, ss⟩ := opened ag hs sl.2 sl.1 fs fa
    obtain ⟨et, st⟩ := opened ag ht sr.2 sl.1 ft fa
    have dom := (optional ih r k sl.1 sr.1).symm
    apply ConLeche.Rules.DefEq.symm
    apply ConLeche.Rules.DefEq.lams
    by_cases eq : s' = t'
    · apply ConLeche.Rules.DefEqLams.outer dom
      rw [← es, ← et, eq]
      exact .refl
    · apply ConLeche.Rules.DefEqLams.inner dom
      · rw [← es, ← et]
        exact .symm (optional jh _ _ ss st)
      · rw [← et]
        exact ag.fullInference _ _ _ _ (hv eq) st
      · rw [← es]
        exact ag.fullInference _ _ _ _ (hu eq) ss
      · exact .symm (optional (th eq) _ _ (ag.fullScope _ _ _ (hu eq) ss)
          (ag.fullScope _ _ _ (hv eq) st))
  | defeq_eta a s f head args a' b ty s' d _ _ spine _ _ inferF piTy _ fl fr
      hs _ guard u v hu hv _ _ out ih jh th =>
    intro r k sl sf
    obtain ⟨fa, fs⟩ := Nat.max_le.mp fl
    have piScope {P : Nat → Prop} (sc : Scoped P f) : Scoped P (.pi a' b) :=
      reductScope ag piTy (ag.inferScope _ _ _ inferF sc)
    obtain ⟨es, ss⟩ := opened ag hs sl.2 sl.1 fs fa
    obtain ⟨ev, sv⟩ := opened ag hv (piScope sf).2 sl.1
      (fvbBound b (piScope (scopedBound f sf fr)).2) fa
    apply ConLeche.Rules.DefEq.eta (neutral names r (ag.head _ _ _ _ spine) guard out.2.1)
      (ag.inference _ _ _ _ inferF sf) (reduces ag piTy (ag.inferScope _ _ _ inferF sf))
      (.symm (optional ih r k sl.1 (piScope sf).1))
    · have hbody := optional jh (extend r d k) (k+1) ss
        ⟨scopedExtend f sf, by exact ⟨by simp [extend], fa, scopedExtend a sl.1⟩⟩
      simpa only [es, term, termExtend f sf fr, termExtend a sl.1 fa, extend, ite_true]
        using hbody
    · rw [← es]
      exact ag.fullInference _ _ _ _ hu ss
    · rw [← ev]
      exact optional th _ _ (ag.fullScope _ _ _ hu ss) sv
  | defeq_irrel a b p' s q l _ _ _ _ ha hp redP zeroP hb _ s2 l2 hq redQ zeroQ _ _ _ _ =>
    intro r k sa sb
    have sp := ag.inferScope _ _ _ ha sa
    have leftSort := ag.inference r k _ _ hp sp
    have leftRed := reduces ag redP (ag.inferScope _ _ _ hp sp)
    by_cases eq : p' = q
    · subst q
      exact .proofIrrel (ag.inference _ _ _ _ ha sa) leftSort leftRed (equivZero _ _ zeroP)
        (ag.inference _ _ _ _ hb sb) leftSort leftRed (equivZero _ _ zeroP)
    · have sq := ag.inferScope _ _ _ hb sb
      exact .proofIrrel (ag.inference _ _ _ _ ha sa) leftSort leftRed (equivZero _ _ zeroP)
        (ag.inference _ _ _ _ hb sb) (ag.inference _ _ _ _ (hq eq) sq)
        (reduces ag (redQ eq) (ag.inferScope _ _ _ (hq eq) sq)) (equivZero _ _ (zeroQ eq))

end VLean.Inclusion
