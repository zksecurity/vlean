import Proof.DefEqInclusion.Binders

set_option autoImplicit false

namespace VLean.Inclusion

variable {p : Buses} {names : Names} {env : ConLeche.Env}

private abbrev Related (env : ConLeche.Env) (names : Names) (a b : Expr) :=
  ∀ (w : World), Scoped w.available a → Scoped w.available b →
    ConLeche.Rules.DefEq env w.depth (term names w.index a) (term names w.index b)

private theorem optional {a b : Expr} (ih : a ≠ b → Related env names a b) :
    Related env names a b := by
  by_cases eq : a = b
  · subst b
    exact fun _ _ _ => .refl
  · exact ih eq

private theorem World.transfer (w : World) {bus : Expr → Expr → Prop}
    {target : Nat → ConLeche.Expr → ConLeche.Expr → Prop} (agreement : Transports names bus target)
    {a b : Expr} (h : bus a b) (s : Scoped w.available a) :
    target w.depth (term names w.index a) (term names w.index b) :=
  agreement _ _ _ _ _ h s w.below w.ordered

private theorem reduces (ag : Agreement p names env) {a b : Expr} (w : World)
    (h : a = b ∨ p.red a b) (s : Scoped w.available a) :
    ConLeche.Rules.Red env w.depth (term names w.index a) (term names w.index b) := by
  rcases h with rfl | step
  · exact .refl
  · exact w.transfer ag.reduction step s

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
    exact fun w sa sb => .symm (ih w sb sa)
  | defeq_red a a' b strict mode present step tail atEnd terminal out ih
  | defeq_red_ev a a' b _ _ _ _ _ _ strict mode _ present step tail atEnd _ out ih =>
    intro w sa sb
    apply ConLeche.Rules.DefEq.redL (w.transfer ag.reduction step sa)
    cases present with
    | false => rw [atEnd rfl]; exact .refl
    | true => exact ih rfl w (ag.redScope _ _ _ step sa) sb
  | defeq_app f x g y _ _ _ _ _ _ _ ih jh
  | defeq_app_ev f x g y _ _ _ _ _ _ _ _ ih jh =>
    intro w sa sb
    exact .app (optional ih w sa.1 sb.1) (optional jh w sa.2 sb.2)
  | defeq_sort u v n _ _ hu hv _ =>
    exact fun _ _ _ => .sort (ag.sorts _ _ _ hu hv)
  | defeq_const c us vs _ _ _ hs _ =>
    exact fun _ _ _ => .const (ag.constants _ _ hs)
  | defeq_pi a a' s t s' t' d _ _ _ fl fr hs ht _ _ ih jh =>
    intro w sl sr
    obtain ⟨fa, fs⟩ := Nat.max_le.mp fl
    obtain ⟨_, ft⟩ := Nat.max_le.mp fr
    obtain ⟨es, ss⟩ := opened w ag hs sl.2 sl.1 fs fa
    obtain ⟨et, st⟩ := opened w ag ht sr.2 sl.1 ft fa
    apply ConLeche.Rules.DefEq.symm
    apply ConLeche.Rules.DefEq.forallE (.symm (optional ih w sl.1 sr.1))
    rw [← es, ← et]
    exact .symm (optional jh (w.bind d) ss st)
  | defeq_lam a a' s t s' t' d _ _ _ fl fr hs ht _ u v hu hv _ _ ih jh th =>
    intro w sl sr
    obtain ⟨fa, fs⟩ := Nat.max_le.mp fl
    obtain ⟨_, ft⟩ := Nat.max_le.mp fr
    obtain ⟨es, ss⟩ := opened w ag hs sl.2 sl.1 fs fa
    obtain ⟨et, st⟩ := opened w ag ht sr.2 sl.1 ft fa
    have dom := (optional ih w sl.1 sr.1).symm
    apply ConLeche.Rules.DefEq.symm
    apply ConLeche.Rules.DefEq.lams
    by_cases eq : s' = t'
    · apply ConLeche.Rules.DefEqLams.outer dom
      rw [← es, ← et, eq]
      exact .refl
    · apply ConLeche.Rules.DefEqLams.inner dom
      · rw [← es, ← et]
        exact .symm (optional jh (w.bind d) ss st)
      · rw [← et]
        exact (w.bind d).transfer ag.fullInference (hv eq) st
      · rw [← es]
        exact (w.bind d).transfer ag.fullInference (hu eq) ss
      · exact .symm (optional (th eq) (w.bind d) (ag.fullScope _ _ _ (hu eq) ss)
          (ag.fullScope _ _ _ (hv eq) st))
  | defeq_eta a s f head args a' b ty s' d _ _ spine _ _ inferF piTy _ fl fr
      hs _ guard u v hu hv _ _ out ih jh th =>
    intro w sl sf
    obtain ⟨fa, fs⟩ := Nat.max_le.mp fl
    have piScope {P : Nat → Prop} (sc : Scoped P f) : Scoped P (.pi a' b) :=
      reductScope ag piTy (ag.inferScope _ _ _ inferF sc)
    obtain ⟨es, ss⟩ := opened w ag hs sl.2 sl.1 fs fa
    obtain ⟨ev, sv⟩ := opened w ag hv (piScope sf).2 sl.1
      (fvbBound b (piScope (scopedBound f sf fr)).2) fa
    apply ConLeche.Rules.DefEq.eta (neutral names w.index (ag.head _ _ _ _ spine) guard out.2.1)
      (w.transfer ag.inference inferF sf) (reduces ag w piTy (ag.inferScope _ _ _ inferF sf))
      (.symm (optional ih w sl.1 (piScope sf).1))
    · have hbody := optional jh (w.bind d) ss
        ⟨scopedBind w f sf fr, by exact ⟨Or.inr rfl, fa, scopedBind w a sl.1 fa⟩⟩
      rw [es] at hbody
      simpa only [term, World.bind, termExtend f sf fr, termExtend a sl.1 fa, extend, ite_true]
        using hbody
    · rw [← es]
      exact (w.bind d).transfer ag.fullInference hu ss
    · rw [← ev]
      exact optional th (w.bind d) (ag.fullScope _ _ _ hu ss) sv
  | defeq_irrel a b p' s q l _ _ _ _ ha hp redP zeroP hb _ s2 l2 hq redQ zeroQ _ _ _ _ =>
    intro w sa sb
    have sp := ag.inferScope _ _ _ ha sa
    have leftSort := w.transfer ag.inference hp sp
    have leftRed := reduces ag w redP (ag.inferScope _ _ _ hp sp)
    by_cases eq : p' = q
    · subst q
      exact .proofIrrel (w.transfer ag.inference ha sa) leftSort leftRed (equivZero _ _ zeroP)
        (w.transfer ag.inference hb sb) leftSort leftRed (equivZero _ _ zeroP)
    · have sq := ag.inferScope _ _ _ hb sb
      exact .proofIrrel (w.transfer ag.inference ha sa) leftSort leftRed (equivZero _ _ zeroP)
        (w.transfer ag.inference hb sb) (w.transfer ag.inference (hq eq) sq)
        (reduces ag w (redQ eq) (ag.inferScope _ _ _ (hq eq) sq)) (equivZero _ _ (zeroQ eq))

end VLean.Inclusion
