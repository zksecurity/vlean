import ConLeche.Model.Rules.InferSoundG
import ConLeche.Model.Rules.DefEqSound

set_option autoImplicit false

-- Adapted from con-leche's InferSoundG and DefEqSound. Only the rigidity
-- of a pi subject is used in their hereditary alternative.
namespace VLean.CoreSoundness.Grades
open ConLeche ConLeche.Model.Rules ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.Rules
variable {V : Type _} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat}

theorem sortAtGrade {g : Grade} {d : Nat} {e s : Expr} {u : Level}
    (hs : InferSem M φ g d e s) (hu : RedSem M φ d s (.sort u))
    (hur : ∀ a b, s ≠ .forallE a b) (hfe : Frame d e) :
    ∀ σ : Nat → V, FvarsOk M φ σ e → (g = .io → WellDenotedTy M φ σ ρ₀ e) →
      WellDenoted M φ σ ρ₀ e ∧ eval M φ σ ρ₀ e ∈ˢ (univ (u.eval φ) : V) := by
  cases g with
  | full => exact fun σ hσ _ => sortSem_of hs hu hfe σ hσ
  | io =>
    obtain ⟨hfs, hsub, hrow⟩ := hs hfe
    obtain ⟨-, -, hred⟩ := hu hfs
    intro σ hσ hty
    have hty := hty rfl
    rcases (hrow σ hσ hty.1).1 with h | h | h
    · exact absurd h hty.2.ne_pt
    · obtain ⟨hgs, hm⟩ := h
      have heq := (hred σ (hσ.of_subset hsub) hgs.1 hgs.2.ne_pt).2
      rw [heq, eval_sort] at hm
      exact ⟨hty.1, hm⟩
    · obtain ⟨_, _, rfl⟩ := h.forallE
      exact False.elim (hur _ _ rfl)

/-! ## `∀` and `let` at a grade -/

/-- **A ∀-type at a grade**: the domain's and the opened body's sort facts. -/
theorem piSound {g : Grade} {d : Nat} {ty body s bs : Expr}
    {u v out : Level} (combined : out.eval φ = (Level.imax u v).eval φ)
    (hs : InferSem M φ g d ty s) (hu : RedSem M φ d s (.sort u))
    (hur : ∀ a b, s ≠ .forallE a b)
    (hbs : InferSem M φ g (d + 1) (body.instantiate1 (.fvar d ty)) bs)
    (hv : RedSem M φ (d + 1) bs (.sort v))
    (hvr : ∀ a b, bs ≠ .forallE a b) :
    InferSem M φ g d (.forallE ty body) (.sort out) := by
  refine InferSem.of_uniform fun hfr => ?_
  obtain ⟨hfty, hwb, hbb, hLb, hsty, hsb⟩ := Frame.binder (Or.inr rfl) hfr
  obtain ⟨hres, hsubr⟩ := frame_atom (d := d) (e := .sort out)
    (by simp [Expr.fvarLeaves]) (by simp [Expr.WScoped]) (by simp [Expr.looseBVarsBounded])
  refine ⟨hres, hsubr _, fun σ hσ hgr => ?_⟩
  have hgr' : g = .io → WellDenoted M φ σ ρ₀ ty ∧ IsTy (eval M φ σ ρ₀ ty) ∧
      (∀ x, x ∈ˢ eval M φ σ ρ₀ ty → WellDenoted M φ σ (push x ρ₀) body) ∧
      (∀ x, x ∈ˢ eval M φ σ ρ₀ ty → IsTy (eval M φ σ (push x ρ₀) body)) := fun hg => by
    have h := hgr hg
    rw [WD_forallE] at h
    exact h
  have hdom := sortAtGrade hs hu hur hfty σ (hσ.of_subset hsty)
    (fun hg => ⟨(hgr' hg).1, (hgr' hg).2.1⟩)
  have hdomTy : WellDenotedTy M φ σ ρ₀ ty := ⟨hdom.1, IsTy_of_mem_univ hdom.2⟩
  have hcod : ∀ x, x ∈ˢ eval M φ σ ρ₀ ty →
      WellDenoted M φ σ (push x ρ₀) body ∧
        eval M φ σ (push x ρ₀) body ∈ˢ (univ (v.eval φ) : V) := by
    intro x hx
    have h := sortAtGrade hbs hv hvr (Frame.open hfty hwb hbb hLb) (setF σ d x)
      (FvarsOk.open (hσ.of_subset hsty) (hσ.of_subset hsb) hfty.1 hwb hx hdomTy)
      (fun hg => by
        rw [WellDenotedTy, WD_open hwb.fvarsBelow, eval_open hwb.fvarsBelow]
        exact ⟨(hgr' hg).2.2.1 x hx, (hgr' hg).2.2.2 x hx⟩)
    rw [WD_open hwb.fvarsBelow, eval_open hwb.fvarsBelow] at h
    exact h
  refine ⟨?_, ⟨by simp, IsTy_univ _⟩, ?_⟩
  · rw [WD_forallE]
    exact ⟨hdom.1, hdomTy.2, fun x hx => (hcod x hx).1,
      fun x hx => IsTy_of_mem_univ (hcod x hx).2⟩
  · rw [eval_forallE, eval_sort, combined]
    exact piV_mem_univ hdom.2 fun x hx => (hcod x hx).2


theorem appSoundIO {d : Nat} {f a tf ty body : Expr}
    (htf : InferSemIO M φ d f tf) (hw : RedSem M φ d tf (.forallE ty body))
    (hwr : ∀ t b, tf = .forallE t b → tf = .forallE ty body) :
    InferSemIO M φ d (.app f a) (body.instantiate1 a) := by
  intro hfr
  obtain ⟨hff, hfa⟩ := Frame.app hfr
  obtain ⟨htff, htfsub, hrowF⟩ := htf hff
  obtain ⟨hpif, hpisub, hredf⟩ := hw htff
  obtain ⟨-, hwb, hbb, hLb, -, hsb⟩ := Frame.binder (Or.inr rfl) hpif
  obtain ⟨hres, hsubr⟩ := Frame.inst hwb hbb hLb hfa
  have hpiF : LeavesSub (.forallE ty body) (.app f a) :=
    LeavesSub.trans hpisub (LeavesSub.trans htfsub LeavesSub.app_fn)
  refine ⟨hres, fun l hl => (hsubr l hl).elim (fun h => hpiF l (hsb l h))
    (LeavesSub.app_arg l), fun σ hσ hge => ?_⟩
  rw [WD_app] at hge
  obtain ⟨hokf, hoka, hap⟩ := hge
  rw [eval_app]
  by_cases hfp : eval M φ σ ρ₀ f = pt
  · rw [hfp, app_pt]; exact IORelN.pt
  obtain ⟨hrelF, hneuF⟩ := hrowF σ (hσ.of_subset LeavesSub.app_fn) hokf
  by_cases hm : IOMem M φ σ ρ₀ tf (eval M φ σ ρ₀ f)
  · obtain ⟨hgtf, hmf⟩ := hm
    obtain ⟨hgpi, heqpi⟩ := hredf σ (hσ.of_subset (LeavesSub.trans htfsub LeavesSub.app_fn))
      hgtf.1 hgtf.2.ne_pt
    obtain ⟨-, hTty, hgbody, hTbody⟩ := (WD_forallE M φ σ ρ₀ ty body) ▸ hgpi
    rw [heqpi, eval_forallE] at hmf
    have ha2 : eval M φ σ ρ₀ a ∈ˢ eval M φ σ ρ₀ ty := hap.mem (mem_piSet_of_mem_piV hmf hfp)
    refine IORelN.of_mem ⟨?_, ?_⟩ ?_
    · rw [WD_inst0 hfa.2.1 body hoka]; exact hgbody _ ha2
    · rw [eval_inst0 hfa.2.1]; exact hTbody _ ha2
    · rw [eval_inst0 hfa.2.1]; exact app_mem_piV hmf ha2
  rcases hrelF with h | h | h
  · exact absurd h hfp
  · exact absurd h hm
  · refine ⟨?_, fun hneu => ?_⟩
    · obtain ⟨ty', body', rfl⟩ := h.forallE
      have heq := hwr _ _ rfl
      injection heq with hty hbody
      subst hty hbody
      rw [IOHered_forallE] at h
      obtain ⟨-, ⟨F, hF⟩, -, hall⟩ := h
      have ha2 : eval M φ σ ρ₀ a ∈ˢ eval M φ σ ρ₀ ty' := by
        rw [hF] at hap; exact (appliesTo_graph.mp hap).2
      exact IORel_inst0 hfa.2.1 (fun ρ => (WD_closed hfa.2.1 ρ ρ₀).mpr hoka) (hall _ ha2)
    · have hfneu : f.ioNeutral = true := by
        simpa [ConLeche.Expr.ioNeutral, ConLeche.Expr.getAppFn] using hneu
      rcases hneuF hfneu with h' | h'
      · exact absurd h' hfp
      · exact absurd h' hm


theorem propMem {d : Nat} {T tt : Expr} {w : Level}
    (hsem : InferSemIO M φ d T tt) (hrs : RedSem M φ d tt (.sort w))
    (hr : ∀ a b, tt ≠ .forallE a b) (hw0 : w.eval φ = 0) (hfT : Frame d T)
    (σ : Nat → V) (v : V) (hσ : FvarsOk M φ σ T) (hm : IOMem M φ σ ρ₀ T v) : v = pt := by
  obtain ⟨hwT, hvm⟩ := hm
  obtain ⟨hftt, hsub, hrow⟩ := hsem hfT
  rcases (hrow σ hσ hwT.1).1 with h | h | h
  · exact absurd h hwT.2.ne_pt
  · obtain ⟨hwtt, hTm⟩ := h
    obtain ⟨-, -, hs⟩ := hrs hftt
    obtain ⟨-, heq⟩ := hs σ (hσ.of_subset hsub) hwtt.1 hwtt.2.ne_pt
    rw [heq, eval_sort, hw0] at hTm
    exact mem_univ_zero hTm hvm
  · obtain ⟨_, _, rfl⟩ := h.forallE
    exact False.elim (hr _ _ rfl)

/-- At a type that is not a ∀ the io claim is the point or a member. -/
theorem propNonPi {d : Nat} {T tt : Expr} {w : Level}
    (hsem : InferSemIO M φ d T tt) (hrs : RedSem M φ d tt (.sort w))
    (hr : ∀ a b, tt ≠ .forallE a b) (hw0 : w.eval φ = 0)
    (hnf : ∀ ty body, T ≠ .forallE ty body) : PropPt M φ d T := by
  intro hfT σ v hσ h
  rcases h.of_not_forallE hnf with h | h
  · exact h
  · exact propMem hsem hrs hr hw0 hfT σ v hσ h

/-- At a ∀: the member half as above; the hereditary half is the point at its witness by the
body's claim (opened at the witness, `IORel_open`), a contradiction. -/
theorem propPi {d : Nat} {ty body tt : Expr} {w : Level}
    (hsem : InferSemIO M φ d (.forallE ty body) tt) (hrs : RedSem M φ d tt (.sort w))
    (hr : ∀ a b, tt ≠ .forallE a b) (hw0 : w.eval φ = 0)
    (hbody : PropPt M φ (d + 1) (body.instantiate1 (.fvar d ty))) :
    PropPt M φ d (.forallE ty body) := by
  intro hfT σ v hσ h
  rcases h with h | h | h
  · exact h
  · exact propMem hsem hrs hr hw0 hfT σ v hσ h
  · rw [IOHered_forallE] at h
    obtain ⟨hwT, -, ⟨x₀, hx₀, hne⟩, hall⟩ := h
    obtain ⟨hfty, hwb, hbb, hLb, hsty, hsb⟩ := Frame.binder (Or.inr rfl) hfT
    refine absurd (hbody (Frame.open hfty hwb hbb hLb) (setF σ d x₀) _
      (FvarsOk.open (hσ.of_subset hsty) (hσ.of_subset hsb) hfty.1 hwb hx₀ hwT) ?_) hne
    have h := hall x₀ hx₀
    rw [← instE_zero] at h
    exact (IORel_open body 0 ρ₀ _ hwb.fvarsBelow).mpr h


end VLean.CoreSoundness.Grades
