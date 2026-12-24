import Proof.K.Judgment.Binders.Stores

/-! The lambda and Pi cases of the simultaneous K judgment induction. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Binders
open Swirl Core Core.Families Expressions JudgmentRouting
open Application (Store ReadsInst)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context}

/-- AIR 140 opens the lambda body at the checked fresh index, checks the
domain and opened body, and abstracts the body's type. -/
theorem check_lam_row {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}
    {out : List Event} {x y rank : F}
    (inventory : checkInventory key = true) (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d) (inst : ReadsInst d traces events)
    (abs : ReadsAbs d traces events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 18 [x,y,rank])
    (selected : route.air = 140)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    Check Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  obtain ⟨h, rfl, rfl, rfl, parent⟩ :=
    of_provider (v := .checkLam) inventory routing provider selected
  have data := opening h store inst
  have result := lambdaResult h rfl store abs data
  obtain ⟨domainLt, domain⟩ := h.ranked routing (s := domainSite .checkLam)
    (by decide) h.live (by decide) parent
  have sort := toSort h store routing parent ih (s := domainSort .checkLam) (by decide)
  obtain ⟨bodyLt, body⟩ := h.ranked routing (s := bodySite .checkLam)
    (by decide) h.live (by decide) parent
  have fresh := data.fresh
  have closed := data.closed
  change Check Γ.1 Γ.2 (readExpr d traces _) (readExpr d traces _)
  rw [data.shape, result.shape] at closed ⊢
  rw [data.shape] at fresh
  exact Recursive.baseFull (.check_lam _ _ _ _ _ _ _ _ fresh data.opened (ih.check domainLt domain)
    sort (ih.check bodyLt body) result.abstractBody result.bound closed)

/-- AIR 142 checks the domain and opened codomain, reduces their types
to sorts when necessary, and combines the universes by LIMaxS. -/
theorem check_pi_row {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}
    {out : List Event} {x y rank : F}
    (inventory : checkInventory key = true) (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d) (inst : ReadsInst d traces events)
    (imax : ReadsLIMaxS d events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 18 [x,y,rank])
    (selected : route.air = 142)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    Check Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  obtain ⟨h, rfl, rfl, rfl, parent⟩ :=
    of_provider (v := .checkPi) inventory routing provider selected
  have data := opening h store inst
  obtain ⟨shape, combine⟩ := piResult h rfl store imax
  obtain ⟨domainLt, domain⟩ := h.ranked routing (s := domainSite .checkPi)
    (by decide) h.live (by decide) parent
  have domainIsSort := toSort h store routing parent ih (s := domainSort .checkPi) (by decide)
  obtain ⟨bodyLt, body⟩ := h.ranked routing (s := bodySite .checkPi)
    (by decide) h.live (by decide) parent
  have bodyIsSort := toSort h store routing parent ih (s := bodySort) (by decide)
  have fresh := data.fresh
  have closed := data.closed
  change Check Γ.1 Γ.2 (readExpr d traces _) (readExpr d traces _)
  rw [data.shape, shape] at closed ⊢
  rw [data.shape] at fresh
  exact Recursive.baseFull (.check_pi _ _ _ _ _ _ _ _ _ fresh data.opened (ih.check domainLt domain)
    domainIsSort (ih.check bodyLt body) bodyIsSort combine closed)

/-- AIR 149 infers the type of the opened lambda body and abstracts it
back under the binder. -/
theorem infer_lam_row {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}
    {out : List Event} {x y rank : F}
    (inventory : checkInventory key = true) (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d) (inst : ReadsInst d traces events)
    (abs : ReadsAbs d traces events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 19 [x,y,rank])
    (selected : route.air = 149)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    Infer Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  obtain ⟨h, rfl, rfl, rfl, parent⟩ :=
    of_provider (v := .inferLam) inventory routing provider selected
  have data := opening h store inst
  have result := lambdaResult h rfl store abs data
  obtain ⟨bodyLt, body⟩ := h.ranked routing (s := bodySite .inferLam)
    (by decide) h.live (by decide) parent
  have fresh := data.fresh
  have closed := data.closed
  change Infer Γ.1 Γ.2 (readExpr d traces _) (readExpr d traces _)
  rw [data.shape, result.shape] at closed ⊢
  rw [data.shape] at fresh
  exact Recursive.baseFull (.infer_lam _ _ _ _ _ _ fresh data.opened (ih.infer bodyLt body)
    result.abstractBody result.bound closed)

/-- AIR 151 combines the universes of the inferred domain and opened
codomain types after their optional reductions to sorts. -/
theorem infer_pi_row {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}
    {out : List Event} {x y rank : F}
    (inventory : checkInventory key = true) (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d) (inst : ReadsInst d traces events)
    (imax : ReadsLIMaxS d events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 19 [x,y,rank])
    (selected : route.air = 151)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    Infer Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  obtain ⟨h, rfl, rfl, rfl, parent⟩ :=
    of_provider (v := .inferPi) inventory routing provider selected
  have data := opening h store inst
  obtain ⟨shape, combine⟩ := piResult h rfl store imax
  obtain ⟨domainLt, domain⟩ := h.ranked routing (s := domainSite .inferPi)
    (by decide) h.live (by decide) parent
  have domainIsSort := toSort h store routing parent ih (s := domainSort .inferPi) (by decide)
  obtain ⟨bodyLt, body⟩ := h.ranked routing (s := bodySite .inferPi)
    (by decide) h.live (by decide) parent
  have bodyIsSort := toSort h store routing parent ih (s := bodySort) (by decide)
  have fresh := data.fresh
  have closed := data.closed
  change Infer Γ.1 Γ.2 (readExpr d traces _) (readExpr d traces _)
  rw [data.shape, shape] at closed ⊢
  rw [data.shape] at fresh
  exact Recursive.baseFull (.infer_pi _ _ _ _ _ _ _ _ _ fresh data.opened (ih.infer domainLt domain)
    domainIsSort (ih.infer bodyLt body) bodyIsSort combine closed)

#print axioms check_lam_row
#print axioms check_pi_row
#print axioms infer_lam_row
#print axioms infer_pi_row

end VLean.K.Judgment.Binders
