import Proof.Families.NestedErasure
import ConLeche.Model.Inductives.GenRuleSyn

/-!
# Datum independence of the generated recursor family

The checker's generator reads a class's constructor through a DATUM: the
first recorded walked normal form `tyN`. The public generator certificate
(`NestedPublicGenerator`) uses the class's own literal specialization
instead. This file shows the generated outputs do not depend on that
choice, up to erasing free-variable annotations, and exactly at closed
outputs.

Two generator inputs `g` and `g'` are related when they agree on every
field except the constructors' walked telescopes and the prefix, the
prefix agreeing after erasure (`SameGenUpTo`). Constructors are related
when they agree on everything but `tyN`, and the inductive hypotheses
read from the two walked telescopes agree after erasure at every opening
(`DatumAgree`). Then `classGenRule`, `ClassGen.minorTy`,
`ClassGen.prefixBinders` and `classGenRecTy` agree after erasure, and a
closed output of one is the output of the other.

These are explicit statements about the trusted generator's pure functions.
They assume no run of the checker.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedDatumIndependence
open ConLeche
open VLean.Families.NestedGeneratedRule (ER er_mkAppN er_abstract1 er_closeLams er_of_closed)

/-! ## Erasure -/

theorem er_closeTelescope : ∀ (ds : List ConLeche.Expr) (i : Nat) (b : ConLeche.Expr),
    ER (closeTelescope ds i b) = closeTelescope (ds.map ER) i (ER b)
  | [], i, b => rfl
  | d :: ds, i, b => by
    simp only [closeTelescope, List.map_cons]
    have ih := er_closeTelescope ds (i + 1) b
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars] at ih ⊢
    rw [← ih]
    have := er_abstract1 (closeTelescope ds (i + 1) b) i 0
    simp only [ER, ConLeche.Expr.eraseFVarTys] at this
    rw [this]

theorem hasFvar_er : ∀ (e : ConLeche.Expr), (ER e).hasFvar = e.hasFvar := by
  intro e
  induction e with
  | bvar i => rfl
  | fvar i t => simp [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars, ConLeche.Expr.hasFvar]
  | sort u => rfl
  | const m us => rfl
  | lit l => rfl
  | app f a ihf iha =>
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars, ConLeche.Expr.hasFvar] at ihf iha ⊢
    rw [ihf, iha]
  | lam t b iht ihb =>
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars, ConLeche.Expr.hasFvar] at iht ihb ⊢
    rw [iht, ihb]
  | forallE t b iht ihb =>
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars, ConLeche.Expr.hasFvar] at iht ihb ⊢
    rw [iht, ihb]
  | letE t v b iht ihv ihb =>
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars, ConLeche.Expr.hasFvar] at iht ihv ihb ⊢
    rw [iht, ihv, ihb]
  | proj sn i e ih =>
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars, ConLeche.Expr.hasFvar] at ih ⊢
    rw [ih]

/-- Terms equal after erasure are equal when one of them is closed. -/
theorem eq_of_er_closed {a b : ConLeche.Expr} (h : ER a = ER b) (closed : a.hasFvar = false) : b = a := by
  have hb : b.hasFvar = false := by rw [← hasFvar_er b, ← h, hasFvar_er]; exact closed
  rw [← er_of_closed b hb, ← h, er_of_closed a closed]

/-- An optional output equal after erasure to a closed output is that output. -/
theorem some_of_er_closed {o o' : Option ConLeche.Expr} {e : ConLeche.Expr} (h : o.map ER = o'.map ER)
    (ho : o = some e) (closed : e.hasFvar = false) : o' = some e := by
  subst ho
  cases o' with
  | none => simp at h
  | some e' =>
    simp only [Option.map_some, Option.some.injEq] at h
    rw [eq_of_er_closed h closed]

/-! ## Monadic maps up to erasure -/

theorem filterMapM_er {α : Type} :
    ∀ (L : List α) (f f' : α → Option (Option ConLeche.Expr)),
    (∀ a ∈ L, (f a).map (Option.map ER) = (f' a).map (Option.map ER)) →
    (L.filterMapM f).map (List.map ER) = (L.filterMapM f').map (List.map ER)
  | [], _, _, _ => rfl
  | a :: L, f, f', h => by
    have ha := h a List.mem_cons_self
    have hL := filterMapM_er L f f' (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [List.filterMapM_cons, List.filterMapM_cons]
    cases hfa : f a <;> cases hfa' : f' a <;> rw [hfa, hfa'] at ha <;> simp at ha
    · rfl
    · rename_i o o'
      cases o <;> cases o' <;> simp at ha
      · simp only [bind, Option.bind]
        exact hL
      · rename_i e e'
        simp only [bind, Option.bind]
        cases hm : L.filterMapM f <;> cases hm' : L.filterMapM f' <;> rw [hm, hm'] at hL <;>
          simp at hL
        all_goals first | rfl | simp [pure, ha, hL]

theorem mapM_er {α : Type} :
    ∀ (L : List α) (f f' : α → Option ConLeche.Expr),
    (∀ a ∈ L, (f a).map ER = (f' a).map ER) →
    (L.mapM f).map (List.map ER) = (L.mapM f').map (List.map ER)
  | [], _, _, _ => rfl
  | a :: L, f, f', h => by
    have ha := h a List.mem_cons_self
    have hL := mapM_er L f f' (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [List.mapM_cons, List.mapM_cons]
    cases hfa : f a <;> cases hfa' : f' a <;> rw [hfa, hfa'] at ha <;> simp at ha
    · rfl
    · simp only [bind, Option.bind]
      cases hm : L.mapM f <;> cases hm' : L.mapM f' <;> rw [hm, hm'] at hL <;> simp at hL
      all_goals first | rfl | simp [pure, ha, hL]

theorem bindL_er_list {o o' : Option (List ConLeche.Expr)}
    (f f' : List ConLeche.Expr → Option (List ConLeche.Expr))
    (hs : o.map (List.map ER) = o'.map (List.map ER))
    (h : ∀ a b, o = some a → o' = some b → a.map ER = b.map ER →
      (f a).map (List.map ER) = (f' b).map (List.map ER)) :
    (o >>= f).map (List.map ER) = (o' >>= f').map (List.map ER) := by
  cases o <;> cases o' <;> simp at hs
  · rfl
  · exact h _ _ rfl rfl hs

/-! ## The related inputs -/

/-- An inductive hypothesis's telescope and indices, up to erasure: the
variables (their indices), their binder domains and the indices. -/
def erIh (q : List ConLeche.Expr × List ConLeche.Expr) : List ConLeche.Expr × List ConLeche.Expr × List ConLeche.Expr :=
  (q.1.map ER, q.1.map fun x => ER x.fvarTypeD, q.2.map ER)

/-- **Two data of one constructor**: everything but the walked telescope is
the same, and the inductive hypotheses read off the two walked telescopes
agree after erasure at every opening of the declared fields. -/
structure DatumAgree (g : ClassGen) (x x' : ClassCtor) : Prop where
  cv : x'.cv = x.cv
  nF : x'.nF = x.nF
  kinds : x'.kinds = x.kinds
  tyD : x'.tyD = x.tyD
  walk : ∀ d fvs res, openPisAtFvars x.nF x.tyD d = some (fvs, res) →
    (targetPiDomsWith fvs x.tyN).isSome = (targetPiDomsWith fvs x'.tyN).isSome ∧
    ∀ ws ws', targetPiDomsWith fvs x.tyN = some ws → targetPiDomsWith fvs x'.tyN = some ws' →
      ∀ (i t tele : Nat), x.kinds.getD i .ordinary = .recursive t tele → ∀ e,
        (g.ihParts t tele (ws.getD i default) e).map erIh =
          (g.ihParts t tele (ws'.getD i default) e).map erIh

/-- **Two generator inputs differing only in the data and in the prefix up to erasure.** -/
def SameGenUpTo (g g' : ClassGen) : Prop :=
  g'.nP = g.nP ∧ g'.params = g.params ∧ g'.cls = g.cls ∧ g'.formerTys = g.formerTys ∧
    g'.slots = g.slots ∧ g'.elim = g.elim ∧ g'.pre.map ER = g.pre.map ER

theorem SameGenUpTo.pre_length {g g' : ClassGen} (h : SameGenUpTo g g') :
    g'.pre.length = g.pre.length := by
  simpa using congrArg List.length h.2.2.2.2.2.2

/-- A related generator is the first with its own data and prefix. -/
theorem SameGenUpTo.eq {g g' : ClassGen} (h : SameGenUpTo g g') :
    g' = { g with ctors := g'.ctors, pre := g'.pre } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := h
  cases g; cases g'
  simp_all

/-! ## Binds up to erasure -/

theorem bind_er_same {α : Type} (o : Option α) (f f' : α → Option ConLeche.Expr)
    (h : ∀ a, o = some a → (f a).map ER = (f' a).map ER) :
    (o >>= f).map ER = (o >>= f').map ER := by
  cases o with
  | none => rfl
  | some a => exact h a rfl

theorem bind_er_rel {α β : Type} (o : Option α) (o' : Option β) (f : α → Option ConLeche.Expr)
    (f' : β → Option ConLeche.Expr) (hs : o.isSome = o'.isSome)
    (h : ∀ a b, o = some a → o' = some b → (f a).map ER = (f' b).map ER) :
    (o >>= f).map ER = (o' >>= f').map ER := by
  cases o <;> cases o' <;> simp at hs
  · rfl
  · exact h _ _ rfl rfl

theorem bind_er_list {o o' : Option (List ConLeche.Expr)} (f f' : List ConLeche.Expr → Option ConLeche.Expr)
    (hs : o.map (List.map ER) = o'.map (List.map ER))
    (h : ∀ a b, o = some a → o' = some b → a.map ER = b.map ER → (f a).map ER = (f' b).map ER) :
    (o >>= f).map ER = (o' >>= f').map ER := by
  cases o <;> cases o' <;> simp at hs
  · rfl
  · exact h _ _ rfl rfl hs

section Projections
variable (g : ClassGen) (cs : List (List ClassCtor)) (pre : List ConLeche.Expr)

@[simp] theorem ihParts_with : ({ g with ctors := cs, pre := pre } : ClassGen).ihParts = g.ihParts := rfl
@[simp] theorem slotVar_with : ({ g with ctors := cs, pre := pre } : ClassGen).slotVar = g.slotVar := rfl
@[simp] theorem motVar_with : ({ g with ctors := cs, pre := pre } : ClassGen).motVar = g.motVar := rfl
@[simp] theorem binder_with : ({ g with ctors := cs, pre := pre } : ClassGen).binder = g.binder := rfl
@[simp] theorem major_with : ({ g with ctors := cs, pre := pre } : ClassGen).major = g.major := rfl
@[simp] theorem motiveTy_with :
    ({ g with ctors := cs, pre := pre } : ClassGen).motiveTy = g.motiveTy := rfl

end Projections

/-- One inductive hypothesis, up to erasure, from its telescope and indices up to erasure. -/
theorem ih_er {q q' : List ConLeche.Expr × List ConLeche.Expr} (h : erIh q = erIh q')
    {r : Name} {rl : List ConLeche.Level} {e : Nat} {pv : List ConLeche.Expr} {f : ConLeche.Expr} :
    ER (closeLams (q.1.map fun v => v.fvarTypeD) e
      (ConLeche.Expr.mkAppN (.const r rl) (pv ++ q.2 ++ [ConLeche.Expr.mkAppN f q.1]))) =
    ER (closeLams (q'.1.map fun v => v.fvarTypeD) e
      (ConLeche.Expr.mkAppN (.const r rl) (pv ++ q'.2 ++ [ConLeche.Expr.mkAppN f q'.1]))) := by
  simp only [erIh, Prod.mk.injEq] at h
  obtain ⟨hxs, hbs, hidx⟩ := h
  rw [er_closeLams, er_closeLams, er_mkAppN, er_mkAppN]
  simp only [List.map_map, Function.comp_def, List.map_append, List.map_cons, List.map_nil,
    er_mkAppN] at hxs hbs hidx ⊢
  rw [hbs, hidx, hxs]

/-- **The generated rule does not depend on the datum**, up to erasure. -/
theorem classGenRule_er {g g' : ClassGen} (hg : SameGenUpTo g g') {recOf : Nat → Option Name}
    {rl : List ConLeche.Level} {c : Nat} {x x' : ClassCtor} (hx : DatumAgree g x x') :
    (classGenRule g recOf rl c x).map ER = (classGenRule g' recOf rl c x').map ER := by
  obtain ⟨hcv, hnF, hkinds, htyD, hwalk⟩ := hx
  have hlen := hg.pre_length
  have hpre := hg.2.2.2.2.2.2
  rw [hg.eq] at hlen hpre ⊢
  simp only at hlen hpre
  unfold classGenRule
  simp only [hcv, hnF, htyD, hkinds, hlen, ihParts_with, slotVar_with, binder_with]
  apply bind_er_same
  intro sp _
  apply bind_er_same
  intro fr hop
  obtain ⟨hsome, hws⟩ := hwalk _ fr.1 fr.2 hop
  apply bind_er_rel _ _ _ _ hsome
  intro ws ws' hw hw'
  apply bind_er_list
  · apply filterMapM_er
    intro i _
    cases hk : x.kinds.getD i .ordinary with
    | ordinary => rfl
    | recursive t tele =>
      have hih := hws ws ws' hw hw' i t tele hk (g.pre.length + x.nF)
      simp only
      cases h1 : g.ihParts t tele (ws.getD i default) (g.pre.length + x.nF) <;>
        cases h2 : g.ihParts t tele (ws'.getD i default) (g.pre.length + x.nF) <;>
        rw [h1, h2] at hih <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
          Option.some.injEq] at hih
      all_goals first
        | rfl
        | (simp only [bind, Option.bind]
           cases recOf t with
           | none => rfl
           | some r =>
             simp only [pure, Option.map_some, Option.some.injEq]
             exact ih_er hih)
  · intro ihs ihs' _ _ hihs
    simp only [pure, Option.map_some, Option.some.injEq]
    rw [er_closeLams, er_closeLams, er_mkAppN, er_mkAppN]
    simp only [List.map_append, hpre, hihs]

/-- One inductive hypothesis's type, up to erasure. -/
theorem ihTy_er {q q' : List ConLeche.Expr × List ConLeche.Expr} (h : erIh q = erIh q')
    {m : ConLeche.Expr} {e : Nat} {f : ConLeche.Expr} :
    ER (closeTelescope (q.1.map fun v => v.fvarTypeD) e
      (ConLeche.Expr.mkAppN m (q.2 ++ [ConLeche.Expr.mkAppN f q.1]))) =
    ER (closeTelescope (q'.1.map fun v => v.fvarTypeD) e
      (ConLeche.Expr.mkAppN m (q'.2 ++ [ConLeche.Expr.mkAppN f q'.1]))) := by
  simp only [erIh, Prod.mk.injEq] at h
  obtain ⟨hxs, hbs, hidx⟩ := h
  rw [er_closeTelescope, er_closeTelescope, er_mkAppN, er_mkAppN]
  simp only [List.map_map, Function.comp_def, List.map_append, List.map_cons, List.map_nil,
    er_mkAppN] at hxs hbs hidx ⊢
  rw [hbs, hidx, hxs]

theorem ihStep_er (o o' : Option (List ConLeche.Expr × List ConLeche.Expr))
    (h : o.map erIh = o'.map erIh) (m f : ConLeche.Expr) (e : Nat) :
    (o >>= fun q => pure (closeTelescope (q.1.map fun v => v.fvarTypeD) e
      (ConLeche.Expr.mkAppN m (q.2 ++ [ConLeche.Expr.mkAppN f q.1])))).map ER =
    (o' >>= fun q => pure (closeTelescope (q.1.map fun v => v.fvarTypeD) e
      (ConLeche.Expr.mkAppN m (q.2 ++ [ConLeche.Expr.mkAppN f q.1])))).map ER := by
  cases o <;> cases o' <;> simp at h
  · rfl
  · simp only [bind, Option.bind, pure, Option.map_some, Option.some.injEq]
    exact ihTy_er (by simpa [erIh] using h)

theorem getD_mem {α : Type} [Inhabited α] {L : List α} {l : Nat} (h : l < L.length) :
    L.getD l default ∈ L := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

theorem mem_recs {x : ClassCtor} {q : Nat × Nat × Nat}
    (h : q ∈ (List.range x.nF).filterMap fun i => match x.kinds.getD i .ordinary with
      | .recursive t tele => some (i, t, tele)
      | .ordinary => none) :
    x.kinds.getD q.1 .ordinary = .recursive q.2.1 q.2.2 := by
  obtain ⟨i, -, hi⟩ := List.mem_filterMap.mp h
  revert hi
  cases hk : x.kinds.getD i .ordinary with
  | ordinary => simp
  | recursive t tele =>
    simp only [Option.some.injEq]
    intro hq
    subst hq
    exact hk

/-- **A minor premise does not depend on the datum**, up to erasure. -/
theorem minorTy_er {g g' : ClassGen} (hg : SameGenUpTo g g') {c d : Nat} {x x' : ClassCtor}
    (hx : DatumAgree g x x') :
    (g.minorTy c x d).map ER = (g'.minorTy c x' d).map ER := by
  obtain ⟨hcv, hnF, hkinds, htyD, hwalk⟩ := hx
  rw [hg.eq]
  unfold ClassGen.minorTy
  simp only [hcv, hnF, htyD, hkinds, ihParts_with, motVar_with, binder_with]
  apply bind_er_same
  intro fr hop
  obtain ⟨hsome, hws⟩ := hwalk _ fr.1 fr.2 hop
  apply bind_er_rel _ _ _ _ hsome
  intro ws ws' hw hw'
  apply bind_er_list
  · apply mapM_er
    intro l hl
    have hl' := List.mem_range.mp hl
    have hk := mem_recs (getD_mem hl')
    have hih := hws ws ws' hw hw' _ _ _ hk (d + x.nF + l)
    exact ihStep_er _ _ hih _ _ _
  · intro ihs ihs' _ _ hihs
    simp only [pure, Option.map_some, Option.some.injEq]
    rw [er_closeTelescope, er_closeTelescope]
    simp only [List.map_append, hihs]

/-- **The generated recursor type depends on the prefix only up to erasure.** -/
theorem classGenRecTy_er {g g' : ClassGen} (hg : SameGenUpTo g g') (c : Nat) :
    (classGenRecTy g c).map ER = (classGenRecTy g' c).map ER := by
  have hlen := hg.pre_length
  have hpre := hg.2.2.2.2.2.2
  rw [hg.eq] at hlen hpre ⊢
  simp only at hlen hpre
  unfold classGenRecTy
  simp only [hlen, major_with, motVar_with, binder_with]
  apply bind_er_same
  intro q _
  simp only [pure, Option.map_some, Option.some.injEq]
  rw [er_closeTelescope, er_closeTelescope]
  simp only [List.map_append, hpre]

/-- Two constructor lists, related datum by datum. -/
inductive Agree (g : ClassGen) : List ClassCtor → List ClassCtor → Prop
  | nil : Agree g [] []
  | cons {x x' : ClassCtor} {l l' : List ClassCtor} : DatumAgree g x x' → Agree g l l' →
      Agree g (x :: l) (x' :: l')

/-- The constructors of every class, related datum by datum. -/
def CtorsAgree (g g' : ClassGen) : Prop :=
  ∀ c, Agree g (g.ctors.getD c []) (g'.ctors.getD c [])

theorem find_agree {g : ClassGen} (C : Name) : ∀ {l l' : List ClassCtor},
    Agree g l l' →
    (l.find? (·.cv.name == C) = none ∧ l'.find? (·.cv.name == C) = none) ∨
    ∃ x x', l.find? (·.cv.name == C) = some x ∧ l'.find? (·.cv.name == C) = some x' ∧
      DatumAgree g x x'
  | [], [], .nil => .inl ⟨rfl, rfl⟩
  | x :: _, x' :: _, .cons h hs => by
    by_cases hx : (x.cv.name == C) = true
    · exact .inr ⟨x, x', by simp [List.find?, hx], by simp [List.find?, h.cv, hx], h⟩
    · have := find_agree C hs
      simp only [Bool.not_eq_true] at hx
      simpa [List.find?, hx, h.cv] using this

/-- **The prefix does not depend on the data**, up to erasure. -/
theorem prefixBinders_er {g g' : ClassGen} (hg : SameGenUpTo g g') (hc : CtorsAgree g g') :
    g.prefixBinders.map (List.map ER) = g'.prefixBinders.map (List.map ER) := by
  have hg' := hg
  obtain ⟨hnP, hparams, -, -, hslots, -, -⟩ := hg'
  have hm : g'.motiveTy = g.motiveTy := by rw [hg.eq]; rfl
  have hb : g'.binder = g.binder := rfl
  unfold ClassGen.prefixBinders
  simp only [hnP, hparams, hslots, hm, hb]
  apply bindL_er_list
  · apply mapM_er
    intro s _
    cases g.slots.getD s default with
    | motive k => rfl
    | minor c C ihs =>
      simp only
      rcases find_agree C (hc c) with ⟨h1, h2⟩ | ⟨x, x', h1, h2, hx⟩
      · rw [h1, h2]; rfl
      · rw [h1, h2]
        exact minorTy_er hg hx
  · intro a b _ _ hab
    simp only [pure, Option.map_some, List.map_append, hab]

/-- Related data stay related at a generator with another prefix. -/
theorem DatumAgree.withPre {g : ClassGen} {x x' : ClassCtor} (h : DatumAgree g x x')
    (pre : List ConLeche.Expr) : DatumAgree { g with pre := pre } x x' :=
  ⟨h.cv, h.nF, h.kinds, h.tyD, h.walk⟩

theorem Agree.withPre {g : ClassGen} (pre : List ConLeche.Expr) :
    ∀ {l l' : List ClassCtor}, Agree g l l' → Agree { g with pre := pre } l l'
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (h.withPre pre) (hs.withPre pre)

/-- **The generators of two data, each at its own computed prefix**, are related. -/
theorem sameGen_withPre {g0 g0' : ClassGen} (hg : SameGenUpTo g0 g0') (hc : CtorsAgree g0 g0')
    {pre pre' : List ConLeche.Expr} (hp : g0.prefixBinders = some pre)
    (hp' : g0'.prefixBinders = some pre') :
    SameGenUpTo { g0 with pre := pre } { g0' with pre := pre' } := by
  have h := prefixBinders_er hg hc
  rw [hp, hp'] at h
  simp only [Option.map_some, Option.some.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hg
  exact ⟨h1, h2, h3, h4, h5, h6, h.symm⟩

theorem ctorsAgree_withPre {g0 g0' : ClassGen} (hc : CtorsAgree g0 g0')
    (pre pre' : List ConLeche.Expr) :
    CtorsAgree { g0 with pre := pre } { g0' with pre := pre' } :=
  fun c => (hc c).withPre pre

/-! ## Closed outputs -/

/-- **A closed generated recursor type is the other datum's.** -/
theorem classGenRecTy_of_closed {g g' : ClassGen} (hg : SameGenUpTo g g') {c : Nat} {T : ConLeche.Expr}
    (h : classGenRecTy g c = some T) (closed : T.hasFvar = false) : classGenRecTy g' c = some T :=
  some_of_er_closed (classGenRecTy_er hg c) h closed

/-- **A closed generated rule is the other datum's.** -/
theorem classGenRule_of_closed {g g' : ClassGen} (hg : SameGenUpTo g g') {recOf : Nat → Option Name}
    {rl : List ConLeche.Level} {c : Nat} {x x' : ClassCtor} (hx : DatumAgree g x x') {R : ConLeche.Expr}
    (h : classGenRule g recOf rl c x = some R) (closed : R.hasFvar = false) :
    classGenRule g' recOf rl c x' = some R :=
  some_of_er_closed (classGenRule_er hg hx) h closed

end VLean.FamilySoundness.NestedDatumIndependence
