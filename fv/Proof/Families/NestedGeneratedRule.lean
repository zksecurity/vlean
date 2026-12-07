import Proof.CoreSoundness.Substitution
import Spec.Rules.Families.Nested
import ConLeche.Kernel.Inductives.GenRec
import ConLeche.Model.Inductives.GenRuleSyn

/-!
# The restored constructor equation against `ConLeche.classGenRule`

`classGenRule` spells a rule as `closeLams (pre ++ fvs.map binder) 0 (slot fvs ihs)` with, per
recursive field, `ih = closeLams (xs.map binder) _ (rec_t pvars idx (f xs))`
(`ConLeche.Model.classGenRule_spec`). The public equation (`MutualConstructor.minor.equationBody`)
is `CloseLam Abs (apps (apps minor fields) calls) (prefixVars ++ fields) rule`, each call the
closure `CloseLam Abs (recHead prefix indices (x args)) args call` (`MutualFieldsWith.recursive`).

* `closeLams_of_closeLam`: a public `λ`-closure over consecutive locals translates to `closeLams`
  over the translated annotations.
* `call_er`, `generatedRule_er`: with the restored data aligned to the generator's opened
  variables, telescopes and indices, the translated rule equals the generated one after erasing
  free-variable annotations (only shared-prefix variables differ in annotation, and both closures
  abstract them); `generatedRule_eq` is the exact equality at closed terms.
* `fold_calls`: the fold's calls and recursive fields as `PubCall` records.
-/

set_option autoImplicit false
namespace VLean.Families.NestedGeneratedRule
open VLean.Core VLean.Core.Families VLean.CoreSoundness

/-- Closing the last binder first: `closeLams` over a snoc list. -/
theorem closeLams_append (dom : ConLeche.Expr) (body : ConLeche.Expr) :
    ∀ (ds : List ConLeche.Expr) (i : Nat),
      ConLeche.closeLams (ds ++ [dom]) i body =
        ConLeche.closeLams ds i (.lam dom (body.abstract1 (i + ds.length) 0))
  | [], i => by simp [ConLeche.closeLams]
  | d :: ds, i => by
    simp only [List.cons_append, ConLeche.closeLams, closeLams_append dom body ds (i + 1),
      List.length_cons]
    rw [show i + (ds.length + 1) = i + 1 + ds.length by omega]

/-- **A public `λ`-closure is `closeLams`.** The opened locals sit at consecutive depths from
`i₀`; the binder domains are the translated annotations. -/
theorem closeLams_of_closeLam (n : Names) {i₀ : Nat} {e out : Expr} {xs : List Expr}
    (h : CloseLam Abs e xs out)
    (consecutive : ∀ (k : Nat) v, xs[k]? = some v → ∃ A, v = .fvar (i₀ + k) A) :
    term n id out = ConLeche.closeLams (xs.map fun v => (term n id v).fvarTypeD) i₀ (term n id e) := by
  induction h with
  | close_lam_nil e closed => simp [ConLeche.closeLams]
  | close_lam_snoc e ty body out d p bound abstracted prev src dst ih =>
    have hd : d = i₀ + p.length := by
      obtain ⟨A, hA⟩ := consecutive p.length (.fvar d ty) (by simp)
      exact (Expr.fvar.inj hA).1
    have hp : ∀ (k : Nat) v, p[k]? = some v → ∃ A, v = .fvar (i₀ + k) A := fun k v hv =>
      consecutive k v (by rw [List.getElem?_append_left (by
        exact (List.getElem?_eq_some_iff.mp hv).1)]; exact hv)
    have hb := singletonAbstraction n d 0 e ty body abstracted bound
    rw [ih hp]
    simp only [List.map_append, List.map_cons, List.map_nil]
    rw [closeLams_append]
    simp [term, ConLeche.Expr.fvarTypeD, ← hd, ← hb]

/-! ## Translation of spines and erasure -/

theorem term_apps (n : Names) (idx : Nat → Nat) :
    ∀ (xs : List Expr) (f : Expr), term n idx (apps f xs) =
      ConLeche.Expr.mkAppN (term n idx f) (xs.map (term n idx))
  | [], f => rfl
  | x :: xs, f => by
    simp only [apps, List.foldl_cons, List.map_cons, ConLeche.Expr.mkAppN] at *
    exact term_apps n idx xs (.app f x)

theorem mkAppN_append (f : ConLeche.Expr) : ∀ (as bs : List ConLeche.Expr),
    ConLeche.Expr.mkAppN (ConLeche.Expr.mkAppN f as) bs = ConLeche.Expr.mkAppN f (as ++ bs)
  | [], bs => rfl
  | a :: as, bs => by
    simp only [ConLeche.Expr.mkAppN, List.cons_append]
    exact mkAppN_append (.app f a) as bs

/-- The annotation erasure of the generators' comparisons. -/
abbrev ER (e : ConLeche.Expr) : ConLeche.Expr := e.eraseFVarTys

theorem er_mkAppN : ∀ (as : List ConLeche.Expr) (f : ConLeche.Expr),
    ER (ConLeche.Expr.mkAppN f as) = ConLeche.Expr.mkAppN (ER f) (as.map ER)
  | [], f => rfl
  | a :: as, f => by
    simp only [ConLeche.Expr.mkAppN, List.map_cons]
    rw [er_mkAppN as (.app f a)]
    rfl

theorem er_abstract1 : ∀ (e : ConLeche.Expr) (d k : Nat),
    ER (e.abstract1 d k) = (ER e).abstract1 d k := by
  intro e
  induction e with
  | bvar i => intro d k; rfl
  | fvar i t =>
    intro d k
    by_cases h : i = d <;>
      simp [ER, h, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars, ConLeche.Expr.abstract1]
  | sort u => intro d k; rfl
  | const m us => intro d k; rfl
  | lit l => intro d k; rfl
  | app f a ihf iha =>
    intro d k
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars,
      ConLeche.Expr.abstract1] at ihf iha ⊢
    rw [ihf, iha]
  | lam t b iht ihb =>
    intro d k
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars,
      ConLeche.Expr.abstract1] at iht ihb ⊢
    rw [iht, ihb]
  | forallE t b iht ihb =>
    intro d k
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars,
      ConLeche.Expr.abstract1] at iht ihb ⊢
    rw [iht, ihb]
  | letE t v b iht ihv ihb =>
    intro d k
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars,
      ConLeche.Expr.abstract1] at iht ihv ihb ⊢
    rw [iht, ihv, ihb]
  | proj sn i e ih =>
    intro d k
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars,
      ConLeche.Expr.abstract1] at ih ⊢
    rw [ih]

theorem er_closeLams : ∀ (ds : List ConLeche.Expr) (i : Nat) (b : ConLeche.Expr),
    ER (ConLeche.closeLams ds i b) = ConLeche.closeLams (ds.map ER) i (ER b)
  | [], i, b => rfl
  | d :: ds, i, b => by
    simp only [ConLeche.closeLams, List.map_cons]
    have ih := er_closeLams ds (i + 1) b
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars] at ih ⊢
    rw [← ih]
    have := er_abstract1 (ConLeche.closeLams ds (i + 1) b) i 0
    simp only [ER, ConLeche.Expr.eraseFVarTys] at this
    rw [this]

theorem er_of_closed : ∀ (e : ConLeche.Expr), e.hasFvar = false → ER e = e := by
  intro e
  induction e with
  | bvar i => intro _; rfl
  | fvar i t => intro h; simp [ConLeche.Expr.hasFvar] at h
  | sort u => intro _; rfl
  | const m us => intro _; rfl
  | lit l => intro _; rfl
  | app f a ihf iha =>
    intro h
    simp only [ConLeche.Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars] at ihf iha ⊢
    rw [ihf h.1, iha h.2]
  | lam t b iht ihb =>
    intro h
    simp only [ConLeche.Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars] at iht ihb ⊢
    rw [iht h.1, ihb h.2]
  | forallE t b iht ihb =>
    intro h
    simp only [ConLeche.Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars] at iht ihb ⊢
    rw [iht h.1, ihb h.2]
  | letE t v b iht ihv ihb =>
    intro h
    simp only [ConLeche.Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars] at iht ihv ihb ⊢
    rw [iht h.1.1, ihv h.1.2, ihb h.2]
  | proj sn i e ih =>
    intro h
    simp only [ConLeche.Expr.hasFvar] at h
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars] at ih ⊢
    rw [ih h]

/-! ## The restored rule against the generator -/

/-- **One restored recursive call** of the (restored) fold: the field `x'`, the opened
telescope `args`, the terminal `indices`, the recursor head, and the call closed over `args`. -/
structure PubCall where
  field : Expr
  args : List Expr
  indices : List Expr
  head : Expr
  call : Expr

/-- The call's closure, as the fold records it (`MutualFieldsWith.recursive`'s `recur`), over
the restored prefix, with the telescope's locals at consecutive depths from `d₀`. -/
def PubCall.Closes (pre : List Expr) (d₀ : Nat) (pc : PubCall) : Prop :=
  CloseLam Abs (.app (apps (apps pc.head pre) pc.indices) (apps pc.field pc.args)) pc.args pc.call ∧
    ∀ (k : Nat) v, pc.args[k]? = some v → ∃ A, v = .fvar (d₀ + k) A

/-- **Alignment of one call with the generator's `ih`**: the translated telescope and indices are
the generator's opened telescope and indices exactly, the head is its callee, the field agrees
up to annotation. -/
def CallAlign (n : Names) (rlvls : List ConLeche.Level) (pc : PubCall) (f : ConLeche.Expr)
    (xs idx : List ConLeche.Expr) (r : ConLeche.Name) : Prop :=
  pc.args.map (term n id) = xs ∧ pc.indices.map (term n id) = idx ∧
    term n id pc.head = .const r rlvls ∧ ER (term n id pc.field) = ER f

/-- **A restored call is the generator's `ih`, up to annotations.** -/
theorem call_er (n : Names) {rlvls : List ConLeche.Level} {pre : List Expr} {d₀ : Nat}
    {pc : PubCall} (h : pc.Closes pre d₀) {f : ConLeche.Expr} {xs idx : List ConLeche.Expr}
    {r : ConLeche.Name} {pvars : List ConLeche.Expr} {binder : ConLeche.Expr → ConLeche.Expr}
    (hb : ∀ v, binder v = v.fvarTypeD) (al : CallAlign n rlvls pc f xs idx r)
    (hpre : pre.map (fun v => ER (term n id v)) = pvars.map ER) :
    ER (term n id pc.call) =
      ER (ConLeche.closeLams (xs.map binder) d₀
        (ConLeche.Expr.mkAppN (.const r rlvls) (pvars ++ idx ++ [ConLeche.Expr.mkAppN f xs]))) := by
  obtain ⟨hclose, hcons⟩ := h
  obtain ⟨hargs, hidx, hhead, hfield⟩ := al
  have hbody : ER (term n id (.app (apps (apps pc.head pre) pc.indices) (apps pc.field pc.args))) =
      ER (ConLeche.Expr.mkAppN (.const r rlvls) (pvars ++ idx ++ [ConLeche.Expr.mkAppN f xs])) := by
    show ER (ConLeche.Expr.app (term n id (apps (apps pc.head pre) pc.indices))
      (term n id (apps pc.field pc.args))) = _
    rw [term_apps, term_apps, term_apps, mkAppN_append]
    have e1 : ConLeche.Expr.app (ConLeche.Expr.mkAppN (term n id pc.head)
        (List.map (term n id) pre ++ List.map (term n id) pc.indices))
        (ConLeche.Expr.mkAppN (term n id pc.field) (List.map (term n id) pc.args)) =
        ConLeche.Expr.mkAppN (term n id pc.head) (List.map (term n id) pre ++
          List.map (term n id) pc.indices ++
          [ConLeche.Expr.mkAppN (term n id pc.field) (List.map (term n id) pc.args)]) := by
      rw [List.append_assoc, ← mkAppN_append, ← mkAppN_append, ← mkAppN_append]; rfl
    rw [e1, er_mkAppN, er_mkAppN, hhead]
    congr 1
    simp only [List.map_append, List.map_cons, List.map_nil, er_mkAppN]
    rw [← hpre, ← hargs, ← hidx, hfield]
    simp [List.map_map, Function.comp_def]
  rw [closeLams_of_closeLam n hclose hcons, er_closeLams, er_closeLams]
  have hd : (pc.args.map fun v => (term n id v).fvarTypeD) = xs.map binder := by
    rw [← hargs, List.map_map]
    simp [hb]
  rw [hd, hbody]

/-- **Alignment of the restored prefix, fields and minor with the generator's.** The translated
binder annotations agree up to annotation erasure with the generator's prefix and field binders;
the minor is the slot's variable; the fields and the shared parameters are the generator's. -/
def OuterAlign (n : Names) (g : ConLeche.ClassGen) (pre fields : List Expr) (minor : Expr)
    (s : Nat) (fvs : List ConLeche.Expr) : Prop :=
  ((pre ++ fields).map fun v => ER (term n id v).fvarTypeD) = (g.pre ++ fvs.map g.binder).map ER ∧
  ER (term n id minor) = ER (g.slotVar s) ∧
  (fields.map fun v => ER (term n id v)) = fvs.map ER ∧
  (pre.map fun v => ER (term n id v)) = (ConLeche.Model.genPvars g).map ER

/-- **The restored constructor equation against `classGenRule`, up to annotation erasure.** The
restored rule `R` closes the restored minor applied to the restored fields and recursive calls
over the restored prefix and fields. With the generator's own spelling of its rule
(`classGenRule_spec`), the two agree after erasing free-variable annotations (which only the
shared-prefix variables carry differently, and which both closures abstract). The hypotheses
`outer` and `calls` are the alignment of the restored data with the generator's opened variables,
telescopes and indices. -/
theorem generatedRule_er (n : Names) {g : ConLeche.ClassGen} {recOf : Nat → Option ConLeche.Name}
    {rlvls : List ConLeche.Level} {c : Nat} {x : ConLeche.ClassCtor} {gen : ConLeche.Expr}
    (hgen : ConLeche.classGenRule g recOf rlvls c x = some gen)
    {pre fields : List Expr} {minor : Expr} {pcs : List PubCall} {R : Expr}
    (hR : CloseLam Abs (apps (apps minor fields) (pcs.map PubCall.call)) (pre ++ fields) R)
    (hcons : ∀ (k : Nat) v, (pre ++ fields)[k]? = some v → ∃ A, v = .fvar (0 + k) A)
    (hpcs : ∀ pc ∈ pcs, pc.Closes pre (g.pre.length + x.nF))
    (hlen : pcs.length = x.recs.length)
    (outer : ∀ s fvs res ws, ConLeche.Model.genSlotOf g c x.cv.name = some s →
      ConLeche.openPisAtFvars x.nF x.tyD g.pre.length = some (fvs, res) →
      ConLeche.targetPiDomsWith fvs x.tyN = some ws → OuterAlign n g pre fields minor s fvs)
    (calls : ∀ fvs res ws (l : Nat) q pc xs idx r, ConLeche.openPisAtFvars x.nF x.tyD g.pre.length =
        some (fvs, res) → ConLeche.targetPiDomsWith fvs x.tyN = some ws → x.recs[l]? = some q →
      pcs[l]? = some pc →
      g.ihParts q.2.1 q.2.2 (ws.getD q.1 default) (g.pre.length + x.nF) = some (xs, idx) →
      recOf q.2.1 = some r → CallAlign n rlvls pc (fvs.getD q.1 default) xs idx r) :
    ER (term n id R) = ER gen := by
  obtain ⟨s, fvs, res, ws, ihs, hs, -, hop, hws, rfl, hihlen, hihs⟩ :=
    ConLeche.Model.classGenRule_spec hgen
  obtain ⟨hdoms, hminor, hfields, hpre⟩ := outer s fvs res ws hs hop hws
  have hcalls : ((pcs.map PubCall.call).map fun e => ER (term n id e)) = ihs.map ER := by
    apply List.ext_getElem?
    intro l
    by_cases hl : l < pcs.length
    · have hq : l < x.recs.length := hlen ▸ hl
      obtain ⟨xs, idx, r, ih, hih, hparts, hr, hform⟩ :=
        hihs l (x.recs[l]) (List.getElem?_eq_getElem hq)
      have hpc : pcs[l]? = some pcs[l] := List.getElem?_eq_getElem hl
      have al := calls fvs res ws l _ pcs[l] xs idx r hop hws (List.getElem?_eq_getElem hq) hpc
        hparts hr
      have hc := call_er n (binder := g.binder) (hpcs _ (List.getElem_mem hl)) (fun _ => rfl) al
        hpre
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_map, hpc, hih]
      simp only [Option.map_some, Option.some.injEq]
      rw [hc, hform]
    · have hl' : ¬ l < ihs.length := by rw [hihlen, ← hlen]; exact hl
      rw [List.getElem?_eq_none (by simpa using hl), List.getElem?_eq_none (by simpa using hl')]
  rw [closeLams_of_closeLam n hR hcons, er_closeLams, er_closeLams]
  simp only [List.map_map, Function.comp_def] at hdoms ⊢
  rw [hdoms]
  congr 1
  rw [term_apps, term_apps, mkAppN_append, er_mkAppN, er_mkAppN, hminor]
  congr 1
  simp only [List.map_append, List.map_map, Function.comp_def] at hfields hcalls ⊢
  rw [hfields, hcalls]

theorem hasFvar_term (n : Names) (r : Nat → Nat) (e : Expr) (h : e.fvb = 0) :
    (term n r e).hasFvar = false := by
  induction e <;> simp_all [Expr.fvb, term, ConLeche.Expr.hasFvar]

/-- **The restored constructor equation is `classGenRule`'s rule**, given the alignment and the
closedness of the generated rule (its prefix and field variables are all abstracted;
`ConLeche.Model.classGenRule_closeOk`). -/
theorem generatedRule_eq (n : Names) {g : ConLeche.ClassGen} {recOf : Nat → Option ConLeche.Name}
    {rlvls : List ConLeche.Level} {c : Nat} {x : ConLeche.ClassCtor} {gen : ConLeche.Expr}
    (hgen : ConLeche.classGenRule g recOf rlvls c x = some gen)
    {pre fields : List Expr} {minor : Expr} {pcs : List PubCall} {R : Expr}
    (hR : CloseLam Abs (apps (apps minor fields) (pcs.map PubCall.call)) (pre ++ fields) R)
    (hcons : ∀ (k : Nat) v, (pre ++ fields)[k]? = some v → ∃ A, v = .fvar (0 + k) A)
    (hpcs : ∀ pc ∈ pcs, pc.Closes pre (g.pre.length + x.nF))
    (hlen : pcs.length = x.recs.length)
    (outer : ∀ s fvs res ws, ConLeche.Model.genSlotOf g c x.cv.name = some s →
      ConLeche.openPisAtFvars x.nF x.tyD g.pre.length = some (fvs, res) →
      ConLeche.targetPiDomsWith fvs x.tyN = some ws → OuterAlign n g pre fields minor s fvs)
    (calls : ∀ fvs res ws (l : Nat) q pc xs idx r, ConLeche.openPisAtFvars x.nF x.tyD g.pre.length =
        some (fvs, res) → ConLeche.targetPiDomsWith fvs x.tyN = some ws → x.recs[l]? = some q →
      pcs[l]? = some pc →
      g.ihParts q.2.1 q.2.2 (ws.getD q.1 default) (g.pre.length + x.nF) = some (xs, idx) →
      recOf q.2.1 = some r → CallAlign n rlvls pc (fvs.getD q.1 default) xs idx r)
    (closedR : R.fvb = 0) (closedGen : gen.hasFvar = false) :
    term n id R = gen := by
  have h := generatedRule_er n hgen hR hcons hpcs hlen outer calls
  rwa [er_of_closed _ (hasFvar_term n id R closedR), er_of_closed _ closedGen] at h

/-! ## The fold's calls -/

/-- **The fold's recursive fields and calls, as `PubCall`s.** Each call is the closure over its
telescope of the recursor of its target member at the shared prefix, the terminal indices and the
field applied to the telescope; fields and calls are in the fold's order. -/
theorem fold_calls {ann : Nat → Option Nat} {ΓF : Context} {added : Bool} {b : Block}
    {params prefixVars motives : List Expr} {minDepth : Nat}
    {fields domains hyps calls walked recursiveFields : List Expr} {rec : Bool}
    (h : MutualFieldsWith ann ΓF added b params prefixVars motives minDepth fields domains hyps
      calls walked recursiveFields rec) :
    ∃ pcs : List PubCall, calls = pcs.map PubCall.call ∧ recursiveFields = pcs.map PubCall.field ∧
      ∀ pc ∈ pcs, ∃ (t : Nat) (target : Member), b.members[t]? = some target ∧
        pc.head = recursorHead b target ∧
        CloseLam Abs (.app (apps (apps pc.head prefixVars) pc.indices) (apps pc.field pc.args))
          pc.args pc.call := by
  induction h with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | plain fields domains hyps calls walked recursiveFields x domain wasRecursive step absent ih =>
    exact ih
  | erased fields domains hyps calls walked recursiveFields args argumentDomains x domain terminal
      cursor wasRecursive step view absent ih =>
    exact ih
  | recursive fields domains hyps calls walked recursiveFields args argumentDomains indices x
      domain terminal cursor hypType call hypDepth wasRecursive t target motive step view member
      motiveAt shape result hyp recur ih =>
    obtain ⟨pcs, hc, hf, hall⟩ := ih
    refine ⟨pcs ++ [⟨x, args, indices, recursorHead b target, call⟩], ?_, ?_, ?_⟩
    · simp [hc]
    · simp [hf]
    · intro pc hpc
      rcases List.mem_append.mp hpc with hpc | hpc
      · exact hall pc hpc
      · obtain rfl := List.mem_singleton.mp hpc
        exact ⟨t, target, member, rfl, recur⟩

end VLean.Families.NestedGeneratedRule
