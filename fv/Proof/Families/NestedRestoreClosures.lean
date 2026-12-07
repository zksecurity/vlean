import Proof.Families.NestedGeneratedRule
import Proof.Families.Binders

/-!
# Closing restored rules at renumbered locals

`NestedGeneratedRule` closes opened locals that already sit at consecutive depths. A raw
certificate's locals have gaps (`OrderedBinders`: strictly increasing depths), and the generated
rule's variables are consecutive. Here the translation takes a free-variable renumbering `ρ` that
sends the `k`-th opened local to `i₀ + k` (`exists_renumbering`), and the restored rule's closure
is shown to be `closeLams` at that renumbering (`closeLams_of_closeLam_ρ`); the generator
comparison (`generatedRule_er_ρ`, `generatedRule_eq_ρ`) is then stated at `ρ`, with the closed
rule's translation independent of the renumbering (`term_eq_of_fvb_zero`).
-/

set_option autoImplicit false
namespace VLean.Families.NestedRestoreClosures
open VLean.Core VLean.Core.Families VLean.CoreSoundness VLean.Families.NestedGeneratedRule
open VLean.TermAdmission (OrderedBinders localDepth)

/-- The renumbering condition for a list of opened locals: the `k`-th is sent to `i₀ + k`, and
no lower local is sent there. -/
def Renumbers (ρ : Nat → Nat) (i₀ : Nat) (xs : List Expr) : Prop :=
  ∀ (k : Nat) d A, xs[k]? = some (.fvar d A) → ρ d = i₀ + k ∧ ∀ i < d, ρ i ≠ i₀ + k

/-- **A public `λ`-closure over ordered locals is `closeLams` at a renumbering.** -/
theorem closeLams_of_closeLam_ρ (n : Names) (ρ : Nat → Nat) {i₀ : Nat} {e out : Expr}
    {xs : List Expr} (h : CloseLam Abs e xs out) (pos : Renumbers ρ i₀ xs) :
    term n ρ out = ConLeche.closeLams (xs.map fun v => (term n ρ v).fvarTypeD) i₀ (term n ρ e) := by
  induction h with
  | close_lam_nil e closed => simp [ConLeche.closeLams]
  | close_lam_snoc e ty body out d p bound abstracted prev src dst ih =>
    have hp : Renumbers ρ i₀ p := fun k d' A hk => pos k d' A (by
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1]; exact hk)
    obtain ⟨hd, huniq⟩ := pos p.length d ty (by simp)
    have hb := abstractMapped n abstracted ρ bound (fun i hi => by rw [hd]; exact huniq i hi)
    rw [ih hp]
    simp only [List.map_append, List.map_cons, List.map_nil]
    rw [closeLams_append]
    simp [term, ConLeche.Expr.fvarTypeD, ← hd, ← hb]

/-- **Ordered locals can be renumbered consecutively.** -/
theorem exists_renumbering (xs : List Expr) (ord : OrderedBinders xs) (i₀ : Nat) :
    ∃ ρ : Nat → Nat, Renumbers ρ i₀ xs := by
  let ds := xs.map localDepth
  have nodup : ds.Nodup := ord.increasing.imp (fun h => Nat.ne_of_lt h)
  refine ⟨fun i => if i ∈ ds then i₀ + ds.idxOf i else i + i₀ + xs.length, ?_⟩
  intro k d A hk
  have hkl : k < xs.length := (List.getElem?_eq_some_iff.mp hk).1
  have hdk : ds[k]? = some d := by
    simp only [ds, List.getElem?_map, hk]; rfl
  have hdk' : ds[k]'(by simpa [ds] using hkl) = d := by
    simpa using (List.getElem?_eq_some_iff.mp hdk).2
  have hmem : d ∈ ds := hdk' ▸ List.getElem_mem _
  have geq : ∀ (a b : Nat) (h1 : a < ds.length) (h2 : b < ds.length), a = b → ds[a] = ds[b] := by
    intro a b _ _ h; subst h; rfl
  have hltd : ds.idxOf d < ds.length := List.idxOf_lt_length_of_mem hmem
  have hidx : ds.idxOf d = k := by
    have e := List.getElem_idxOf hltd
    exact (List.Nodup.getElem_inj nodup).mp (e.trans hdk'.symm)
  refine ⟨by simp [hmem, hidx], fun i hi => ?_⟩
  by_cases him : i ∈ ds
  · simp only [him, ↓reduceIte]
    intro heq
    have hlti : ds.idxOf i < ds.length := List.idxOf_lt_length_of_mem him
    have e1 := List.getElem_idxOf hlti
    have e2 := List.getElem_idxOf hltd
    have : i = d := by rw [← e1, ← e2]; exact geq _ _ _ _ (by omega)
    omega
  · simp only [him, ↓reduceIte]
    omega

/-- **A closed term translates independently of the renumbering.** -/
theorem term_eq_of_fvb_zero (n : Names) (ρ ρ' : Nat → Nat) :
    ∀ (e : Expr), e.fvb = 0 → term n ρ e = term n ρ' e := by
  intro e
  induction e <;> simp_all [Expr.fvb, term]

/-- Erased translation reads only the renumbering of used locals. -/
theorem er_term_congr (n : Names) (ρ ρ' : Nat → Nat) :
    ∀ (e : Expr), (∀ d, usesLocal d e = true → ρ d = ρ' d) →
      ER (term n ρ e) = ER (term n ρ' e) := by
  intro e
  induction e with
  | fvar d A _ =>
    intro same
    have eq := same d (by simp [usesLocal])
    simp [term, ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars, eq]
  | app a b iha ihb | pi a b iha ihb | lam a b iha ihb =>
    intro same
    have ea := iha (fun d h => same d (by simp [usesLocal, h]))
    have eb := ihb (fun d h => same d (by simp [usesLocal, h]))
    simp only [ER, ConLeche.Expr.eraseFVarTys, term, ConLeche.Expr.replaceFVars] at ea eb ⊢
    rw [ea, eb]
  | letE A val body ihA ihV ihB =>
    intro same
    have ea := ihA (fun d h => same d (by simp [usesLocal, h]))
    have ev := ihV (fun d h => same d (by simp [usesLocal, h]))
    have eb := ihB (fun d h => same d (by simp [usesLocal, h]))
    simp only [ER, ConLeche.Expr.eraseFVarTys, term, ConLeche.Expr.replaceFVars] at ea ev eb ⊢
    rw [ea, ev, eb]
  | proj c i a ih =>
    intro same
    have ea := ih same
    simp only [ER, ConLeche.Expr.eraseFVarTys, term, ConLeche.Expr.replaceFVars] at ea ⊢
    rw [ea]
  | _ => intro _; rfl

/-- **Alignment of a restored call with the generator's `ih`, at the call's renumbering `ρ`.**
The call's telescope is renumbered consecutively from `d₀`, its translation is the generator's
opened telescope, its indices the generator's, its head the callee; the field and the shared
prefix agree up to annotation erasure. -/
def CallAlignρ (n : Names) (ρ : Nat → Nat) (rlvls : List ConLeche.Level) (d₀ : Nat)
    (pre : List Expr) (pc : PubCall) (pvars : List ConLeche.Expr) (f : ConLeche.Expr)
    (xs idx : List ConLeche.Expr) (r : ConLeche.Name) : Prop :=
  Renumbers ρ d₀ pc.args ∧ pc.args.map (term n ρ) = xs ∧ pc.indices.map (term n ρ) = idx ∧
    term n ρ pc.head = .const r rlvls ∧ ER (term n ρ pc.field) = ER f ∧
    (pre.map fun v => ER (term n ρ v)) = pvars.map ER

/-- A restored call is the generator's `ih`, up to annotations, at its renumbering. -/
theorem call_er_ρ (n : Names) {ρ : Nat → Nat} {rlvls : List ConLeche.Level} {pre : List Expr}
    {d₀ : Nat} {pc : PubCall}
    (h : CloseLam Abs (.app (apps (apps pc.head pre) pc.indices) (apps pc.field pc.args))
      pc.args pc.call)
    {pvars : List ConLeche.Expr} {f : ConLeche.Expr} {xs idx : List ConLeche.Expr}
    {r : ConLeche.Name} {binder : ConLeche.Expr → ConLeche.Expr}
    (hb : ∀ v, binder v = v.fvarTypeD) (al : CallAlignρ n ρ rlvls d₀ pre pc pvars f xs idx r) :
    ER (term n ρ pc.call) =
      ER (ConLeche.closeLams (xs.map binder) d₀
        (ConLeche.Expr.mkAppN (.const r rlvls) (pvars ++ idx ++ [ConLeche.Expr.mkAppN f xs]))) := by
  obtain ⟨hpos, hargs, hidx, hhead, hfield, hpre⟩ := al
  have hbody : ER (term n ρ (.app (apps (apps pc.head pre) pc.indices) (apps pc.field pc.args))) =
      ER (ConLeche.Expr.mkAppN (.const r rlvls) (pvars ++ idx ++ [ConLeche.Expr.mkAppN f xs])) := by
    show ER (ConLeche.Expr.app (term n ρ (apps (apps pc.head pre) pc.indices))
      (term n ρ (apps pc.field pc.args))) = _
    rw [term_apps, term_apps, term_apps, mkAppN_append]
    have e1 : ConLeche.Expr.app (ConLeche.Expr.mkAppN (term n ρ pc.head)
        (List.map (term n ρ) pre ++ List.map (term n ρ) pc.indices))
        (ConLeche.Expr.mkAppN (term n ρ pc.field) (List.map (term n ρ) pc.args)) =
        ConLeche.Expr.mkAppN (term n ρ pc.head) (List.map (term n ρ) pre ++
          List.map (term n ρ) pc.indices ++
          [ConLeche.Expr.mkAppN (term n ρ pc.field) (List.map (term n ρ) pc.args)]) := by
      rw [List.append_assoc, ← mkAppN_append, ← mkAppN_append, ← mkAppN_append]; rfl
    rw [e1, er_mkAppN, er_mkAppN, hhead]
    congr 1
    simp only [List.map_append, List.map_cons, List.map_nil, er_mkAppN]
    rw [← hpre, ← hargs, ← hidx, hfield]
    simp [List.map_map, Function.comp_def]
  rw [closeLams_of_closeLam_ρ n ρ h hpos, er_closeLams, er_closeLams]
  have hd : (pc.args.map fun v => (term n ρ v).fvarTypeD) = xs.map binder := by
    rw [← hargs, List.map_map]
    simp [hb]
  rw [hd, hbody]

/-- **Alignment of the restored prefix, fields and minor with the generator's**, at the outer
renumbering. -/
def OuterAlignρ (n : Names) (ρ : Nat → Nat) (g : ConLeche.ClassGen) (pre fields : List Expr)
    (minor : Expr) (s : Nat) (fvs : List ConLeche.Expr) : Prop :=
  ((pre ++ fields).map fun v => ER (term n ρ v).fvarTypeD) = (g.pre ++ fvs.map g.binder).map ER ∧
  ER (term n ρ minor) = ER (g.slotVar s) ∧
  (fields.map fun v => ER (term n ρ v)) = fvs.map ER ∧
  (pre.map fun v => ER (term n ρ v)) = (ConLeche.Model.genPvars g).map ER

/-- **The restored constructor equation against `classGenRule`, up to annotation erasure, at
raw ordered depths.** The outer locals are renumbered by `ρ`, each call's telescope by its own
`ρ_c` (calls reopen the same fresh depths independently). -/
theorem generatedRule_er_ρ (n : Names) (ρ : Nat → Nat) {g : ConLeche.ClassGen}
    {recOf : Nat → Option ConLeche.Name} {rlvls : List ConLeche.Level} {c : Nat}
    {x : ConLeche.ClassCtor} {gen : ConLeche.Expr}
    (hgen : ConLeche.classGenRule g recOf rlvls c x = some gen)
    {pre fields : List Expr} {minor : Expr} {pcs : List PubCall} {R : Expr}
    (hR : CloseLam Abs (apps (apps minor fields) (pcs.map PubCall.call)) (pre ++ fields) R)
    (hpos : Renumbers ρ 0 (pre ++ fields))
    (hpcs : ∀ pc ∈ pcs, CloseLam Abs
      (.app (apps (apps pc.head pre) pc.indices) (apps pc.field pc.args)) pc.args pc.call)
    (hlen : pcs.length = x.recs.length)
    (outer : ∀ s fvs res ws, ConLeche.Model.genSlotOf g c x.cv.name = some s →
      ConLeche.openPisAtFvars x.nF x.tyD g.pre.length = some (fvs, res) →
      ConLeche.targetPiDomsWith fvs x.tyN = some ws → OuterAlignρ n ρ g pre fields minor s fvs)
    (calls : ∀ fvs res ws (l : Nat) q pc xs idx r,
      ConLeche.openPisAtFvars x.nF x.tyD g.pre.length = some (fvs, res) →
      ConLeche.targetPiDomsWith fvs x.tyN = some ws → x.recs[l]? = some q → pcs[l]? = some pc →
      g.ihParts q.2.1 q.2.2 (ws.getD q.1 default) (g.pre.length + x.nF) = some (xs, idx) →
      recOf q.2.1 = some r → ∃ ρc, (∀ d, usesLocal d pc.call = true → ρ d = ρc d) ∧
        CallAlignρ n ρc rlvls (g.pre.length + x.nF) pre pc
          (ConLeche.Model.genPvars g) (fvs.getD q.1 default) xs idx r) :
    ER (term n ρ R) = ER gen := by
  obtain ⟨s, fvs, res, ws, ihs, hs, -, hop, hws, rfl, hihlen, hihs⟩ :=
    ConLeche.Model.classGenRule_spec hgen
  obtain ⟨hdoms, hminor, hfields, hpre⟩ := outer s fvs res ws hs hop hws
  have hcalls : ((pcs.map PubCall.call).map fun e => ER (term n ρ e)) = ihs.map ER := by
    apply List.ext_getElem?
    intro l
    by_cases hl : l < pcs.length
    · have hq : l < x.recs.length := hlen ▸ hl
      obtain ⟨xs, idx, r, ih, hih, hparts, hr, hform⟩ :=
        hihs l (x.recs[l]) (List.getElem?_eq_getElem hq)
      have hpc : pcs[l]? = some pcs[l] := List.getElem?_eq_getElem hl
      obtain ⟨ρc, hag, al⟩ := calls fvs res ws l _ pcs[l] xs idx r hop hws
        (List.getElem?_eq_getElem hq) hpc hparts hr
      have hc := call_er_ρ n (binder := g.binder) (hpcs _ (List.getElem_mem hl)) (fun _ => rfl) al
      have hcρ : ER (term n ρ pcs[l].call) = ER (term n ρc pcs[l].call) := by
        exact er_term_congr n ρ ρc _ hag
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_map, hpc, hih]
      simp only [Option.map_some, Option.some.injEq]
      rw [hcρ, hc, hform]
    · have hl' : ¬ l < ihs.length := by rw [hihlen, ← hlen]; exact hl
      rw [List.getElem?_eq_none (by simpa using hl), List.getElem?_eq_none (by simpa using hl')]
  rw [closeLams_of_closeLam_ρ n ρ hR hpos, er_closeLams, er_closeLams]
  simp only [List.map_map, Function.comp_def] at hdoms ⊢
  rw [hdoms]
  congr 1
  rw [term_apps, term_apps, mkAppN_append, er_mkAppN, er_mkAppN, hminor]
  congr 1
  simp only [List.map_append, List.map_map, Function.comp_def] at hfields hcalls ⊢
  rw [hfields, hcalls]

/-- **The closed restored rule is `classGenRule`'s rule**, at any renumbering (the closed rule's
translation does not depend on it). -/
theorem generatedRule_eq_ρ (n : Names) (ρ : Nat → Nat) {g : ConLeche.ClassGen}
    {recOf : Nat → Option ConLeche.Name} {rlvls : List ConLeche.Level} {c : Nat}
    {x : ConLeche.ClassCtor} {gen : ConLeche.Expr}
    (hgen : ConLeche.classGenRule g recOf rlvls c x = some gen)
    {pre fields : List Expr} {minor : Expr} {pcs : List PubCall} {R : Expr}
    (hR : CloseLam Abs (apps (apps minor fields) (pcs.map PubCall.call)) (pre ++ fields) R)
    (hpos : Renumbers ρ 0 (pre ++ fields))
    (hpcs : ∀ pc ∈ pcs, CloseLam Abs
      (.app (apps (apps pc.head pre) pc.indices) (apps pc.field pc.args)) pc.args pc.call)
    (hlen : pcs.length = x.recs.length)
    (outer : ∀ s fvs res ws, ConLeche.Model.genSlotOf g c x.cv.name = some s →
      ConLeche.openPisAtFvars x.nF x.tyD g.pre.length = some (fvs, res) →
      ConLeche.targetPiDomsWith fvs x.tyN = some ws → OuterAlignρ n ρ g pre fields minor s fvs)
    (calls : ∀ fvs res ws (l : Nat) q pc xs idx r,
      ConLeche.openPisAtFvars x.nF x.tyD g.pre.length = some (fvs, res) →
      ConLeche.targetPiDomsWith fvs x.tyN = some ws → x.recs[l]? = some q → pcs[l]? = some pc →
      g.ihParts q.2.1 q.2.2 (ws.getD q.1 default) (g.pre.length + x.nF) = some (xs, idx) →
      recOf q.2.1 = some r → ∃ ρc, (∀ d, usesLocal d pc.call = true → ρ d = ρc d) ∧
        CallAlignρ n ρc rlvls (g.pre.length + x.nF) pre pc
          (ConLeche.Model.genPvars g) (fvs.getD q.1 default) xs idx r)
    (closedR : R.fvb = 0) (closedGen : gen.hasFvar = false) :
    term n id R = gen := by
  have h := generatedRule_er_ρ n ρ hgen hR hpos hpcs hlen outer calls
  rw [er_of_closed _ (hasFvar_term n ρ R closedR), er_of_closed _ closedGen] at h
  rw [term_eq_of_fvb_zero n id ρ R closedR]
  exact h

end VLean.Families.NestedRestoreClosures
