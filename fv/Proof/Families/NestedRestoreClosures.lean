import Proof.Families.NestedGeneratedRule
import Proof.Families.Binders
import Spec.Rules.Families.Nested
import Proof.Families.RuleBinders
import Proof.Families.Close
import Proof.Families.NestedCompilerHeads
import Proof.Families.NestedCompiledCopies
import ConLeche.Verify.Abstract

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
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested VLean.CoreSoundness
  VLean.Families.NestedGeneratedRule
open VLean.TermAdmission (OrderedBinders localDepth OpensLambdas)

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

/-! ## Inverting `Restore` -/

theorem spine_head_eq {e h : Expr} {args : List Expr} (sp : Spine e h args) (hne : ∀ f a, e ≠ .app f a) :
    e = h ∧ args = [] := by
  cases sp with
  | spine_head _ _ => exact ⟨rfl, rfl⟩
  | spine_app f a _ _ _ => exact absurd rfl (hne f a)

theorem spine_unique {e h₁ : Expr} {a₁ : List Expr} (s₁ : Spine e h₁ a₁) :
    ∀ {h₂ : Expr} {a₂ : List Expr}, Spine e h₂ a₂ → h₁ = h₂ ∧ a₁ = a₂ := by
  induction s₁ with
  | spine_head e hn =>
    intro h₂ a₂ s₂
    cases s₂ with
    | spine_head _ _ => exact ⟨rfl, rfl⟩
    | spine_app f a _ _ _ => exact absurd rfl (hn f a)
  | spine_app f a h args fn ih =>
    intro h₂ a₂ s₂
    cases s₂ with
    | spine_head _ hn => exact absurd rfl (hn f a)
    | spine_app _ _ _ args' fn' =>
      obtain ⟨rfl, rfl⟩ := ih fn'
      exact ⟨rfl, rfl⟩

theorem occurs_app_inv' {a b : Expr} {bl : List Expr} {x : Bool} (h : Occurs (.app a b) bl x) :
    ∃ l r, Occurs a bl l ∧ Occurs b bl r ∧ x = (l || r) := by
  cases h with
  | occurs_leaf _ _ leaf => simp [occurrenceLeaf] at leaf
  | occurs_app _ _ _ l r first second => exact ⟨l, r, first, second, rfl⟩

theorem occurs_app_inv {a b : Expr} {bl : List Expr} (h : Occurs (.app a b) bl false) :
    Occurs a bl false ∧ Occurs b bl false := by
  obtain ⟨l, r, hl, hr, he⟩ := occurs_app_inv' h
  cases l <;> cases r
  · exact ⟨hl, hr⟩
  all_goals exact absurd he (by decide)

theorem occurs_lam_inv' {a b : Expr} {bl : List Expr} {x : Bool} (h : Occurs (.lam a b) bl x) :
    ∃ l r, Occurs a bl l ∧ Occurs b bl r ∧ x = (l || r) := by
  cases h with
  | occurs_leaf _ _ leaf => simp [occurrenceLeaf] at leaf
  | occurs_lam _ _ _ l r first second => exact ⟨l, r, first, second, rfl⟩

theorem occurs_lam_inv {a b : Expr} {bl : List Expr} (h : Occurs (.lam a b) bl false) :
    Occurs a bl false ∧ Occurs b bl false := by
  obtain ⟨l, r, hl, hr, he⟩ := occurs_lam_inv' h
  cases l <;> cases r
  · exact ⟨hl, hr⟩
  all_goals exact absurd he (by decide)

/-- **A restored `λ` is a `λ` of restored parts.** -/
theorem restore_lam_inv {r : Restoration} {params : List Expr} {a b e' : Expr}
    (h : Restore r params (.lam a b) e') :
    ∃ a' b', e' = .lam a' b' ∧ Restore r params a a' ∧ Restore r params b b' := by
  cases h
  · rename_i absent
    obtain ⟨h1, h2⟩ := occurs_lam_inv absent
    exact ⟨a, b, rfl, .plain a h1, .plain b h2⟩
  · exact absurd (spine_head_eq ‹Spine _ _ _› (by intro f x; simp)).1 (by simp)
  · exact absurd (spine_head_eq ‹Spine _ _ _› (by intro f x; simp)).1 (by simp)
  · rename_i a' b' left right
    exact ⟨a', b', rfl, left, right⟩

/-- **A restored bound variable is itself.** -/
theorem restore_bvar_inv {r : Restoration} {params : List Expr} {i : Nat} {e' : Expr}
    (h : Restore r params (.bvar i) e') : e' = .bvar i := by
  cases h
  · rfl
  · exact absurd (spine_head_eq ‹Spine _ _ _› (by intro f x; simp)).1 (by simp)
  · exact absurd (spine_head_eq ‹Spine _ _ _› (by intro f x; simp)).1 (by simp)

theorem mem_auxSlots_former {r : Restoration} {a : Auxiliary} (h : a ∈ r.auxiliaries) :
    a.shadow.former.index ∈ r.auxSlots :=
  List.mem_flatMap.mpr ⟨a, h, List.mem_cons_self⟩

theorem mem_auxSlots_ctor {r : Restoration} {a : Auxiliary} {j : Nat} {k : Constructor}
    (h : a ∈ r.auxiliaries) (hk : a.shadow.ctors[j]? = some k) : k.index ∈ r.auxSlots :=
  List.mem_flatMap.mpr ⟨a, h, List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨k, List.mem_of_getElem? hk, rfl⟩)⟩

/-- **A restored application with an ordinary head is an application of restored parts.** -/
theorem restore_app_inv {r : Restoration} {params : List Expr} {a b e' head : Expr}
    {args : List Expr} (h : Restore r params (.app a b) e') (sp : Spine (.app a b) head args)
    (ord : ∀ i us, head = .const i us → i ∉ r.auxSlots) :
    ∃ a' b', e' = .app a' b' ∧ Restore r params a a' ∧ Restore r params b b' := by
  cases h
  · rename_i absent
    obtain ⟨h1, h2⟩ := occurs_app_inv absent
    exact ⟨a, b, rfl, .plain a h1, .plain b h2⟩
  · rename_i rebuilt aux us rest member inst spine
    obtain ⟨rfl, -⟩ := spine_unique sp spine
    exact absurd (mem_auxSlots_former member) (ord _ _ rfl)
  · rename_i rebuilt aux j k old us oldLevels oldParams rest member shadowAt sourceAt inst sourceSp
      spine
    obtain ⟨rfl, -⟩ := spine_unique sp spine
    exact absurd (mem_auxSlots_ctor member shadowAt) (ord _ _ rfl)
  · exact ⟨_, _, rfl, ‹Restore r params a _›, ‹Restore r params b _›⟩

theorem indMember_notin {slot : Nat} {block : List Expr} {b : Bool} (h : IndMember slot block b) :
    b = false → ∀ i us, Expr.const i us ∈ block → i ≠ slot := by
  induction h with
  | ind_member_nil => intro _ i us hm; simp at hm
  | ind_member_snoc entry us p b prev ih =>
    intro hb i us' hm
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hb
    rcases List.mem_append.mp hm with hm | hm
    · exact ih hb.2 i us' hm
    · have := (Expr.const.inj (List.mem_singleton.mp hm)).1
      subst this
      exact fun e => hb.1 e.symm

theorem occurs_const_inv {slot : Nat} {us : List Level} {bl : List Expr} {x : Bool}
    (h : Occurs (.const slot us) bl x) : IndMember slot bl x := by
  cases h with
  | occurs_leaf _ _ leaf => simp [occurrenceLeaf] at leaf
  | occurs_const _ _ _ _ member => exact member

/-- **A restored aliased constant is its alias.** -/
theorem restore_const_inv {r : Restoration} {params : List Expr} {i : Nat} {us : List Level}
    {e' : Expr} (h : Restore r params (.const i us) e') (hi : i ∉ r.auxSlots)
    (hkey : i ∈ r.aliases.map Prod.fst) : ∃ j, (i, j) ∈ r.aliases ∧ e' = .const j us := by
  cases h
  · rename_i absent
    have hmem : Expr.const i [] ∈ r.heads := by
      simp only [Restoration.heads, List.mem_map, List.mem_append]
      exact ⟨i, Or.inl (List.mem_map.mp hkey), rfl⟩
    exact absurd rfl (indMember_notin (occurs_const_inv absent) rfl i [] hmem)
  · rename_i j pair
    exact ⟨j, pair, rfl⟩
  · rename_i rebuilt aux us' rest member inst spine
    obtain ⟨he, -⟩ := spine_head_eq spine (by intro f x; simp)
    obtain ⟨rfl, -⟩ := Expr.const.inj he
    exact absurd (mem_auxSlots_former member) hi
  · rename_i rebuilt aux j k old us' oldLevels oldParams rest member shadowAt sourceAt inst
      sourceSp spine
    obtain ⟨he, -⟩ := spine_head_eq spine (by intro f x; simp)
    obtain ⟨rfl, -⟩ := Expr.const.inj he
    exact absurd (mem_auxSlots_ctor member shadowAt) hi

/-- Pointwise restoration of two argument lists. -/
inductive RestoreAll (r : Restoration) (params : List Expr) : List Expr → List Expr → Prop
  | nil : RestoreAll r params [] []
  | cons {a a' : Expr} {as as' : List Expr} (h : Restore r params a a')
      (t : RestoreAll r params as as') : RestoreAll r params (a :: as) (a' :: as')

theorem RestoreAll.snoc {r : Restoration} {params : List Expr} {as as' : List Expr}
    (h : RestoreAll r params as as') {a a' : Expr} (ha : Restore r params a a') :
    RestoreAll r params (as ++ [a]) (as' ++ [a']) := by
  induction h with
  | nil => exact .cons ha .nil
  | cons h _ ih => exact .cons h ih

theorem RestoreAll.length_eq {r : Restoration} {params : List Expr} {as as' : List Expr}
    (h : RestoreAll r params as as') : as.length = as'.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- **A restored spine with an ordinary head is the spine of the restored head and arguments.** -/
theorem restore_spine {r : Restoration} {params : List Expr} {e h : Expr} {args : List Expr}
    (sp : Spine e h args) (ord : ∀ i us, h = .const i us → i ∉ r.auxSlots) :
    ∀ {e' : Expr}, Restore r params e e' →
      ∃ (h' : Expr) (args' : List Expr), e' = apps h' args' ∧ Restore r params h h' ∧
        RestoreAll r params args args' := by
  induction sp with
  | spine_head e hn => intro e' hr; exact ⟨e', [], rfl, hr, .nil⟩
  | spine_app f a h args fn ih =>
    intro e' hr
    obtain ⟨f', a', rfl, hf, ha⟩ := restore_app_inv hr (.spine_app f a h args fn) ord
    obtain ⟨h', args', rfl, hh, hargs⟩ := ih ord hf
    exact ⟨h', args' ++ [a'], by simp [apps, List.foldl_append], hh, hargs.snoc ha⟩

theorem RestoreAll.append_inv {r : Restoration} {params : List Expr} :
    ∀ {xs ys zs : List Expr}, RestoreAll r params (xs ++ ys) zs →
      ∃ xs' ys', zs = xs' ++ ys' ∧ RestoreAll r params xs xs' ∧ RestoreAll r params ys ys'
  | [], ys, zs, h => ⟨[], zs, rfl, .nil, h⟩
  | x :: xs, ys, _, .cons (a' := a') (as' := as') hx t => by
    obtain ⟨xs', ys', rfl, h1, h2⟩ := RestoreAll.append_inv (xs := xs) t
    exact ⟨a' :: xs', ys', rfl, .cons hx h1, h2⟩

theorem spine_apps_const (c : Nat) (us : List Level) :
    ∀ (L : List Expr), Spine (apps (.const c us) L) (.const c us) L := by
  have key : ∀ L : List Expr, Spine (apps (.const c us) L.reverse) (.const c us) L.reverse := by
    intro L
    induction L with
    | nil => exact .spine_head _ (by intro f a; simp [apps])
    | cons x L ih =>
      have := Spine.spine_app (apps (.const c us) L.reverse) x (.const c us) L.reverse ih
      simpa [apps, List.foldl_append] using this
  intro L
  simpa using key L.reverse

/-- `λ`-telescopes over a body. -/
def lamsOf (ds : List Expr) (b : Expr) : Expr := ds.foldr .lam b

theorem restore_lams_inv {r : Restoration} {params : List Expr} :
    ∀ (ds : List Expr) {b e' : Expr}, Restore r params (lamsOf ds b) e' →
      ∃ ds' b', e' = lamsOf ds' b' ∧ RestoreAll r params ds ds' ∧ Restore r params b b'
  | [], b, e', h => ⟨[], e', rfl, .nil, h⟩
  | d :: ds, b, e', h => by
    obtain ⟨d', rest', rfl, hd, hrest⟩ := restore_lam_inv (a := d) (b := lamsOf ds b) h
    obtain ⟨ds', b', rfl, hds, hb⟩ := restore_lams_inv ds hrest
    exact ⟨d' :: ds', b', rfl, .cons hd hds, hb⟩

/-- **A restored recursive call keeps its form.** The shadow call
`λ ds, rec_shadow prefix indices (x args)`, with the shadow recursor an alias key and no
auxiliary slot, restores to `λ ds', rec_public prefix' indices' X'`, the callee its alias and the
domains, prefix, indices and field application restored pointwise. -/
theorem restore_call {r : Restoration} {params : List Expr} {rec : Nat} {us : List Level}
    {pre indices : List Expr} {X : Expr} {ds : List Expr} {call' : Expr}
    (h : Restore r params
      (lamsOf ds (.app (apps (apps (.const rec us) pre) indices) X)) call')
    (hi : rec ∉ r.auxSlots) (hkey : rec ∈ r.aliases.map Prod.fst) :
    ∃ ds' j pre' indices' X', (rec, j) ∈ r.aliases ∧
      call' = lamsOf ds' (.app (apps (apps (.const j us) pre') indices') X') ∧
      RestoreAll r params ds ds' ∧ RestoreAll r params pre pre' ∧
      RestoreAll r params indices indices' ∧ Restore r params X X' := by
  obtain ⟨ds', b', rfl, hds, hb⟩ := restore_lams_inv ds h
  have e1 : Expr.app (apps (apps (.const rec us) pre) indices) X =
      apps (.const rec us) (pre ++ indices ++ [X]) := by simp [apps, List.foldl_append]
  rw [e1] at hb
  obtain ⟨h', args', rfl, hh, hargs⟩ := restore_spine (spine_apps_const rec us _)
    (fun i us' he => by obtain ⟨rfl, -⟩ := Expr.const.inj he; exact hi) hb
  obtain ⟨j, hj, rfl⟩ := restore_const_inv hh hi hkey
  obtain ⟨xs', X'l, rfl, hxs, hX⟩ := hargs.append_inv
  obtain ⟨pre', idx', rfl, hpre, hidx⟩ := hxs.append_inv
  cases hX with
  | cons hX1 t =>
    cases t
    refine ⟨ds', j, pre', idx', _, hj, ?_, hds, hpre, hidx, hX1⟩
    simp [apps, List.foldl_append]

theorem spine_apps_bvar (m : Nat) :
    ∀ (L : List Expr), Spine (apps (.bvar m) L) (.bvar m) L := by
  have key : ∀ L : List Expr, Spine (apps (.bvar m) L.reverse) (.bvar m) L.reverse := by
    intro L
    induction L with
    | nil => exact .spine_head _ (by intro f a; simp [apps])
    | cons x L ih =>
      have := Spine.spine_app (apps (.bvar m) L.reverse) x (.bvar m) L.reverse ih
      simpa [apps, List.foldl_append] using this
  intro L
  simpa using key L.reverse

theorem RestoreAll.of_bvars {r : Restoration} {params : List Expr} :
    ∀ {xs ys : List Expr}, RestoreAll r params xs ys → (∀ x ∈ xs, ∃ i, x = .bvar i) → ys = xs
  | _, _, .nil, _ => rfl
  | _, _, .cons h t, hb => by
    obtain ⟨i, rfl⟩ := hb _ List.mem_cons_self
    rw [restore_bvar_inv h, RestoreAll.of_bvars t (fun x hx => hb x (List.mem_cons_of_mem _ hx))]

/-- **The restored equation body**: the minor and the fields are bound variables, so they stay;
only the recursive calls are restored. -/
theorem restore_body {r : Restoration} {params : List Expr} {m : Nat} {fields calls : List Expr}
    {e' : Expr} (hf : ∀ x ∈ fields, ∃ i, x = .bvar i)
    (h : Restore r params (apps (apps (.bvar m) fields) calls) e') :
    ∃ calls', e' = apps (apps (.bvar m) fields) calls' ∧ RestoreAll r params calls calls' := by
  have e1 : apps (apps (.bvar m) fields) calls = apps (.bvar m) (fields ++ calls) := by
    simp [apps, List.foldl_append]
  rw [e1] at h
  obtain ⟨h', args', rfl, hh, hargs⟩ := restore_spine (spine_apps_bvar m _)
    (fun i us he => by cases he) h
  rw [restore_bvar_inv hh]
  obtain ⟨fs', cs', rfl, hfs, hcs⟩ := hargs.append_inv
  rw [RestoreAll.of_bvars hfs hf]
  exact ⟨cs', by simp [apps, List.foldl_append], hcs⟩

/-! ## Opened lambdas are `closeLams` -/

theorem abstract1_instantiate1_fresh {d : Nat} {A : ConLeche.Expr} :
    ∀ (e : ConLeche.Expr) (k : Nat), e.looseBVarsBounded (k + 1) = true → e.fvarsBelow d →
      (e.instantiate1 (.fvar d A) k).abstract1 d k = e := by
  intro e
  induction e with
  | bvar i =>
    intro k hb _
    simp only [ConLeche.Expr.looseBVarsBounded, decide_eq_true_eq] at hb
    by_cases h1 : i = k
    · subst h1; simp [ConLeche.Expr.instantiate1, ConLeche.Expr.abstract1]
    · have h2 : ¬ i > k := by omega
      simp [ConLeche.Expr.instantiate1, ConLeche.Expr.abstract1, h1, h2]
  | fvar j t _ =>
    intro k _ hf
    simp only [ConLeche.Expr.fvarsBelow] at hf
    simp [ConLeche.Expr.instantiate1, ConLeche.Expr.abstract1, show j ≠ d by omega]
  | sort u => intro k _ _; rfl
  | const m us => intro k _ _; rfl
  | lit l => intro k _ _; rfl
  | app f a ihf iha =>
    intro k hb hf
    simp only [ConLeche.Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [ConLeche.Expr.fvarsBelow] at hf
    simp only [ConLeche.Expr.instantiate1, ConLeche.Expr.abstract1, ihf k hb.1 hf.1,
      iha k hb.2 hf.2]
  | lam t b iht ihb =>
    intro k hb hf
    simp only [ConLeche.Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [ConLeche.Expr.fvarsBelow] at hf
    simp only [ConLeche.Expr.instantiate1, ConLeche.Expr.abstract1, iht k hb.1 hf.1,
      ihb (k + 1) hb.2 hf.2]
  | forallE t b iht ihb =>
    intro k hb hf
    simp only [ConLeche.Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [ConLeche.Expr.fvarsBelow] at hf
    simp only [ConLeche.Expr.instantiate1, ConLeche.Expr.abstract1, iht k hb.1 hf.1,
      ihb (k + 1) hb.2 hf.2]
  | letE t v b iht ihv ihb =>
    intro k hb hf
    simp only [ConLeche.Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [ConLeche.Expr.fvarsBelow] at hf
    simp only [ConLeche.Expr.instantiate1, ConLeche.Expr.abstract1, iht k hb.1.1 hf.1,
      ihv k hb.1.2 hf.2.1, ihb (k + 1) hb.2 hf.2.2]
  | proj sn i e ih =>
    intro k hb hf
    simp only [ConLeche.Expr.looseBVarsBounded] at hb
    simp only [ConLeche.Expr.fvarsBelow] at hf
    simp only [ConLeche.Expr.instantiate1, ConLeche.Expr.abstract1, ih k hb hf]

/-- **Opened `λ`s over canonical locals are `closeLams`**: the converse of
`closeLams_of_closeLam_ρ`, at the `ConLeche` level. A term whose `λ`s open at fresh locals
`fvar (i+k) A_k` (the `OpensLambdas` of the raw certificate's `openRuleBinders`), with its free
variables below `i`, is the `closeLams` of the locals' annotations over the opened body. -/
theorem closeLams_of_opens {xs : List ConLeche.Expr} {t u : ConLeche.Expr}
    (h : OpensLambdas xs t u) :
    ∀ {i : Nat}, (∀ (k : Nat) v, xs[k]? = some v → ∃ A, v = .fvar (i + k) A) →
      t.fvarsBelow i → t.looseBVarsBounded 0 = true →
      t = ConLeche.closeLams (xs.map ConLeche.Expr.fvarTypeD) i u := by
  induction h with
  | nil e => intro i _ _ _; rfl
  | @cons xs B z A d tail ih =>
    intro i hcons hbelow hloose
    obtain ⟨A', hA'⟩ := hcons 0 (.fvar d A) (by simp)
    have hd : d = i := by simpa using (ConLeche.Expr.fvar.inj hA').1
    subst hd
    simp only [ConLeche.Expr.fvarsBelow] at hbelow
    simp only [ConLeche.Expr.looseBVarsBounded, Bool.and_eq_true] at hloose
    have hBb : B.looseBVarsBounded 1 = true := hloose.2
    have hcons' : ∀ (k : Nat) v, xs[k]? = some v → ∃ A, v = .fvar (d + 1 + k) A := fun k v hk => by
      obtain ⟨A2, hA2⟩ := hcons (k + 1) v (by simpa using hk)
      exact ⟨A2, by rw [hA2, show d + 1 + k = d + (k + 1) by omega]⟩
    have hb1 : (B.instantiate1 (.fvar d A) 0).fvarsBelow (d + 1) :=
      ConLeche.Expr.fvarsBelow_instantiate1_gen (a := .fvar d A) (by simp [ConLeche.Expr.fvarsBelow]) 0
        (ConLeche.Expr.fvarsBelow_mono (Nat.le_succ d) hbelow.2)
    have hl1 : (B.instantiate1 (.fvar d A) 0).looseBVarsBounded 0 = true :=
      ConLeche.looseBVarsBounded_instantiate1 B 0 hBb
    have e1 := ih hcons' hb1 hl1
    simp only [List.map_cons, ConLeche.closeLams, ConLeche.Expr.fvarTypeD]
    rw [← e1, abstract1_instantiate1_fresh B 0 hBb hbelow.2]

/-! ## The restored rule body -/

/-- A shadow call and its restoration: the call keeps its form, the callee is the alias of the
shadow recursor, the domains, prefix, indices and field application are restored. -/
def RestoredCall (r : Restoration) (params : List Expr) (c c' : Expr) : Prop :=
  ∃ (rec j : Nat) (us : List Level) (dsl dsl' pre pre' idx idx' : List Expr) (X X' : Expr),
    c = lamsOf dsl (.app (apps (apps (.const rec us) pre) idx) X) ∧ (rec, j) ∈ r.aliases ∧
    c' = lamsOf dsl' (.app (apps (apps (.const j us) pre') idx') X') ∧
    RestoreAll r params dsl dsl' ∧ RestoreAll r params pre pre' ∧ RestoreAll r params idx idx' ∧
    Restore r params X X'

/-- A shadow call of the expected form: its recursor is an alias key and no auxiliary slot. -/
def CallShape (r : Restoration) (c : Expr) : Prop :=
  ∃ (rec : Nat) (us : List Level) (dsl pre idx : List Expr) (X : Expr),
    c = lamsOf dsl (.app (apps (apps (.const rec us) pre) idx) X) ∧ rec ∉ r.auxSlots ∧
      rec ∈ r.aliases.map Prod.fst

inductive CallsRestored (r : Restoration) (params : List Expr) : List Expr → List Expr → Prop
  | nil : CallsRestored r params [] []
  | cons {c c' : Expr} {cs cs' : List Expr} (h : RestoredCall r params c c')
      (t : CallsRestored r params cs cs') : CallsRestored r params (c :: cs) (c' :: cs')

theorem CallsRestored.length_eq {r : Restoration} {params : List Expr} {cs cs' : List Expr}
    (h : CallsRestored r params cs cs') : cs.length = cs'.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem callsRestored_of_all {r : Restoration} {params : List Expr} :
    ∀ {cs cs' : List Expr}, RestoreAll r params cs cs' → (∀ c ∈ cs, CallShape r c) →
      CallsRestored r params cs cs'
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, hs => by
    obtain ⟨rec, us, dsl, pre, idx, X, rfl, hi, hk⟩ := hs _ List.mem_cons_self
    obtain ⟨dsl', j, pre', idx', X', hj, rfl, h1, h2, h3, h4⟩ := restore_call h hi hk
    exact .cons ⟨rec, j, us, dsl, dsl', pre, pre', idx, idx', X, X', rfl, hj, rfl, h1, h2, h3, h4⟩
      (callsRestored_of_all t (fun c hc => hs c (List.mem_cons_of_mem _ hc)))

/-- **The restored rule body, structurally.** The shadow rule body is a `λ`-telescope over the
minor variable applied to bound field variables and the recursive calls. Its restoration is a
`λ`-telescope of restored domains over the same minor and fields, with each call restored in
form (`RestoredCall`: callee its alias; domains, prefix, indices and field application
restored). -/
theorem restore_rule_body {r : Restoration} {params : List Expr} {ds : List Expr} {m : Nat}
    {fields calls : List Expr} {body' : Expr} (hf : ∀ x ∈ fields, ∃ i, x = .bvar i)
    (hc : ∀ c ∈ calls, CallShape r c)
    (h : Restore r params (lamsOf ds (apps (apps (.bvar m) fields) calls)) body') :
    ∃ ds' calls', body' = lamsOf ds' (apps (apps (.bvar m) fields) calls') ∧
      RestoreAll r params ds ds' ∧ CallsRestored r params calls calls' := by
  obtain ⟨ds', b', rfl, hds, hb⟩ := restore_lams_inv ds h
  obtain ⟨calls', rfl, hcalls⟩ := restore_body hf hb
  exact ⟨ds', calls', rfl, hds, callsRestored_of_all hcalls hc⟩

/-! ## Splitting a `λ`-closure -/

theorem closeLam_src_lbr {e out : Expr} {xs : List Expr} (h : CloseLam Abs e xs out) :
    e.lbr = 0 := by
  cases h with
  | close_lam_nil _ closed => exact closed
  | close_lam_snoc _ _ _ _ _ _ _ _ _ src _ => exact src

theorem closeLam_dst_lbr {e out : Expr} {xs : List Expr} (h : CloseLam Abs e xs out) :
    out.lbr = 0 := by
  cases h with
  | close_lam_nil _ closed => exact closed
  | close_lam_snoc _ _ _ _ _ _ _ _ _ _ dst => exact dst

/-- **A closure over `xs ++ ys` closes over `ys` first, then over `xs`.** -/
theorem closeLam_append_split {e out : Expr} :
    ∀ (L xs : List Expr), CloseLam Abs e (xs ++ L.reverse) out →
      ∃ mid, CloseLam Abs e L.reverse mid ∧ CloseLam Abs mid xs out
  | [], xs, h => ⟨e, .close_lam_nil e (closeLam_src_lbr h), by simpa using h⟩
  | x :: L, xs, h => by
    have h' : CloseLam Abs e ((xs ++ L.reverse) ++ [x]) out := by simpa using h
    generalize hz : (xs ++ L.reverse) ++ [x] = zs at h'
    cases h' with
    | close_lam_nil => simp at hz
    | close_lam_snoc _ ty body _ d p bound abstracted prev src dst =>
      obtain ⟨hp, hx⟩ := List.append_inj' hz (by simp)
      simp only [List.cons.injEq, and_true] at hx
      subst hx
      subst hp
      obtain ⟨mid, h1, h2⟩ := closeLam_append_split L xs prev
      exact ⟨mid, by
        simpa using CloseLam.close_lam_snoc e ty body mid d L.reverse bound abstracted h1 src
          (closeLam_src_lbr h2), h2⟩

/-- **The converse**: closures compose. -/
theorem closeLam_append_compose {e mid out : Expr} {xs ys : List Expr}
    (h1 : CloseLam Abs e ys mid) (h2 : CloseLam Abs mid xs out) :
    CloseLam Abs e (xs ++ ys) out := by
  induction h1 generalizing xs with
  | close_lam_nil e closed => simpa using h2
  | close_lam_snoc e ty body mid d p bound abstracted prev src dst ih =>
    have := CloseLam.close_lam_snoc e ty body out d (xs ++ p) bound abstracted (ih h2) src
      (closeLam_dst_lbr h2)
    simpa using this

/-- Splitting at the front: a closure over `xs ++ ys`. -/
theorem closeLam_split {e out : Expr} {xs ys : List Expr} (h : CloseLam Abs e (xs ++ ys) out) :
    ∃ mid, CloseLam Abs e ys mid ∧ CloseLam Abs mid xs out := by
  have := closeLam_append_split ys.reverse xs (by simpa using h)
  simpa using this

/-! ## Reopening a closed template at canonical locals -/

theorem opensLambdas_append {xs ys : List ConLeche.Expr} {a b t : ConLeche.Expr}
    (h : OpensLambdas xs a b) (g : OpensLambdas ys b t) : OpensLambdas (xs ++ ys) a t := by
  induction h with
  | nil => exact g
  | cons _ ih => exact .cons (ih g)

/-- **`openRuleBinders` at any renumbering.** -/
theorem openRuleBinders_ρ {e out : Expr} {xs : List Expr} (h : CloseLam Abs e xs out)
    (n : Names) (ρ : Nat → Nat) :
    OpensLambdas (xs.map (term n ρ)) (term n ρ out) (term n ρ e) := by
  induction h with
  | close_lam_nil e closed => exact .nil _
  | close_lam_snoc e A b out d p _ read _ closed _ ih =>
    rw [List.map_append]
    apply opensLambdas_append ih
    apply OpensLambdas.cons
    change OpensLambdas [] ((term n ρ b).instantiate1 (.fvar (ρ d) (term n ρ A))) (term n ρ e)
    rw [show (term n ρ b).instantiate1 (.fvar (ρ d) (term n ρ A)) = term n ρ e from
      VLean.TermAdmission.reopenAbs n ρ read _ rfl (Nat.le_of_eq closed)]
    exact .nil _

/-- **Opening a term is deterministic in the depths**: the same term opened at lists of the same
length and depths gives the same locals and the same body. -/
theorem opensLambdas_det {t : ConLeche.Expr} :
    ∀ {xs₁ : List ConLeche.Expr} {u₁ : ConLeche.Expr}, OpensLambdas xs₁ t u₁ →
      ∀ {xs₂ : List ConLeche.Expr} {u₂ : ConLeche.Expr}, OpensLambdas xs₂ t u₂ →
        xs₁.length = xs₂.length →
        (∀ (k d₁ d₂ : Nat) (A₁ A₂ : ConLeche.Expr), xs₁[k]? = some (.fvar d₁ A₁) →
          xs₂[k]? = some (.fvar d₂ A₂) → d₁ = d₂) → xs₁ = xs₂ ∧ u₁ = u₂ := by
  intro xs₁ u₁ h₁
  induction h₁ with
  | nil e =>
    intro xs₂ u₂ h₂ hl _
    cases h₂ with
    | nil => exact ⟨rfl, rfl⟩
    | cons _ => simp at hl
  | @cons xs B z A d tail ih =>
    intro xs₂ u₂ h₂ hl hd
    cases h₂ with
    | nil => simp at hl
    | @cons xs' B' z' A' d' tail' =>
      have hdd : d = d' := hd 0 d d' A A (by simp) (by simp)
      subst hdd
      obtain ⟨hx, hu⟩ := ih tail' (by simpa using hl) (fun k d₁ d₂ A₁ A₂ h1 h2 =>
        hd (k + 1) d₁ d₂ A₁ A₂ (by simpa using h1) (by simpa using h2))
      exact ⟨by rw [hx], hu⟩

theorem renumbered_depth (n : Names) {ρ : Nat → Nat} {i₀ : Nat} {xs : List Expr}
    (ord : OrderedBinders xs) (pos : Renumbers ρ i₀ xs) {k d : Nat} {A : ConLeche.Expr}
    (h : (xs.map (term n ρ))[k]? = some (.fvar d A)) : d = i₀ + k := by
  rw [List.getElem?_map] at h
  cases hx : xs[k]? with
  | none => rw [hx] at h; exact absurd h (by simp)
  | some x =>
    rw [hx] at h
    have hmem : x ∈ xs := List.mem_of_getElem? hx
    have hl := ord.locals x hmem
    rw [hl] at hx h
    simp only [Option.map_some, Option.some.injEq, term] at h
    obtain ⟨hd, -⟩ := ConLeche.Expr.fvar.inj h
    rw [← hd]
    exact (pos k _ _ hx).1

/-- **The restored rule's reopened body is the fold rule's reopened body.** Both closures are of
the same closed rule `k` (`k.fvb = 0`), over ordered locals of the same count. At canonical
renumberings of each list to the same depths, the two locals lists coincide (they are
`k`'s own `λ` domains, `opensLambdas_det`) and so do the reopened bodies. -/
theorem rule_reopen_agree (n : Names) {k body mid : Expr} {params P : List Expr}
    (hk0 : k.fvb = 0) (h₁ : CloseLam Abs body params k) (h₂ : CloseLam Abs mid P k)
    (o₁ : OrderedBinders params) (o₂ : OrderedBinders P) (hlen : params.length = P.length)
    (i₀ : Nat) :
    ∃ ρ₁ ρ₂ : Nat → Nat, Renumbers ρ₁ i₀ params ∧ Renumbers ρ₂ i₀ P ∧
      params.map (term n ρ₁) = P.map (term n ρ₂) ∧ term n ρ₁ body = term n ρ₂ mid := by
  obtain ⟨ρ₁, p₁⟩ := exists_renumbering params o₁ i₀
  obtain ⟨ρ₂, p₂⟩ := exists_renumbering P o₂ i₀
  have oa := openRuleBinders_ρ h₁ n ρ₁
  have ob := openRuleBinders_ρ h₂ n ρ₂
  rw [term_eq_of_fvb_zero n ρ₁ ρ₂ k hk0] at oa
  obtain ⟨hx, hu⟩ := opensLambdas_det oa ob (by simp [hlen]) (fun k' d₁ d₂ A₁ A₂ h1 h2 => by
    rw [renumbered_depth n o₁ p₁ h1, renumbered_depth n o₂ p₂ h2])
  exact ⟨ρ₁, ρ₂, p₁, p₂, hx, hu⟩

/-! ## The shadow recursors against the restoration -/

theorem mem_formers_index (b : Block) {m : Member} (h : m ∈ b.members) :
    m.former.index ∈ b.formers.map (·.constant.index) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
  unfold Block.formers
  simp only [List.mem_map]
  exact ⟨_, ⟨(m, i), List.mem_zipIdx_iff_getElem?.mpr (by simpa using hi), rfl⟩, rfl⟩

theorem mem_ctors_index (b : Block) {m : Member} (h : m ∈ b.members) {k : Constructor}
    (hk : k ∈ m.ctors) : k.index ∈ b.constructors.map (·.constant.index) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hk
  unfold Block.constructors
  simp only [List.mem_map, List.mem_flatMap]
  exact ⟨_, ⟨(m, i), List.mem_zipIdx_iff_getElem?.mpr (by simpa using hi),
    (k, j), List.mem_zipIdx_iff_getElem?.mpr (by simpa using hj), rfl⟩, rfl⟩

theorem mem_recursors_index (b : Block) {m : Member} (h : m ∈ b.members) :
    m.recursor.index ∈ b.recursors.map (·.constant.index) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
  unfold Block.recursors
  simp only [List.mem_map]
  exact ⟨_, ⟨(m, i), List.mem_zipIdx_iff_getElem?.mpr (by simpa using hi), rfl⟩, rfl⟩

/-- **A shadow recursor is distinct from every auxiliary shadow former and constructor** (the
hidden indices of the shadow block are distinct). -/
theorem shadow_rec_disjoint {roles ann c p shadow layout aux after}
    (cert : Certificate roles ann c p shadow layout aux after) {s : Member}
    (hs : s ∈ shadow.members) {a : Auxiliary} (ha : a ∈ aux) :
    s.recursor.index ≠ a.shadow.former.index ∧ ∀ k ∈ a.shadow.ctors, s.recursor.index ≠ k.index := by
  have ids := cert.fresh.1
  have hnd : (shadow.entries.map (·.constant.index)).Nodup := by
    have := (List.nodup_append.mp ids).2.1
    rwa [cert.hidden] at this
  unfold Block.entries at hnd
  simp only [List.map_append] at hnd
  have hdisj := (List.nodup_append.mp hnd).2.2
  have hash : a.shadow ∈ shadow.members := by
    rw [cert.shadowMembers]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
  have hr := mem_recursors_index shadow hs
  refine ⟨fun e => ?_, fun k hk e => ?_⟩
  · exact hdisj _ (List.mem_append_left _ (mem_formers_index shadow hash)) _ hr e.symm
  · exact hdisj _ (List.mem_append_right _ (mem_ctors_index shadow hash hk)) _ hr e.symm

/-- **A shadow recursor is no auxiliary slot of the restoration.** -/
theorem shadow_rec_not_auxSlot {roles ann c p shadow layout aux after}
    (cert : Certificate roles ann c p shadow layout aux after) {s : Member}
    (hs : s ∈ shadow.members) : s.recursor.index ∉ (restoration c p shadow aux).auxSlots := by
  intro h
  obtain ⟨a, ha, hmem⟩ := List.mem_flatMap.mp h
  obtain ⟨h1, h2⟩ := shadow_rec_disjoint cert hs ha
  rcases List.mem_cons.mp hmem with e | e
  · exact h1 e
  · obtain ⟨k, hk, ek⟩ := List.mem_map.mp e
    exact h2 k hk ek.symm

theorem recursors_length {roles ann c p shadow layout aux after}
    (cert : Certificate roles ann c p shadow layout aux after) :
    shadow.members.length = p.recursors.length := by
  obtain ⟨seen, hscan, -⟩ := cert.compiled
  have h1 := hscan.length_eq
  rw [cert.original] at h1
  have h2 := congrArg List.length cert.shadowMembers
  simp only [List.length_append, List.length_map] at h2
  simp only [PublicBlock.recursors, List.length_append, List.length_map]
  rw [h2, cert.count.1, ← h1]

/-- **Every shadow member's recursor is aliased by the restoration** to the public recursor at
its position. -/
theorem shadow_rec_alias {roles ann c p shadow layout aux after}
    (cert : Certificate roles ann c p shadow layout aux after) {i : Nat} {s : Member}
    (hs : shadow.members[i]? = some s) :
    ∃ j, (s.recursor.index, j) ∈ (restoration c p shadow aux).aliases := by
  have hi : i < shadow.members.length := (List.getElem?_eq_some_iff.mp hs).1
  have hlen := recursors_length cert
  have hi' : i < p.recursors.length := hlen ▸ hi
  obtain ⟨out, hout⟩ : ∃ out, p.recursors[i]? = some out := ⟨_, List.getElem?_eq_getElem hi'⟩
  refine ⟨out.constant.index, ?_⟩
  unfold restoration
  simp only [List.mem_append]
  refine Or.inr ?_
  rw [List.mem_map]
  refine ⟨(s.recursor, out.constant), ?_, rfl⟩
  have hz : ((shadow.members.map (·.recursor)).zip (p.recursors.map (·.constant)))[i]? =
      some (s.recursor, out.constant) := by
    rw [List.getElem?_zip_eq_some]
    simp [List.getElem?_map, hs, hout]
  exact List.mem_of_getElem? hz

/-- **A shadow recursive call has the shape `restore_call` restores**: its callee is the
recursor head of a shadow member, an alias key that is no auxiliary slot. -/
theorem callShape_of_member {roles ann c p shadow layout aux after}
    (cert : Certificate roles ann c p shadow layout aux after) {t : Nat} {target : Member}
    (ht : shadow.members[t]? = some target) {dsl pre idx : List Expr} {X : Expr} {us : List Level}
    {c' : Expr}
    (hc : c' = lamsOf dsl (.app (apps (apps (.const target.recursor.index us) pre) idx) X)) :
    CallShape (restoration c p shadow aux) c' := by
  obtain ⟨j, hj⟩ := shadow_rec_alias cert ht
  exact ⟨target.recursor.index, us, dsl, pre, idx, X, hc,
    shadow_rec_not_auxSlot cert (List.mem_of_getElem? ht),
    List.mem_map.mpr ⟨_, hj, rfl⟩⟩

/-- **The restored rule's body against the fold's equation body.** From the fold's closure
`CloseLam Abs B (P ++ rest) k` of the shadow rule and the restoration's own closure over its
`params`, the middle term `mid` (the fold's body closed over `rest` only) is reopened at the
canonical renumbering to exactly the restored rule's `body`: both are the same closed rule `k`
opened at the same canonical locals. -/
theorem restoredRule_reopen (n : Names) {B k body : Expr} {P rest params : List Expr}
    (hk0 : k.fvb = 0) (hfold : CloseLam Abs B (P ++ rest) k) (hres : CloseLam Abs body params k)
    (o₁ : OrderedBinders params) (o₂ : OrderedBinders P) (hlen : params.length = P.length)
    (i₀ : Nat) :
    ∃ (mid : Expr) (ρ₁ ρ₂ : Nat → Nat), CloseLam Abs B rest mid ∧ CloseLam Abs mid P k ∧
      Renumbers ρ₁ i₀ params ∧ Renumbers ρ₂ i₀ P ∧ params.map (term n ρ₁) = P.map (term n ρ₂) ∧
      term n ρ₁ body = term n ρ₂ mid := by
  obtain ⟨mid, h₁, h₂⟩ := closeLam_split hfold
  obtain ⟨ρ₁, ρ₂, p₁, p₂, hx, hu⟩ := rule_reopen_agree n hk0 hres h₂ o₁ o₂ hlen i₀
  exact ⟨mid, ρ₁, ρ₂, h₁, h₂, p₁, p₂, hx, hu⟩

/-! ## Absent terms restore to themselves -/

theorem occurs_pi_inv' {a b : Expr} {bl : List Expr} {x : Bool} (h : Occurs (.pi a b) bl x) :
    ∃ l r, Occurs a bl l ∧ Occurs b bl r ∧ x = (l || r) := by
  cases h with
  | occurs_leaf _ _ leaf => simp [occurrenceLeaf] at leaf
  | occurs_pi _ _ _ l r first second => exact ⟨l, r, first, second, rfl⟩

theorem occurs_pi_inv {a b : Expr} {bl : List Expr} (h : Occurs (.pi a b) bl false) :
    Occurs a bl false ∧ Occurs b bl false := by
  obtain ⟨l, r, hl, hr, he⟩ := occurs_pi_inv' h
  cases l <;> cases r
  · exact ⟨hl, hr⟩
  all_goals exact absurd he (by decide)

theorem occurs_let_inv' {a v b : Expr} {bl : List Expr} {x : Bool} (h : Occurs (.letE a v b) bl x) :
    ∃ l r w, Occurs a bl l ∧ Occurs b bl r ∧ Occurs v bl w ∧ x = (l || r || w) := by
  cases h with
  | occurs_leaf _ _ leaf => simp [occurrenceLeaf] at leaf
  | occurs_let _ _ _ _ l r w first second val => exact ⟨l, r, w, first, second, val, rfl⟩

theorem occurs_let_inv {a v b : Expr} {bl : List Expr} (h : Occurs (.letE a v b) bl false) :
    Occurs a bl false ∧ Occurs v bl false ∧ Occurs b bl false := by
  obtain ⟨l, r, w, hl, hr, hw, he⟩ := occurs_let_inv' h
  cases l <;> cases r <;> cases w
  · exact ⟨hl, hw, hr⟩
  all_goals exact absurd he (by decide)

theorem occurs_proj_inv' {c i : Nat} {a : Expr} {bl : List Expr} {x : Bool}
    (h : Occurs (.proj c i a) bl x) : Occurs a bl x := by
  cases h with
  | occurs_leaf _ _ leaf => simp [occurrenceLeaf] at leaf
  | occurs_proj _ _ _ _ _ target => exact target

theorem occurs_spine_head {e h : Expr} {args : List Expr} (sp : Spine e h args) {bl : List Expr}
    (oc : Occurs e bl false) : Occurs h bl false := by
  induction sp with
  | spine_head e _ => exact oc
  | spine_app f a h args fn ih => exact ih (occurs_app_inv oc).1

theorem occurs_head_const_false {bl : List Expr} {i : Nat} {us : List Level}
    (oc : Occurs (.const i us) bl false) (hm : Expr.const i [] ∈ bl) : False :=
  indMember_notin (occurs_const_inv oc) rfl i [] hm rfl

/-- **An absent term restores to itself.** If no head of the restoration occurs in `e`, every
restoration of `e` is `e`: the alias, former and constructor cases need such a head, the other
cases are structural, and free-variable annotations are never read. -/
theorem Restore.identity_of_absent {r : Restoration} {params : List Expr} {e e' : Expr}
    (h : Restore r params e e') (oc : Occurs e r.heads false) : e' = e := by
  induction h with
  | plain e absent => rfl
  | alias i j us pair =>
    exfalso
    refine occurs_head_const_false oc ?_
    simp only [Restoration.heads, List.mem_map, List.mem_append]
    exact ⟨i, Or.inl ⟨(i, j), pair, rfl⟩, rfl⟩
  | former e rebuilt a us rest member spine inst =>
    exfalso
    refine occurs_head_const_false (occurs_spine_head spine oc) ?_
    simp only [Restoration.heads, List.mem_map, List.mem_append]
    exact ⟨_, Or.inr (mem_auxSlots_former member), rfl⟩
  | ctor e rebuilt a j k old us oldLevels oldParams rest member shadowAt sourceAt spine inst
      sourceSp =>
    exfalso
    refine occurs_head_const_false (occurs_spine_head spine oc) ?_
    simp only [Restoration.heads, List.mem_map, List.mem_append]
    exact ⟨_, Or.inr (mem_auxSlots_ctor member shadowAt), rfl⟩
  | app a b a' b' head args spine ordinary left right ihl ihr =>
    obtain ⟨o1, o2⟩ := occurs_app_inv oc
    rw [ihl o1, ihr o2]
  | pi a b a' b' left right ihl ihr =>
    obtain ⟨o1, o2⟩ := occurs_pi_inv oc
    rw [ihl o1, ihr o2]
  | lam a b a' b' left right ihl ihr =>
    obtain ⟨o1, o2⟩ := occurs_lam_inv oc
    rw [ihl o1, ihr o2]
  | letE a v b a' v' b' ty val body ihty ihval ihbody =>
    obtain ⟨o1, o2, o3⟩ := occurs_let_inv oc
    rw [ihty o1, ihval o2, ihbody o3]
  | proj i j a a' target ih =>
    rw [ih (occurs_proj_inv' oc)]

end VLean.Families.NestedRestoreClosures
