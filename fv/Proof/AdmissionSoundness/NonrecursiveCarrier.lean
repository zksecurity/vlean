import Proof.AdmissionSoundness.FamilyFormer
import Proof.AdmissionSoundness.FieldUniverses
import ConLeche.Model.Inductives.BlockOverride

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open ConLeche (Name)
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower ConLeche.Model

variable {V : Type _} [ConLeche.SetTheory V]

-- Free variables in the result do not affect a constructor's field telescope.
-- Bound variables still range over every value of each preceding field.
private theorem domainsBelow (M : Name → List Nat → V) (φ : Name → Nat) {σ τ : Nat → V}
    {d : Nat} (agree : ∀ i, i < d → σ i = τ i) {n : Nat} {e : ConLeche.Expr} {ds : List ConLeche.Expr} {r : ConLeche.Expr}
    (tele : e.stripPis n = some (ds,r)) (small : ∀ a ∈ ds, a.fvarsBelow d)
    (ρ : Nat → V) : evalTele M φ σ n ρ e = evalTele M φ τ n ρ e := by
  induction n generalizing e ds ρ with
  | zero => rfl
  | succ k ih =>
    cases e <;> try contradiction
    case forallE a body =>
      simp only [ConLeche.Expr.stripPis,Option.map_eq_some_iff] at tele
      obtain ⟨⟨tail,rest⟩,ht,h⟩ := tele
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      simp only [evalTele]
      rw [eval_congr_σ agree ρ (small a List.mem_cons_self)]
      congr 1
      funext v
      exact ih ht (fun x hx => small _ (List.mem_cons_of_mem _ hx)) _

private theorem teleInZero {k : Nat} (T : TeleS V k) (h : k = 0) (w : Nat) : TeleIn w T := by
  subst k; rw [TeleS.eq_nil T]; trivial

-- Non-indexed, nonrecursive fields depend on parameters and earlier fields.
-- On the canonical constructor crest this is the syntactic condition that
-- every binder domain's free variables lie strictly below the first hole.
-- In particular, changing the candidate fixed point preserves every field fit.
theorem nonrecursiveFitAcc (M : Name → List Nat → V) (p : ConLeche.BlockShape)
    (isorts : List (List ConLeche.Level))
    (indexFree : ∀ c, c < p.k → (blkMem p c).nIdx = 0)
    (result : ∀ c, c < p.k → ∀ j, j < (blkMem p c).ctors.length → blkIdxArgs p c j = [])
    (domains : ∀ c, c < p.k → ∀ j, j < (blkMem p c).ctors.length → ∃ ds r,
      (blkCrest p c j).stripPis (blkCtor p c j).2 = some (ds,r) ∧ ∀ a ∈ ds, a.fvarsBelow p.nP)
    (φ : Name → Nat) (ps : List V) (fit : FitsS ((BlockData.ofRun M p isorts).params φ) ps) :
    let d := BlockData.ofRun M p isorts
    (∀ c, c < d.k → TeleIn (d.u c φ) (d.ids c φ ps)) ∧ d.toLfp.FitAcc φ ps empty ∧
      ∀ c, c < d.k → ∀ j, j < d.nctors c → ∀ hs fs, FitsS (d.ids c φ ps) (d.resIdx φ c j ps hs fs) := by
  let d := BlockData.ofRun M p isorts
  have res (c j : Nat) (hc : c < p.k) (hj : j < (blkMem p c).ctors.length) (hs fs : List V) :
      d.resIdx φ c j ps hs fs = [] := by
    change (blkIdxArgs p c j).map _ = []
    rw [result c hc j hj]; rfl
  refine ⟨fun c hc => teleInZero _ (indexFree c hc) _,?_,?_⟩
  · intro X hX c hc t j fs hf
    obtain ⟨hj,fields,_,_⟩ := hf
    obtain ⟨ds,r,st,below⟩ := domains c hc j hj
    refine ⟨empty,fun _ => (0,empty,empty),empty_subset _,fun b hb => (not_mem_empty b hb).elim,?_⟩
    intro Y hY keeps
    have same : d.fields φ c j ps (d.toLfp.holes φ ps X) =
        d.fields φ c j ps (d.toLfp.holes φ ps Y) := by
      apply domainsBelow M φ _ st below
      intro i hi
      have bound : i < ps.length := by rw [fit.length_eq]; exact hi
      simp only [crestVal,List.getD_eq_getElem?_getD,List.getElem?_append_left bound]
    refine ⟨hj,?_,?_,?_⟩
    · change FitsS (d.fields φ c j ps (d.toLfp.holes φ ps Y)) fs
      rw [← same]; exact fields
    · change (d.resIdx φ c j ps _ fs).length = (blkMem p c).nIdx
      rw [res c j hc hj, indexFree c hc]; rfl
    · intro l hl
      change l < (blkMem p c).nIdx at hl
      rw [indexFree c hc] at hl; omega
  · intro c hc j hj hs fs
    rw [res c j hc hj]
    exact FitsS_nil_of_len_zero _ (indexFree c hc)

private theorem smallTele {M : Name → List Nat → V} {φ : Name → Nat} (σ : Nat → V)
    {w n : Nat} {e : ConLeche.Expr} {ds : List ConLeche.Expr} {r : ConLeche.Expr}
    (tele : e.stripPis n = some (ds,r))
    (small : ∀ a ∈ ds, ∀ ρ : Nat → V, eval M φ σ ρ a ∈ˢ (univ w : V))
    (ρ : Nat → V) : TeleIn w (evalTele M φ σ n ρ e) := by
  induction n generalizing e ds ρ with
  | zero => trivial
  | succ k ih =>
    cases e <;> try contradiction
    case forallE a body =>
      simp only [ConLeche.Expr.stripPis,Option.map_eq_some_iff] at tele
      obtain ⟨⟨tail,rest⟩,ht,h⟩ := tele
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ⟨small _ List.mem_cons_self _,fun x _ =>
        ih ht (fun d hd => small _ (List.mem_cons_of_mem _ hd)) _⟩

open VLean.AdmissionRules VLean.Core VLean.CoreSoundness
variable {tables : RecursorRows.Declarations}

-- For a crest with closed field domains, smallness holds at every hole
-- tuple. The core checks may run at the staged former model; resolution of
-- the domain in the prefix transfers its value back to the carrier datum.
theorem closedCarrierFields {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (providers : FieldRows s j) {block fs ds idx l erasable rank : Cell}
    (read : j.available (.familyFields block fs ds idx l erasable rank))
    (src : Core.Environment)
    (checks : ∀ a t q, j.available (.check a t q) → (Ranged q → q.val < rank.val) →
      Checked.Check src tables (s.term a) (s.term t))
    (reds : ∀ a t q, j.available (.red a t q) → (Ranged q → q.val < rank.val) →
      Checked.Red src tables (s.term a) (s.term t))
    {env envF : ConLeche.Env} (m : EnvModel V env) (mF : EnvModel V envF)
    (agree : AgreeOn env m.M mF.M) (n : Names) (ag : CoreSoundness.Recursive.Agreements src tables n envF)
    (p : ConLeche.BlockShape) (isorts : List (List ConLeche.Level)) (c k : Nat) (terminal : ConLeche.Expr)
    (tele : (blkCrest p c k).stripPis (blkCtor p c k).2 =
      some ((s.terms ds).map (term n id),terminal))
    (closed : ∀ a ∈ s.terms ds, a.fvb = 0 ∧ a.lbr = 0 ∧ (term n id a).constsResolve env = true)
    (φ : Name → Nat) (result : (level n (s.decodeLevel l)).eval φ = p.resSort.eval φ)
    (nonprop : p.resSort.eval φ ≠ 0) (ps hs : List V) :
    let d := BlockData.ofRun m.M p isorts
    TeleIn (d.w φ) (d.fields φ c k ps hs) := by
  apply smallTele _ tele
  intro t ht ρ
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
  obtain ⟨fv,lb,res⟩ := closed a ha
  obtain ⟨fr,leaves⟩ := closedFrame n id 0 a fv lb
  let re : Reindexing := ⟨fun i => i < 0,id,0,fun _ h => h,fun _ _ _ _ h => h⟩
  have hm := (fieldDenotation (familyFieldChecks v providers read a ha) src checks reds mF n ag re φ
    (closedScope _ fv) fr (crestVal ps hs)
    (fun z hz => by have := leaves (.sort .zero) z hz; simp [ConLeche.Expr.fvarLeaves] at this)
    ⟨φ,result ▸ nonprop⟩).2
  change eval m.M φ (crestVal ps hs) ρ (term n id a) ∈ˢ (univ (p.resSort.eval φ) : V)
  rw [eval_congr_M agree _ res,eval_closed fr.2.1 ρ ConLeche.ρ₀,← result]
  exact hm

-- With all four semantic obligations supplied, the constructor function lies
-- in the Pi type over its fields returning the fixed-point fibre. In this
-- index-free case the fibre's index is the empty tuple.
theorem nonrecursiveCtorLeaf (M : Name → List Nat → V) (p : ConLeche.BlockShape)
    (isorts : List (List ConLeche.Level))
    (indexFree : ∀ c, c < p.k → (blkMem p c).nIdx = 0)
    (result : ∀ c, c < p.k → ∀ j, j < (blkMem p c).ctors.length → blkIdxArgs p c j = [])
    (domains : ∀ c, c < p.k → ∀ j, j < (blkMem p c).ctors.length → ∃ ds r,
      (blkCrest p c j).stripPis (blkCtor p c j).2 = some (ds,r) ∧ ∀ a ∈ ds, a.fvarsBelow p.nP)
    (small : ∀ (φ : Name → Nat) (ps : List V), FitsS ((BlockData.ofRun M p isorts).params φ) ps →
      p.resSort.eval φ ≠ 0 → ∀ c, c < p.k → ∀ j, j < (blkMem p c).ctors.length → ∀ hs,
      TeleIn (p.resSort.eval φ) ((BlockData.ofRun M p isorts).fields φ c j ps hs))
    (c j : Nat) (hc : c < p.k) (hj : j < (blkMem p c).ctors.length) (vals : List Nat) :
    let d := BlockData.ofRun M p isorts
    let ψ := ConLeche.Level.assign p.lps vals
    d.ctorLeaf c j vals ∈ˢ piTele (d.params ψ) fun ps =>
      piTele (d.fields ψ c j ps (d.toLfp.holes ψ ps (d.toLfp.carrier ψ ps))) fun _ =>
        ConLeche.SetTheory.app (d.toLfp.carrier ψ ps c) (ptAt (d.u c ψ) (mkTower [])) := by
  let d := BlockData.ofRun M p isorts
  have facts := nonrecursiveFitAcc M p isorts indexFree result domains
  have h := ofStored_ctorLeaf_mem (d := d) hc hj
    (fun ψ ps hp => (facts ψ ps hp).1)
    (fun ψ ps hp => ⟨empty,fun _ => empty_mem_tg _,(facts ψ ps hp).2.1⟩)
    (fun ψ ps hp c hc j hj fs _ => (facts ψ ps hp).2.2 c hc j hj _ fs)
    (fun ψ ps hp hw _ _ c hc j hj => small ψ ps hp hw c hc j hj _) vals
  have noIdx (φ : Name → Nat) (ps hs fs : List V) : d.resIdx φ c j ps hs fs = [] := by
    change (blkIdxArgs p c j).map _ = []
    rw [result c hc j hj]; rfl
  have lps : d.lps = p.lps := rfl
  simp only [noIdx,lps] at h
  exact h

-- Stripping equal domains gives the same semantic field telescope when the
-- models agree on their constants and no free variable occurs in the domains.
-- A bound variable may still refer to any preceding field.
theorem sharedDomains {env : ConLeche.Env} {M M' : Name → List Nat → V}
    (agree : AgreeOn env M M') (φ : Name → Nat) (σ τ : Nat → V)
    {k : Nat} {e e' r r' : ConLeche.Expr} {ds : List ConLeche.Expr}
    (left : e.stripPis k = some (ds,r)) (right : e'.stripPis k = some (ds,r'))
    (closed : ∀ a ∈ ds, a.fvarsBelow 0 ∧ a.constsResolve env = true)
    (ρ : Nat → V) : evalTele M φ σ k ρ e = evalTele M' φ τ k ρ e' := by
  induction k generalizing e e' ds ρ with
  | zero => rfl
  | succ k ih =>
    cases e <;> try contradiction
    case forallE a body =>
      cases e' <;> try contradiction
      case forallE b body' =>
        simp only [ConLeche.Expr.stripPis,Option.map_eq_some_iff] at left right
        obtain ⟨⟨tail,rest⟩,ht,h⟩ := left
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        obtain ⟨⟨tail',rest'⟩,ht',h'⟩ := right
        obtain ⟨he,rfl⟩ := Prod.mk.inj h'
        cases he
        have ⟨fv,res⟩ := closed a List.mem_cons_self
        simp only [evalTele]
        rw [eval_congr_M agree ρ res,eval_congr_σ (σ' := τ) (fun i (h : i < 0) => by omega) ρ fv]
        congr 1
        funext x
        exact ih ht ht' (fun d hd => closed _ (List.mem_cons_of_mem _ hd)) _

private theorem lamZero {k : Nat} (h : k = 0) (t : TeleS V k) (f : List V → V) :
    lamTele t f = f [] := by subst k; rw [TeleS.eq_nil t]; rfl

private theorem piZero {k : Nat} (h : k = 0) (t : TeleS V k) (f : List V → V) :
    piTele t f = f [] := by subst k; rw [TeleS.eq_nil t]; rfl

-- At arity zero in the parameters and indices, the published constructor
-- ends in the bare member constant. Its denotation reads the staged former
-- at precisely the values used to construct the carrier.
theorem constructorTypeAtFormer {env : ConLeche.Env} {M M' : Name → List Nat → V}
    (agree : AgreeOn env M M') (p : ConLeche.BlockShape) (isorts : List (List ConLeche.Level))
    (c j : Nat) (params : p.nP = 0) (indices : (blkMem p c).nIdx = 0)
    (nd : p.lps.Nodup) {n : Name} (former : M' n = (BlockData.ofRun M p isorts).formerLeaf c)
    {ds : List ConLeche.Expr} {terminal : ConLeche.Expr}
    (crest : (blkCrest p c j).stripPis (blkCtor p c j).2 = some (ds,terminal))
    (raw : (blkCtor p c j).1.type.stripPis (blkCtor p c j).2 =
      some (ds,.const n (p.lps.map .param)))
    (closed : ∀ a ∈ ds, a.fvarsBelow 0 ∧ a.constsResolve env = true)
    (vs : List Nat) (arity : vs.length = p.lps.length) :
    let d := BlockData.ofRun M p isorts
    let ψ := ConLeche.Level.assign p.lps vs
    eval M' ψ ConLeche.σ₀ ConLeche.ρ₀ (blkCtor p c j).1.type =
      piTele (d.params ψ) fun ps =>
        piTele (d.fields ψ c j ps (d.toLfp.holes ψ ps (d.toLfp.carrier ψ ps))) fun _ =>
          ConLeche.SetTheory.app (d.toLfp.carrier ψ ps c) (ptAt (d.u c ψ) (mkTower [])) := by
  let d := BlockData.ofRun M p isorts
  let ψ := ConLeche.Level.assign p.lps vs
  let hs := d.toLfp.holes ψ [] (d.toLfp.carrier ψ [])
  have hP : d.nP = 0 := params
  have hI : d.nIdx c = 0 := indices
  have fld := sharedDomains agree ψ (crestVal [] hs) ConLeche.σ₀ crest raw closed ConLeche.ρ₀
  change d.fields ψ c j [] hs = _ at fld
  dsimp only
  rw [piZero hP,eval_piTele (blkCtor p c j).2 _ (by rw [raw]; rfl),← fld,
    ← stripPis_snd_eq_piBody _ raw]
  congr 1
  funext fs
  simp only [eval_const,assign_map_param nd arity,former,BlockData.formerLeaf]
  rw [lamZero hP,lamZero hI]
  rfl

end VLean.AdmissionSoundness
