import Proof.AdmissionSoundness.Formation
import Proof.AdmissionSoundness.Telescope
import ConLeche.Model.Inductives.BlockCtors

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory

def FieldRows (s : Store) (j : Inputs s) : Prop :=
  ∀ block fields domains indices result erasable rank,
    let f := Fact.familyFields block fields domains indices result erasable rank
    j.available f → InductiveFamily s j [⟨1,.free,f⟩]

private theorem zeroAt {u : Level} (h : Core.Zero u) (n : Names) (φ : ConLeche.Name → Nat) :
    (level n u).eval φ = 0 := by
  induction h <;> simp_all [level, ConLeche.Level.eval]

-- The Prop arm admits arbitrary field universes. Every other field has a
-- semantic bound for all universe assignments, including non-normal levels.
structure FieldCheck (s : Store) (j : Inputs s) (a : Expr) (result : Level) : Prop where
  reads : ∃ (dom ty sortId q : Cell) (field : Level), s.term dom = a ∧
    j.available (.check dom ty q) ∧ s.term sortId = .sort field ∧
    (ty = sortId ∨ ∃ r, j.available (.red ty sortId r)) ∧
    (∀ n φ, (level n result).eval φ ≠ 0 → (level n field).eval φ ≤ (level n result).eval φ)

theorem familyFieldChecks {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (providers : FieldRows s j) {block fs ds idx l erasable rank : Cell}
    (read : j.available (.familyFields block fs ds idx l erasable rank)) :
    ∀ a ∈ s.terms ds, FieldCheck s j a (s.decodeLevel l) := by
  generalize he : (s.terms ds).length = size
  induction size using Nat.strongRecOn generalizing fs ds erasable rank with
  | ind size ih =>
    have row := providers _ _ _ _ _ _ _ read
    cases row <;> expose_names
    case family_fields_nil =>
      rw [nilArray v (by apply ‹s.allStored .exprArray _›; simp) (by assumption)]
      simp
    case family_fields_prop | family_fields_snoc =>
      have eq := snocArray v (xs := ds) (by apply ‹s.allStored .exprArray _›; simp) (by assumption)
      rw [‹(s.exprArray ds).prev = previousDomains›, ‹(s.exprArray ds).entry = A›] at eq
      rw [eq,List.length_append,List.length_singleton] at he
      intro a mem
      rw [eq,List.mem_append,List.mem_singleton] at mem
      rcases mem with prev | rfl
      · exact ih _ (by omega : (s.terms previousDomains).length < size)
          (‹j.read (.familyFields ..)›.1) rfl _ prev
      · refine ⟨A,S,sortId,premise1Rank,s.decodeLevel fieldLevel,rfl,
          ‹j.read (.check A S premise1Rank)›.1,?_,?_,?_⟩
        · have view := (v.expressions sortId (by apply ‹s.allStored .expr _›; simp)).1
          simp only [Store.exprView, ‹(s.expr sortId).kind = 2›] at view
          exact ‹(s.expr sortId).x = fieldLevel› ▸ view.2
        · by_cases eq : S = sortId
          · exact Or.inl eq
          · exact Or.inr ⟨_,(‹S ≠ sortId → j.read _› eq).1⟩
        · intro n φ hn
          first
          | exact (hn (zeroAt ‹j.read (.zero l)›.2 n φ)).elim
          | exact levelComparison n φ _ _ ‹j.read (.leq fieldLevel 0 l 0 premise3Rank)›.2

-- Interpret the actual Check and optional Red at open frames. The carrier
-- level may vary with the universe assignment even for the same field.
theorem fieldDenotation {s : Store} {j : Inputs s} {a : Expr} {l : Level}
    (checked : FieldCheck s j a l) (source : Core.Environment)
    (checks : ∀ i t q, j.available (.check i t q) → CoreSoundness.Check source (s.term i) (s.term t))
    (reds : ∀ i t q, j.available (.red i t q) → Core.Red source (s.term i) (s.term t))
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    (n : Names) (ag : EnvironmentAgreement source n env) (r : Reindexing) (φ : ConLeche.Name → Nat)
    (scope : Scoped r.available a) (frame : Frame r.depth (term n r.index a))
    (σ : Nat → V) (placed : FvarsOk m.M φ σ (term n r.index a)) (nonprop : (level n l).eval φ ≠ 0) :
    WellDenotedTy m.M φ σ ConLeche.ρ₀ (term n r.index a) ∧
      eval m.M φ σ ConLeche.ρ₀ (term n r.index a) ∈ˢ (univ ((level n l).eval φ) : V) := by
  obtain ⟨dom,t,sortId,q,u,rfl,hc,hs,hr,bound⟩ := checked.reads
  obtain ⟨red,_,check,_⟩ := soundness V source n env m φ ag r
  have ct := checks _ _ _ hc
  obtain ⟨ft,sub,sem⟩ := check _ _ ct scope frame
  obtain ⟨wa,wt,mem⟩ := sem _ placed
  have eq : eval m.M φ σ ConLeche.ρ₀ (term n r.index (s.term t)) = univ ((level n u).eval φ) := by
    rcases hr with rfl | ⟨q',hr⟩
    · rw [hs]; rfl
    · have h := red _ _ (reds _ _ _ hr) (checkScope ct _ scope) ft
      have := (h.2.2 σ (fun f hf => placed f (sub f hf)) wt.1 wt.2.ne_pt).2
      rwa [hs] at this
  rw [eq] at mem
  exact ⟨⟨wa, IsTy_of_mem_univ mem⟩, univ_mono (bound n φ nonprop) _ mem⟩

-- In a constructor without parameters, reindex the openers from zero. The
-- recorded domain of each leaf must be the domain of that earlier opener.
-- These are syntactic conditions on the opened telescope. Fitting arguments
-- then place every leaf, also when a later field depends on an earlier one.
theorem fieldTelescopeSmall {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (providers : FieldRows s j) {block fs ds idx l erasable rank : Cell}
    (read : j.available (.familyFields block fs ds idx l erasable rank))
    (src : Core.Environment)
    (checks : ∀ i t q, j.available (.check i t q) → CoreSoundness.Check src (s.term i) (s.term t))
    (reds : ∀ i t q, j.available (.red i t q) → Core.Red src (s.term i) (s.term t))
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    (n : Names) (ag : EnvironmentAgreement src n env) (r : Reindexing) (φ : ConLeche.Name → Nat)
    (nonprop : (level n (s.decodeLevel l)).eval φ ≠ 0)
    (shape : ∀ i a, (s.terms ds)[i]? = some a → Scoped r.available a ∧
      Frame r.depth (term n r.index a) ∧ (term n r.index a).fvarsBelow i ∧
      ∀ leaf ∈ (term n r.index a).fvarLeaves, ∃ prev, leaf.1 < i ∧
        (s.terms ds)[leaf.1]? = some prev ∧ term n r.index prev = leaf.2) :
    let dom := fun (i : Nat) (xs _ : List V) => eval m.M φ (fun k => xs.getD k empty) ConLeche.ρ₀
      (term n r.index ((s.terms ds).getD i (.sort .zero)))
    TeleIn ((level n (s.decodeLevel l)).eval φ) (teleOfDom dom [] 0 (s.terms ds).length []) := by
  let domains := s.terms ds
  let exprAt := fun i => term n r.index (domains.getD i (.sort .zero))
  let valAt := fun (i : Nat) (xs : List V) =>
    eval m.M φ (fun k => xs.getD k empty) ConLeche.ρ₀ (exprAt i)
  let fit := fun (xs : List V) => ∀ i, i < xs.length → xs.getD i empty ∈ˢ valAt i (xs.take i)
  have key (i : Nat) (hi : i < domains.length) (xs : List V) (len : xs.length = i) (hx : fit xs) :
      WellDenotedTy m.M φ (fun k => xs.getD k empty) ConLeche.ρ₀ (exprAt i) ∧
        valAt i xs ∈ˢ (univ ((level n (s.decodeLevel l)).eval φ) : V) := by
    induction i using Nat.strongRecOn generalizing xs with
    | ind i ih =>
      let a := domains[i]
      have entry : domains[i]? = some a := List.getElem?_eq_getElem hi
      have atEq : exprAt i = term n r.index a := by
        simp [exprAt,List.getD_eq_getElem?_getD,entry]
      obtain ⟨sc,fr,_,leaves⟩ := shape _ _ entry
      have placed : FvarsOk m.M φ (fun k => xs.getD k empty) (term n r.index a) := by
        intro leaf mem
        obtain ⟨prev,lt,hp,trans⟩ := leaves leaf mem
        let k := leaf.1
        have prevEq : exprAt k = leaf.2 := by
          simpa [k,exprAt,domains,List.getD_eq_getElem?_getD,hp] using trans
        have fitPre : fit (xs.take k) := by
          intro b hb
          have small : b < k := by simpa [List.length_take,len,Nat.min_eq_left (Nat.le_of_lt lt),k] using hb
          have kept := List.getElem?_take_of_lt (l := xs) small
          simp only [List.getD_eq_getElem?_getD, kept, List.take_take,Nat.min_eq_left (Nat.le_of_lt small)]
          simpa only [List.getD_eq_getElem?_getD] using hx b (by omega)
        have earlier := ih k lt (by omega) (xs.take k) (by simp [k,len,Nat.min_eq_left (Nat.le_of_lt lt)]) fitPre
        have placedEarlier := hx k (by omega)
        have small : (exprAt k).fvarsBelow k := by
          simpa [exprAt,k,domains,List.getD_eq_getElem?_getD,hp] using (shape _ _ hp).2.2.1
        have agr (b : Nat) (hb : b < k) : (xs.take k).getD b empty = xs.getD b empty := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hb]
        rw [← prevEq]
        refine ⟨?_,(WD_congr_σ agr _ small).mp earlier.1.1,?_⟩
        · rw [← eval_congr_σ agr _ small]
          exact placedEarlier
        · rw [← eval_congr_σ agr _ small]
          exact earlier.1.2
      have den := fieldDenotation (familyFieldChecks v providers read a (List.mem_of_getElem? entry))
        src checks reds m n ag r φ sc fr _ placed nonprop
      simpa only [valAt,atEq] using den
  apply teleIn_teleOfDom
  intro xs hlen fitted
  simp only [Nat.zero_add,List.nil_append]
  exact (key xs.length hlen xs rfl (by simpa [fit,valAt,exprAt,domains] using fitted)).2

end VLean.AdmissionSoundness
