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

theorem fieldRank {s : Store} {j : Inputs s} (providers : FieldRows s j)
    {b f d i l e q : Cell} (fact : j.available (.familyFields b f d i l e q)) : Ranged q := by
  cases providers _ _ _ _ _ _ _ fact <;> assumption

structure CheckedFieldSort (s : Store) (j : Inputs s) (a : Expr) (accept : Level → Prop)
    (cut : Nat) : Prop where
  reads : ∃ (dom ty sortId q : Cell) (field : Level), s.term dom = a ∧
    j.available (.check dom ty q) ∧ (Ranged q → q.val < cut) ∧ s.term sortId = .sort field ∧
    (ty = sortId ∨ ∃ r, j.available (.red ty sortId r) ∧ (Ranged r → r.val < cut)) ∧ accept field

-- The Prop arm admits arbitrary field universes. Every other field has a
-- semantic bound for all universe assignments, including non-normal levels.
abbrev FieldCheck (s : Store) (j : Inputs s) (a : Expr) (result : Level) :=
  CheckedFieldSort s j a fun u => ∀ n φ, (level n result).eval φ ≠ 0 →
    (level n u).eval φ ≤ (level n result).eval φ

theorem CheckedFieldSort.weaken {s j a accept p q} (h : CheckedFieldSort s j a accept p) (le : p ≤ q) :
    CheckedFieldSort s j a accept q := by
  obtain ⟨d,t,sortId,r,u,hd,hc,lt,hs,hr,bound⟩ := h.reads
  refine ⟨d,t,sortId,r,u,hd,hc,fun rq => Nat.lt_of_lt_of_le (lt rq) le,hs,?_,bound⟩
  rcases hr with eq | ⟨r',red,lt'⟩
  · exact Or.inl eq
  · exact Or.inr ⟨r',red,fun rq => Nat.lt_of_lt_of_le (lt' rq) le⟩

theorem familyFieldChecks {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (providers : FieldRows s j) {block fs ds idx l erasable rank : Cell}
    (read : j.available (.familyFields block fs ds idx l erasable rank)) :
    ∀ a ∈ s.terms ds, FieldCheck s j a (s.decodeLevel l) rank.val := by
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
      · have tail := ‹j.read (.familyFields ..)›.1
        apply (ih _ (by omega : (s.terms previousDomains).length < size) tail rfl _ prev).weaken
        exact Nat.le_of_lt (earlierRank (fieldRank providers tail) ‹Ranged rank› ‹Lt28 premise0Rank rank›)
      · refine ⟨A,S,sortId,premise1Rank,s.decodeLevel fieldLevel,rfl,
          ‹j.read (.check A S premise1Rank)›.1,fun rq => earlierRank rq ‹Ranged rank› (by assumption),?_,?_,?_⟩
        · have view := (v.expressions sortId (by apply ‹s.allStored .expr _›; simp)).1
          simp only [Store.exprView, ‹(s.expr sortId).kind = 2›] at view
          exact ‹(s.expr sortId).x = fieldLevel› ▸ view.2
        · by_cases eq : S = sortId
          · exact Or.inl eq
          · exact Or.inr ⟨_,(‹S ≠ sortId → j.read _› eq).1,fun rq =>
              earlierRank rq ‹Ranged rank› (‹S ≠ sortId → Lt28 premise2Rank rank› eq)⟩
        · intro n φ hn
          first
          | exact (hn (zeroAt ‹j.read (.zero l)›.2 n φ)).elim
          | exact levelComparison n φ _ _ ‹j.read (.leq fieldLevel 0 l 0 premise3Rank)›.2

-- Interpret the actual Check and optional Red at open frames. The carrier
-- level may vary with the universe assignment even for the same field.
theorem checkedFieldDenotation {s : Store} {j : Inputs s} {a : Expr} {accept : Level → Prop} {cut : Nat}
    (checked : CheckedFieldSort s j a accept cut) (source : Core.Environment)
    (checks : ∀ i t q, j.available (.check i t q) → (Ranged q → q.val < cut) → CoreSoundness.Check source (s.term i) (s.term t))
    (reds : ∀ i t q, j.available (.red i t q) → (Ranged q → q.val < cut) → Core.Red source (s.term i) (s.term t))
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    (n : Names) (ag : EnvironmentAgreement source n env) (r : Reindexing) (φ : ConLeche.Name → Nat)
    (scope : Scoped r.available a) (frame : Frame r.depth (term n r.index a))
    (σ : Nat → V) (placed : FvarsOk m.M φ σ (term n r.index a)) :
    ∃ u, accept u ∧ WellDenotedTy m.M φ σ ConLeche.ρ₀ (term n r.index a) ∧
      eval m.M φ σ ConLeche.ρ₀ (term n r.index a) ∈ˢ (univ ((level n u).eval φ) : V) := by
  obtain ⟨dom,t,sortId,q,u,rfl,hc,qLt,hs,hr,bound⟩ := checked.reads
  obtain ⟨red,_,check,_⟩ := soundness V source n env m φ ag r
  have ct := checks _ _ _ hc qLt
  obtain ⟨ft,sub,sem⟩ := check _ _ ct scope frame
  obtain ⟨wa,wt,mem⟩ := sem _ placed
  have eq : eval m.M φ σ ConLeche.ρ₀ (term n r.index (s.term t)) = univ ((level n u).eval φ) := by
    rcases hr with rfl | ⟨q',hr,rLt⟩
    · rw [hs]; rfl
    · have h := red _ _ (reds _ _ _ hr rLt) (checkScope ct _ scope) ft
      have := (h.2.2 σ (fun f hf => placed f (sub f hf)) wt.1 wt.2.ne_pt).2
      rwa [hs] at this
  rw [eq] at mem
  exact ⟨u,bound,⟨wa, IsTy_of_mem_univ mem⟩,mem⟩

theorem fieldDenotation {s : Store} {j : Inputs s} {a : Expr} {l : Level} {cut : Nat}
    (checked : FieldCheck s j a l cut) (source : Core.Environment)
    (checks : ∀ i t q, j.available (.check i t q) → (Ranged q → q.val < cut) → CoreSoundness.Check source (s.term i) (s.term t))
    (reds : ∀ i t q, j.available (.red i t q) → (Ranged q → q.val < cut) → Core.Red source (s.term i) (s.term t))
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    (n : Names) (ag : EnvironmentAgreement source n env) (r : Reindexing) (φ : ConLeche.Name → Nat)
    (scope : Scoped r.available a) (frame : Frame r.depth (term n r.index a))
    (σ : Nat → V) (placed : FvarsOk m.M φ σ (term n r.index a)) (nonprop : (level n l).eval φ ≠ 0) :
    WellDenotedTy m.M φ σ ConLeche.ρ₀ (term n r.index a) ∧
      eval m.M φ σ ConLeche.ρ₀ (term n r.index a) ∈ˢ (univ ((level n l).eval φ) : V) := by
  obtain ⟨_,bound,ty,member⟩ := checkedFieldDenotation checked source checks reds m n ag r φ scope frame σ placed
  exact ⟨ty,univ_mono (bound n φ nonprop) _ member⟩

private theorem positiveFlag {u : Level} (h : Pos u) : positive u = true := by
  induction h <;> simp_all [positive]

-- inductive.rs ctor_field checks a closed domain and a positive result level.
-- Here the frame and the placement of its leaves follow from the store alone.
theorem directFieldSmall {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    {c k dom rank : Cell} (row : InductiveFamily s j [⟨1,.free,.ctorField c k dom rank⟩])
    (src : Core.Environment)
    (checks : ∀ i t q, j.available (.check i t q) → (Ranged q → q.val < rank.val) →
      CoreSoundness.Check src (s.term i) (s.term t))
    (reds : ∀ i t q, j.available (.red i t q) → (Ranged q → q.val < rank.val) →
      Core.Red src (s.term i) (s.term t))
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    (n : Names) (ag : EnvironmentAgreement src n env) :
    ∃ l, s.term (s.slot c).ty = .sort l ∧ ∀ φ σ,
      0 < (level n l).eval φ ∧
      eval m.M φ σ ConLeche.ρ₀ (term n id (s.term dom)) ∈ˢ (univ ((level n l).eval φ) : V) := by
  cases row
  case ctor_field =>
    expose_names
    have sortView (e u : Cell) (h : s.stored .expr e) (hk : (s.expr e).kind = 2)
        (hx : (s.expr e).x = u) : s.term e = .sort (s.decodeLevel u) := by
      have view := (v.expressions e h).1
      simp only [Store.exprView,hk] at view
      exact hx ▸ view.2
    refine ⟨s.decodeLevel lI,sortView _ _ (by assumption) (by assumption) (by assumption),?_⟩
    intro φ σ
    have pos : 0 < (level n (s.decodeLevel lI)).eval φ := by
      rw [readLevel]
      exact positiveValue _ _ (positiveFlag ‹j.read (.pos lI)›.2)
    have typed : FieldCheck s j (s.term dom) (s.decodeLevel lI) rank.val := by
      refine ⟨dom,S,sortA,premise0Rank,s.decodeLevel lA,rfl,‹j.read (.check ..)›.1,
        fun rq => earlierRank rq ‹Ranged rank› (by assumption),
        sortView _ _ (by apply ‹s.allStored .expr _›; simp) (by assumption) (by assumption),?_,
        fun names val _ => levelComparison names val _ _
          ‹j.read (.leq lA 0 lI 0 premise2Rank)›.2⟩
      by_cases eq : S = sortA
      · exact Or.inl eq
      · exact Or.inr ⟨_,(‹S ≠ sortA → j.read _› eq).1,fun rq =>
          earlierRank rq ‹Ranged rank› (‹S ≠ sortA → Lt28 premise1Rank rank› eq)⟩
    have store := v.expressions dom (by apply ‹s.allStored .expr _›; simp)
    have fv : (s.term dom).fvb = 0 := by rw [← store.2.2.1, ‹(s.expr dom).fvb = 0›]; rfl
    have lb : (s.term dom).lbr = 0 := by rw [← store.2.1, ‹(s.expr dom).lbr = 0›]; rfl
    obtain ⟨fr,leaves⟩ := closedFrame n id 0 (s.term dom) fv lb
    let r : Reindexing := ⟨fun i => i < 0,id,0,fun _ h => h,fun _ _ _ _ h => h⟩
    exact ⟨pos,(fieldDenotation typed src checks reds m n ag r φ (closedScope _ fv) fr σ
      (fun z hz => by have := leaves (.sort .zero) z hz; simp [ConLeche.Expr.fvarLeaves] at this)
      (Nat.ne_of_gt pos)).2⟩

-- In a constructor without parameters, reindex the openers from zero. The
-- recorded domain of each leaf must be the domain of that earlier opener.
-- These are syntactic conditions on the opened telescope. Fitting arguments
-- then place every leaf, also when a later field depends on an earlier one.
theorem fieldTelescopeSmall {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (providers : FieldRows s j) {block fs ds idx l erasable rank : Cell}
    (read : j.available (.familyFields block fs ds idx l erasable rank))
    (src : Core.Environment)
    (checks : ∀ i t q, j.available (.check i t q) → (Ranged q → q.val < rank.val) → CoreSoundness.Check src (s.term i) (s.term t))
    (reds : ∀ i t q, j.available (.red i t q) → (Ranged q → q.val < rank.val) → Core.Red src (s.term i) (s.term t))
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
