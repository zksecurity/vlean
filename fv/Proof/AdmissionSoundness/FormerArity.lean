import Proof.AdmissionSoundness.FamilyTelescope
import ConLeche.Kernel.Inductives.FieldTele

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules

private def sortArity : Expr → Option Nat
  | .sort _ => some 0
  | .pi _ b => (sortArity b).map Nat.succ
  | _ => none

private theorem redOutside {env : Core.Environment} {e t : Expr} (h : Core.Red env e t) :
    sortArity e = none := by
  induction h using Red.rec (motive_2 := fun _ _ _ => True) <;> first | trivial | assumption | rfl

private theorem substArity {e r : Expr} {xs : List Expr} {k : Nat}
    (h : Inst e xs k r) (vars : ∀ x ∈ xs, ∃ d a, x = .fvar d a) : sortArity r = sortArity e := by
  induction h <;> try rfl
  case inst_pi => simp_all [sortArity]
  case inst_var =>
    obtain ⟨_,_,rfl⟩ := vars _ (List.mem_of_getElem? (lookupExpr (by assumption)))
    rfl

private theorem levelArity {e r : Expr} {us : List Level} (h : LInst e us r) :
    sortArity r = sortArity e := by induction h <;> simp_all [sortArity]

private theorem namedArity (n : Names) (e : Expr) {ds : List ConLeche.Expr} {u : ConLeche.Level}
    (h : (term n id e).piBinders = (ds,.sort u)) : sortArity e = some ds.length := by
  induction e generalizing ds with
  | pi a b _ ih =>
    cases h' : (term n id b).piBinders with
    | mk bs r =>
      simp only [term,ConLeche.Expr.piBinders,h',Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      simp [sortArity,ih h']
  | _ => simp_all [term,ConLeche.Expr.piBinders,sortArity]

-- Formation may reduce the cursor before opening each binder. A syntactic
-- Pi telescope ending in a sort is rigid along its whole spine, even after
-- universe substitution and opening binders at the row's chosen variables.
def FormerOpenRows (s : Store) (j : Inputs s) : Prop :=
  ∀ t b ps xs ds r q, j.available (.openTele t b ps 0 xs ds r q) →
    InductiveFamily s j [⟨1,.free,.openTele t b ps 0 xs ds r q⟩]

private theorem openedSortArity {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (providers : FormerOpenRows s j) (decode : ∀ e xs k out, j.inst e xs k out → Inst e xs k out)
    (reds : ∀ e t q, j.available (.red e t q) → ∃ env, Core.Red env (s.term e) (s.term t))
    {t b ps xs ds r q : Cell} (fact : j.available (.openTele t b ps 0 xs ds r q)) {n : Nat}
    (initial : sortArity (s.term t) = some n) :
    ∃ k, sortArity (s.term r) = some k ∧ n = (s.terms xs).length+k := by
  generalize he : (s.terms xs).length = size
  induction size using Nat.strongRecOn generalizing xs ds r q with
  | ind size ih =>
    cases providers _ _ _ _ _ _ _ fact <;> expose_names
    case open_tele_nil =>
      rw [← he,nilArray v (by apply ‹s.allStored .exprArray _›; simp) (by assumption)]
      exact ⟨n,initial,by simp⟩
    case open_tele_snoc =>
      have arr (a) (ha : a ∈ [p,xs,nil,args,b,ps,ds,previousDomains]) := ‹s.allStored .exprArray _› a ha
      have ex (a) (ha : a ∈ [t,cursor,pi,A,X,body,x,r,stripped]) := (v.expressions a (‹s.allStored .expr _› a ha)).1
      have sx := snocArray v (arr xs (by simp)) ‹(s.exprArray xs).snoc = 1›
      rw [‹(s.exprArray xs).prev = p›,‹(s.exprArray xs).entry = x›] at sx
      rw [sx,List.length_append,List.length_singleton] at he
      obtain ⟨k,old,len⟩ := ih _ (by omega : (s.terms p).length < size) ‹j.read (.openTele ..)›.1 rfl
      have eq : cursor = pi := by
        apply Classical.byContradiction; intro diff
        obtain ⟨env,h⟩ := reds _ _ _ (‹cursor ≠ pi → j.read _› diff).1
        rw [redOutside h] at old; contradiction
      have view := ex pi (by simp)
      simp only [Store.exprView,‹(s.expr pi).kind = 6›,‹(s.expr pi).x = A›,‹(s.expr pi).y = body›] at view
      rw [eq,view.2.2,sortArity] at old
      obtain ⟨l,sub,hk⟩ := Option.map_eq_some_iff.mp old
      have argsOne := snocArray v (arr args (by simp)) ‹(s.exprArray args).snoc = 1›
      rw [‹(s.exprArray args).prev = nil›,‹(s.exprArray args).entry = x›,nilArray v (arr nil (by simp)) (by assumption)] at argsOne
      have vx := ex x (by simp)
      simp only [Store.exprView,‹(s.expr x).kind = 1›] at vx
      have inst := decode _ _ _ _ ‹j.read (.inst body args 0 r)›.2
      refine ⟨l,(substArity inst ?_).trans sub,by omega⟩
      intro z hz
      simp only [argsOne,List.nil_append,List.mem_singleton] at hz
      exact ⟨_,_,hz.trans vx.2.1⟩

set_option maxHeartbeats 1500000 in
theorem publishedFormerArity {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (opens : FormerOpenRows s j) (decode : ∀ e xs k out, j.inst e xs k out → Inst e xs k out)
    (universes : ∀ e us out, j.linst e us out → LInst e us out)
    (reds : ∀ e t q, j.available (.red e t q) → ∃ env, Core.Red env (s.term e) (s.term t))
    {pubs : List Publication} {f : FamilyContext} (member : Admission s j pubs)
    (out : (⟨1,.free,.familyContext f⟩ : Publication) ∈ pubs) (n : Names)
    {ds : List ConLeche.Expr} {u : ConLeche.Level}
    (syntactic : (term n id (s.term (s.slot f.ind).ty)).piBinders = (ds,.sort u)) :
    ds.length = (s.terms f.params).length + f.indexCount.val := by
  cases member <;> simp [MemberPublication.outputs] at out
  case adm_family =>
    expose_names
    subst f
    rw [‹family = _›] at syntactic ⊢
    have formed := namedArity n _ syntactic
    have shift := levelArity (universes _ _ _ ‹j.read (.lInst (s.slot c).ty shifted tShifted)›.2)
    obtain ⟨k,last,len⟩ := openedSortArity v opens decode reds ‹j.read (.openTele ..)›.1 (shift.trans formed)
    have finalEq : terminal = resultSort := by
      apply Classical.byContradiction; intro diff
      obtain ⟨env,h⟩ := reds _ _ _ (‹terminal ≠ resultSort → j.read _› diff).1
      rw [redOutside h] at last; contradiction
    have view := (v.expressions resultSort (by apply ‹s.allStored .expr _›; simp)).1
    simp only [Store.exprView,‹(s.expr resultSort).kind = 2›] at view
    rw [finalEq,view.2] at last
    obtain rfl : 0 = k := Option.some.inj last
    rw [concatList ‹j.read (.concat params indices fullIndices)›.2,List.length_append,Nat.add_zero] at len
    exact len.trans (congrArg ((s.terms params).length + ·)
      (v.exprArrays indices (by apply ‹s.allStored .exprArray _›; simp)).2.1.symm)

end VLean.AdmissionSoundness
