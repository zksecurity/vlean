import Spec.Rules.InductiveFamily
import Proof.AdmissionSoundness.Reads
import Proof.CoreSoundness.Substitution
import ConLeche.Verify.Inductives.DirectGen

set_option autoImplicit false

namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules

private def arity : Expr → Nat
  | .pi _ b => arity b + 1
  | _ => 0

private theorem openedArity {e out : Expr} {xs : List Expr} {k : Nat}
    (h : Inst e xs k out) (vars : ∀ x ∈ xs, ∃ d a, x = .fvar d a) : arity e = arity out := by
  induction h <;> try rfl
  case inst_pi => simp_all [arity]
  case inst_var =>
    obtain ⟨_,_,rfl⟩ := vars _ (List.mem_of_getElem? (lookupExpr (by assumption)))
    rfl

private theorem shiftedArity {e t : Expr} {us : List Level} (h : LInst e us t) :
    arity e = arity t := by induction h <;> simp_all [arity]

private def applicationHead : Expr → Option Nat
  | .const c _ => some c
  | .app f _ => applicationHead f
  | _ => none

private def resultHead : Expr → Option Nat
  | .pi _ b => resultHead b
  | e => applicationHead e

private theorem openedHeads {e out : Expr} {xs : List Expr} {k : Nat}
    (h : Inst e xs k out) (vars : ∀ x ∈ xs, ∃ d a, x = .fvar d a) :
    applicationHead e = applicationHead out ∧ resultHead e = resultHead out := by
  induction h <;> try exact ⟨rfl,rfl⟩
  case inst_var =>
    obtain ⟨_,_,rfl⟩ := vars _ (List.mem_of_getElem? (lookupExpr (by assumption)))
    exact ⟨rfl,rfl⟩
  all_goals simp_all [resultHead, applicationHead]

private theorem shiftedHeads {e out : Expr} {us : List Level} (h : LInst e us out) :
    applicationHead e = applicationHead out ∧ resultHead e = resultHead out := by
  induction h <;> try exact ⟨rfl,rfl⟩
  all_goals simp_all [resultHead, applicationHead]

private theorem nilArray {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    {xs : Cell} (mem : s.stored .exprArray xs) (nil : (s.exprArray xs).snoc = 0) : s.terms xs = [] := by
  rcases (v.exprArrays xs mem).2.2.2.2 with h | h
  · exact h.2.2.2
  · rw [nil] at h; exact (of_decide_eq_false rfl h.1).elim

private theorem snocArray {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    {xs : Cell} (mem : s.stored .exprArray xs) (snoc : (s.exprArray xs).snoc = 1) :
    s.terms xs = s.terms (s.exprArray xs).prev ++ [s.term (s.exprArray xs).entry] := by
  rcases (v.exprArrays xs mem).2.2.2.2 with h | h
  · rw [snoc] at h; exact (of_decide_eq_false rfl h.1).elim
  · exact h.2.2.2.2

-- The two OpenTele AIRs are the only providers on this bus. Providers in
-- this lemma are actual rows and the Inst lookup decodes to core Inst.
def OpenRows (s : Store) (j : Inputs s) : Prop :=
  ∀ t block params xs ds result rank, j.available (.openTele t block params 1 xs ds result rank) →
    InductiveFamily s j [⟨1, .free, .openTele t block params 1 xs ds result rank⟩]

private theorem rawTelescope {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (providers : OpenRows s j) (decode : ∀ e xs k out, j.inst e xs k out → Inst e xs k out)
    {t block params xs ds result rank : Cell} (h : j.available (.openTele t block params 1 xs ds result rank)) :
    arity (s.term t) = (s.terms xs).length + arity (s.term result) ∧
      resultHead (s.term t) = resultHead (s.term result) := by
  generalize lenEq : (s.terms xs).length = n
  induction n using Nat.strongRecOn generalizing xs ds result rank with
  | ind n ih =>
    have row := providers _ _ _ _ _ _ _ h
    cases row <;> expose_names
    case open_tele_nil =>
      rw [← lenEq, nilArray v (by apply ‹s.allStored .exprArray _›; simp) (by assumption)]
      simp
    case open_tele_snoc =>
      have present (id : Cell) (hi : id ∈ [t,cursor,pi,A,X,body,x,result,stripped]) :=
        ‹s.allStored .expr _› id hi
      have arr (id : Cell) (hi : id ∈ [p,xs,nil,args,block,params,ds,previousDomains]) :=
        ‹s.allStored .exprArray _› id hi
      have xsEq := snocArray v (arr xs (by simp)) ‹(s.exprArray xs).snoc = 1›
      rw [‹(s.exprArray xs).prev = p›, ‹(s.exprArray xs).entry = x›] at xsEq
      rw [xsEq, List.length_append, List.length_singleton] at lenEq
      have prev := ih _ (by omega : (s.terms p).length < n) (xs := p)
        (‹j.read (.openTele t block params 1 p previousDomains cursor premise0Rank)›.1) rfl
      have piEq := (v.expressions pi (present pi (by simp))).1
      simp only [Store.exprView, ‹(s.expr pi).kind = 6›] at piEq
      have xEq := (v.expressions x (present x (by simp))).1
      simp only [Store.exprView, ‹(s.expr x).kind = 1›] at xEq
      have argsEq := snocArray v (arr args (by simp)) ‹(s.exprArray args).snoc = 1›
      rw [‹(s.exprArray args).prev = nil›, ‹(s.exprArray args).entry = x›,
        nilArray v (arr nil (by simp)) ‹(s.exprArray nil).snoc = 0›] at argsEq
      have inst := decode _ _ _ _ ‹j.read (.inst body args 0 result)›.2
      have vars : ∀ z ∈ s.terms args, ∃ d a, z = .fvar d a := by
        intro z hz
        rw [argsEq] at hz
        simp only [List.nil_append,List.mem_singleton] at hz
        exact ⟨_,_,hz.trans xEq.2.1⟩
      have keep := openedArity inst vars
      have head := (openedHeads inst vars).2
      rw [‹(1 : Cell) = 1 → cursor = pi› rfl, piEq.2.2, ‹(s.expr pi).y = body›, arity, resultHead] at prev
      exact ⟨by omega, prev.2.trans head⟩

private theorem stripCount (names : Names) (index : Nat → Nat) (k : Nat) (e : Expr)
    (bound : k ≤ arity e) :
    ∃ ds rest, (term names index e).stripPis k = some (ds, term names index rest) ∧
      k + arity rest = arity e := by
  induction k generalizing e with
  | zero => exact ⟨[],e,rfl,Nat.zero_add _⟩
  | succ k ih =>
    cases e <;> simp only [arity] at bound <;> try omega
    case pi a b =>
      obtain ⟨ds,rest,hs,eq⟩ := ih b (by omega)
      exact ⟨term names index a :: ds,rest,by simp [term, ConLeche.Expr.stripPis,hs],by simp [arity]; omega⟩

private theorem fieldBodies (names : Names) (index : Nat → Nat) (parent : ConLeche.Name)
    (k i : Nat) (vs : List ConLeche.Expr) (e : Expr) (bound : k ≤ arity e) :
    ∃ bs, ConLeche.structProjBodiesGo parent vs k i (term names index e) = some bs := by
  induction k generalizing i vs e with
  | zero => exact ⟨[],rfl⟩
  | succ k ih =>
    cases e <;> simp only [arity] at bound <;> try omega
    case pi a b =>
      obtain ⟨bs,hs⟩ := ih (i + 1) (ConLeche.structProjArgP parent i :: vs) b (by omega)
      exact ⟨(term names index a).instantiateLift vs :: bs,by simp [term,ConLeche.structProjBodiesGo,hs]⟩

private theorem concatEq {a b out : List Expr} (h : Concat a b out) : out = a ++ b := by
  induction h <;> simp_all

-- Read the counts from the constructor's actual publication.  The family
-- row checks the shifted constructor's *raw* telescope. Consequently its
-- unshifted stored type supplies every projection body by substitution.
set_option maxHeartbeats 1500000 in
theorem familyCtorBodies {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (providers : OpenRows s j) (inst : ∀ e xs k out, j.inst e xs k out → Inst e xs k out)
    (linst : ∀ e us out, j.linst e us out → LInst e us out)
    {pubs : List Publication} (row : InductiveFamily s j pubs) {k np nf rank : Cell}
    (hit : (⟨1,.free,.ctorData k np nf rank⟩ : Publication) ∈ pubs)
    (names : Names) (parent : ConLeche.Name) :
    ∃ bs, ConLeche.structProjBodies parent np.val nf.val (term names id (s.term (s.slot k).ty)) = some bs ∧
      bs.size = nf.val ∧ ∀ i, i < nf.val → ∃ ds rest dom,
      (term names id (s.term (s.slot k).ty)).stripPis (np.val + i + 1) = some (ds,rest) ∧
      ds[np.val + i]? = some dom ∧ bs.getD i default = dom.instantiateLift
        (ConLeche.structProjPs np.val ++ (List.range i).map (ConLeche.structProjArgP parent)).reverse := by
  cases row <;> simp [MemberPublication.outputs] at hit
  case family_ctor =>
    expose_names
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hit
    have ⟨H,_⟩ := rawTelescope v providers inst ‹j.read (.openTele kShifted block params 1 fullFields fullDomains result premise3Rank)›.1
    have shift := shiftedArity (linst _ _ _ ‹j.read (.lInst (s.slot k).ty shifted kShifted)›.2)
    have cat := concatEq ‹j.read (.concat params fields fullFields)›.2
    have plen := (v.exprArrays params (‹s.allStored .exprArray _› _ (by simp))).2.1
    have flen := (v.exprArrays fields (‹s.allStored .exprArray _› _ (by simp))).2.1
    rw [cat, List.length_append, ← plen, ← flen] at H
    obtain ⟨ds,rest,hs,eq⟩ := stripCount names id (s.exprArray params).len.val
      (s.term (s.slot k).ty) (by omega)
    obtain ⟨out,hout⟩ := fieldBodies names id parent (s.exprArray fields).len.val 0
      (ConLeche.structProjPs (s.exprArray params).len.val).reverse rest (by omega)
    have bodies : ConLeche.structProjBodies parent (s.exprArray params).len.val
        (s.exprArray fields).len.val (term names id (s.term (s.slot k).ty)) = some out.toArray := by
      simp [ConLeche.structProjBodies, hs, hout]
    exact ⟨_,bodies,ConLeche.structProjBodies_spec bodies⟩

private theorem translatedHead {e : Expr} {c : Nat} (n : Names) (h : applicationHead e = some c) :
    ∃ us, (term n id e).getAppFn = .const (n.constant c) us := by
  induction e <;> simp [applicationHead] at h
  case const => subst c; exact ⟨_,rfl⟩
  case app f a ih _ => exact ih h

private theorem translatedResult {e : Expr} {c : Nat} (n : Names) (h : resultHead e = some c) :
    ∃ us, (term n id e).piResult.getAppFn = .const (n.constant c) us := by
  induction e <;> try solve | exact translatedHead n h
  case pi _ _ _ ih => exact ih h

private theorem spineResult {e head : Expr} {args : List Expr} (h : Spine e head args)
    {c : Nat} {us : List Level} (eq : head = .const c us) :
    applicationHead e = some c ∧ resultHead e = some c := by
  induction h with
  | spine_head => subst eq; exact ⟨rfl,rfl⟩
  | spine_app _ _ _ _ _ ih => exact ⟨(ih eq).1,(ih eq).1⟩

private theorem parentOfApp {e : Expr} {members ps : List Expr} {i ni : Nat} {us : List Level}
    (h : IndApp e members i us ps ni) :
    ∃ c vs, members[i]? = some (.const c vs) ∧ resultHead e = some c := by
  cases h
  exact ⟨_,_,lookupExpr (by assumption),(spineResult (by assumption) rfl).2⟩

set_option maxHeartbeats 1500000 in
theorem familyCtorParent {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (providers : OpenRows s j) (inst : ∀ e xs k out, j.inst e xs k out → Inst e xs k out)
    (linst : ∀ e us out, j.linst e us out → LInst e us out)
    {pubs : List Publication} (row : InductiveFamily s j pubs) {k np nf rank : Cell}
    (hit : (⟨1,.free,.ctorData k np nf rank⟩ : Publication) ∈ pubs)
    (names : Names) (ps : List ConLeche.Name) :
    ∃ family parent levels, j.available (.familyContext family) ∧ family.rank = rank ∧
      (s.terms family.block)[family.i.val]? = some (.const parent levels) ∧
      ConLeche.CtorWF (.ctorInfo
        ⟨names.constant k.val,ps,term names id (s.term (s.slot k).ty)⟩
        np.val nf.val (names.constant parent)) := by
  cases row <;> simp [MemberPublication.outputs] at hit
  case family_ctor =>
    expose_names
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hit
    obtain ⟨parent,levels,member,head⟩ := parentOfApp
      ‹j.read (.indApp result block i shifted params nidx)›.2
    have raw := (rawTelescope v providers inst
      ‹j.read (.openTele kShifted block params 1 fullFields fullDomains result premise3Rank)›.1).2
    have original := (shiftedHeads (linst _ _ _ ‹j.read (.lInst (s.slot k).ty shifted kShifted)›.2)).2
    obtain ⟨us,eq⟩ := translatedResult names ((original.trans raw).trans head)
    refine ⟨family,parent,levels,‹j.read (.familyContext family)›.1,by rw [‹family = _›],
      by simpa [‹family = _›] using member,ConLeche.CtorWF.of_head eq⟩

end VLean.AdmissionSoundness
