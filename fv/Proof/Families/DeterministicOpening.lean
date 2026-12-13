import Proof.TermAdmission.ReservedTelescope
import Proof.Families.Binders

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission

private theorem constantView (names : Names) (index : Nat → Nat) {e : Expr}
    {k : ConLeche.Name} {us : List ConLeche.Level} (eq : term names index e = .const k us) :
    ∃ c levels, e = .const c levels ∧ names.constant c = k := by
  cases e <;> simp only [term,reduceCtorEq] at eq
  next c levels =>
    exact ⟨c,levels,rfl,(ConLeche.Expr.const.inj eq).1⟩

/-- Annotation stripping is deterministic after translation when the same
resolvable wrapper names have the same arity. -/
theorem Strips.translateUnique {ann ann' : Nat → Option Nat} {n n' : Names} {r r' : Nat → Nat}
    (wrappers : ∀ c c', n.constant c = n'.constant c' → ann c = ann' c')
    {e a f b : Expr} (left : Strips ann e a) (right : Strips ann' f b)
    (same : term n r e = term n' r' f) : term n r a = term n' r' b := by
  have pair {e f x y : Expr} {xs ys : List Expr} (sp : Spine e x xs) (sq : Spine f y ys)
      (same : term n r e = term n' r' f) :
      term n r x = term n' r' y ∧ xs.map (term n r) = ys.map (term n' r') := by
    obtain ⟨h,hs⟩ := spineAgreement n r _ _ _ sp
    obtain ⟨g,gs⟩ := spineAgreement n' r' _ _ _ sq
    rw [same] at h hs
    exact ⟨h.symm.trans g,hs.symm.trans gs⟩
  have len {xs ys : List Expr} (eq : xs.map (term n r) = ys.map (term n' r')) : xs.length = ys.length := by
    simpa only [List.length_map] using congrArg List.length eq
  induction left generalizing f b with
  | keep sp no =>
    cases right with
    | keep => exact same
    | wrapper sq ar _ =>
      obtain ⟨head,args⟩ := pair sp sq same
      obtain ⟨_,_,rfl,name⟩ := constantView n r head
      exact (no _ _ rfl ((wrappers _ _ name).trans (ar.trans (congrArg some (len args).symm)))).elim
  | wrapper sp ar _ ih =>
    cases right with
    | keep sq no =>
      obtain ⟨head,args⟩ := pair sp sq same
      obtain ⟨_,_,rfl,name⟩ := constantView n' r' head.symm
      exact (no _ _ rfl ((wrappers _ _ name.symm).symm.trans (ar.trans (congrArg some (len args))))).elim
    | wrapper sq _ inner =>
      obtain ⟨_,args⟩ := pair sp sq same
      exact ih inner (List.cons.inj args).1

/-- Given matching binder positions and shared parameters, the raw
openings have the same translated domains, annotations and terminal. -/
theorem Opens.translateUnique {G H : Context} {ann ann' : Nat → Option Nat} {n n' : Names} {r r' : Nat → Nat}
    (wrappers : ∀ c c', n.constant c = n'.constant c' → ann c = ann' c')
    {p : Nat} {e f z z' : Expr} {xs ys ds es : List Expr}
    (left : Opens ann G true p e xs ds z) (right : Opens ann' H true p f ys es z')
    (same : term n r e = term n' r' f)
    (positions : xs.map (r ∘ localDepth) = ys.map (r' ∘ localDepth))
    (shared : (xs.take p).map (term n r) = (ys.take p).map (term n' r')) :
    xs.map (term n r) = ys.map (term n' r') ∧
      ds.map (term n r) = es.map (term n' r') ∧ term n r z = term n' r' z' := by
  induction left generalizing f z' ys es with
  | nil _ _ =>
    cases right with
    | nil => exact ⟨rfl,rfl,same⟩
    | pi => cases positions
  | @pi e A X B body z d p xs ds head strip _ _ _ _ _ inst tail ih =>
    rcases head with h | ⟨bad,_⟩
    · subst e
      cases right with
      | nil => cases positions
      | @pi f C Y D body' z' d' _ ys es head' strip' _ _ _ _ _ inst' tail' =>
        rcases head' with h | ⟨bad,_⟩
        · subst f
          have piEq := ConLeche.Expr.forallE.inj same
          have keys := List.cons.inj positions
          have var : term n r (.fvar d X) = term n' r' (.fvar d' Y) := by
            cases p with
            | zero =>
              change ConLeche.Expr.fvar (r d) (term n r X) = .fvar (r' d') (term n' r' Y)
              rw [show r d = r' d' from keys.1,
                (strip rfl).translateUnique wrappers (strip' rfl) piEq.1]
            | succ p => exact (List.cons.inj shared).1
          have tailSame : (xs.take (p-1)).map (term n r) = (ys.take (p-1)).map (term n' r') := by
            cases p with
            | zero => rfl
            | succ p => exact (List.cons.inj shared).2
          have opened : term n r body = term n' r' body' := by
            rw [instOne inst n r,instOne inst' n' r',piEq.2,var]
          obtain ⟨vs,domains,terminal⟩ := ih tail' opened keys.2 tailSame
          simp only [List.map_cons,var,vs,piEq.1,domains,terminal,and_self]
        · contradiction
    · contradiction

/-- A syntactic former spine fixes its number of binders and its terminal
sort even when the opening rule allows reduction at each cursor. -/
theorem Opens.sortSpine {ann Γ raw shared e xs ds z arity u v}
    (opening : Opens ann Γ raw shared e xs ds z) (shape : PiTail e arity (.sort u))
    (endSort : Reduces Γ z (.sort v)) : arity = xs.length ∧ u = v := by
  induction opening generalizing arity with
  | nil e _ =>
    cases shape with
    | pi_tail_nil =>
      rcases endSort with h | red
      · exact ⟨rfl,Expr.sort.inj h⟩
      · exact (Core.Examples.Inversion.noSort red).elim
    | pi_tail_step =>
      rcases endSort with h | red
      · cases h
      · exact (noPiRed red).elim
  | @pi e A X B body z d shared xs ds head _ _ _ _ _ _ inst tail ih =>
    have eq : e = .pi A B := by
      rcases head with h | ⟨_,red⟩
      · exact h
      · cases shape with
        | pi_tail_nil => exact (Core.Examples.Inversion.noSort red).elim
        | pi_tail_step => exact (noPiRed red).elim
    subst e
    cases shape with
    | pi_tail_step _ _ _ _ rest =>
      obtain ⟨h,rfl⟩ := ih (piTailSubst rest inst) endSort
      exact ⟨congrArg (· + 1) h,rfl⟩

private theorem openedNonPi {e out A : Expr} {d k : Nat}
    (h : Inst e [.fvar d A] k out) (shape : e.isPi = false) : out.isPi = false := by
  cases h with
  | inst_skip => exact shape
  | inst_var =>
    rename_i entry
    have same := List.mem_singleton.mp (List.mem_of_getElem? (lookupExpr entry))
    rw [same]; rfl
  | inst_pi => cases shape
  | inst_pi_skip_domain => cases shape
  | _ => rfl

private theorem rawSpineSubst {t out endTy A : Expr} {p d k : Nat}
    (tail : PiTail t p endTy) (h : Inst t [.fvar d A] k out) (nonPi : endTy.isPi = false) :
    ∃ endTy', PiTail out p endTy' ∧ endTy'.isPi = false := by
  induction tail generalizing out k with
  | pi_tail_nil => exact ⟨_,.pi_tail_nil _,openedNonPi h nonPi⟩
  | pi_tail_step _ _ _ _ prev ih =>
    cases h with
    | inst_skip => exact ⟨_,.pi_tail_step _ _ _ _ prev,nonPi⟩
    | inst_pi | inst_pi_skip_domain =>
      obtain ⟨_,remaining,last⟩ := ih (by assumption) nonPi
      exact ⟨_,.pi_tail_step _ _ _ _ remaining,last⟩

/-- Raw opening cannot add or drop binders at the end of a constructor
telescope whose terminal is an application of the former. -/
theorem Opens.rawLength {ann Γ shared t xs ds z count endTy}
    (h : Opens ann Γ true shared t xs ds z) (shape : PiTail t count endTy)
    (last : endTy.isPi = false) (result : z.isPi = false) : xs.length = count := by
  induction h generalizing count endTy with
  | nil _ _ =>
    cases shape with
    | pi_tail_nil => rfl
    | pi_tail_step => contradiction
  | @pi t A X B body z d shared xs ds head _ _ _ _ _ _ inst tail ih =>
    have eq : t = .pi A B := head.resolve_right (fun h => by cases h.1)
    subst t
    cases shape with
    | pi_tail_nil => contradiction
    | pi_tail_step _ _ _ _ previous =>
      obtain ⟨_,next,nonPi⟩ := rawSpineSubst previous inst last
      exact congrArg (· + 1) (ih next nonPi result)

private theorem shiftNonPi {e out : Expr} {us : List Level} (shift : LInst e us out) (shape : e.isPi = false) :
    out.isPi = false := by
  cases shift <;> first | exact shape | rfl | cases shape

/-- Level instantiation preserves the number of binders in a raw type. -/
theorem PiTail.shiftRaw {t out endTy : Expr} {n : Nat} {us : List Level}
    (tail : PiTail t n endTy) (shift : LInst t us out) (nonPi : endTy.isPi = false) :
    ∃ endTy', PiTail out n endTy' ∧ endTy'.isPi = false := by
  induction tail generalizing out with
  | pi_tail_nil => exact ⟨_,.pi_tail_nil _,shiftNonPi shift nonPi⟩
  | pi_tail_step _ _ _ _ prev ih =>
    cases shift with
    | linst_skip => exact ⟨_,.pi_tail_step _ _ _ _ prev,nonPi⟩
    | linst_pi =>
      obtain ⟨_,next,last⟩ := ih (by assumption) nonPi
      exact ⟨_,.pi_tail_step _ _ _ _ next,last⟩

theorem appsNotPi {e : Expr} (head : e.isPi = false) (xs : List Expr) : (apps e xs).isPi = false := by
  induction xs generalizing e with
  | nil => exact head
  | cons x xs ih => exact ih (e := .app e x) rfl

end VLean.Core.Families
