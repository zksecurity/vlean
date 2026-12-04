import Proof.AdmissionSoundness.RuleBinders
import Proof.CoreSoundness.Recursor
import ConLeche.Kernel.Inductives.GenRec

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules

-- The zero-recursion FamilyHyps message has only the nil and plain providers.
-- The array shortens at every plain step, independently of the provider ranks.
def PlainHypsRows (s : Store) (j : Inputs s) : Prop :=
  ∀ b r p u pre ms d fs ds hs cs rank,
    let f := Fact.familyHyps b r p u pre ms d fs ds hs cs 0 rank
    j.available f → InductiveFamily s j [⟨1,.free,f⟩]

theorem plainHyps {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (providers : PlainHypsRows s j) {b r p u pre ms d fs ds hs cs rank : Cell}
    (read : j.available (.familyHyps b r p u pre ms d fs ds hs cs 0 rank)) :
    s.terms hs = [] ∧ s.terms cs = [] := by
  generalize he : (s.terms fs).length = n
  induction n using Nat.strongRecOn generalizing fs ds rank with
  | ind n ih =>
    have row := providers _ _ _ _ _ _ _ _ _ _ _ _ read
    cases row <;> expose_names
    case family_hyps_nil =>
      constructor <;> apply nilArray v <;> first | assumption | apply ‹s.allStored .exprArray _›; simp
    case family_hyps_plain =>
      have snoc := snocArray v (xs := fs) (by apply ‹s.allStored .exprArray _›; simp) (by assumption)
      rw [‹(s.exprArray fs).prev = previousFields›] at snoc
      rw [snoc,List.length_append,List.length_singleton] at he
      exact ih _ (by omega : (s.terms previousFields).length < n)
        (‹j.read (.familyHyps ..)›.1) rfl

-- The row orders its free variables by depth. Closing at those actual depths
-- also covers witnesses that leave gaps between their local identifiers.
def closeAt (names : Names) (index : Nat → Nat) (xs : List Expr) (body : ConLeche.Expr) :
    ConLeche.Expr :=
  xs.foldr (fun x rest => match x with
    | .fvar d a => .lam (term names index a) (rest.abstract1 (index d) 0)
    | _ => rest) body

-- In the generator's consecutive indexing this is precisely classGenRule’s
-- closeLams operation, including closure inside the domains of inner binders.
theorem closeAt_generated (names : Names) (index : Nat → Nat) (xs : List Expr)
    (doms : List ConLeche.Expr) (start : Nat) (body : ConLeche.Expr)
    (len : xs.length = doms.length)
    (atIndex : ∀ i x, xs[i]? = some x → ∃ d a, x = .fvar d a ∧ index d = start+i ∧
      doms[i]? = some (term names index a)) :
    closeAt names index xs body = ConLeche.closeLams doms start body := by
  induction xs generalizing doms start with
  | nil => cases doms <;> simp_all [closeAt,ConLeche.closeLams]
  | cons x xs ih =>
    cases doms with
    | nil => simp at len
    | cons h ds =>
      obtain ⟨d,a,rfl,id,eq⟩ := atIndex 0 x rfl
      simp only [Nat.add_zero] at id
      obtain rfl := Option.some.inj eq
      have tail := ih ds (start+1) (by simpa using len) fun i y hy => by
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using atIndex (i+1) y hy
      simpa only [closeAt,List.foldr_cons,ConLeche.closeLams,id] using
        congrArg (fun e : ConLeche.Expr => ConLeche.Expr.lam (term names index a) (e.abstract1 start 0)) tail

-- Every lambda prefix consumed by CloseLam has a closed input. In the
-- preceding step that input is a lambda, so its domain is bounded too.
theorem closeLamBounds {abs} {e out : Expr} {xs : List Expr} (row : CloseLam abs e xs out) :
    e.lbr = 0 ∧ ∀ d a, .fvar d a ∈ xs → a.lbr = 0 := by
  induction row with
  | close_lam_nil => exact ⟨by assumption,by simp⟩
  | close_lam_snoc e ty body out d p _ _ _ src _ ih =>
    refine ⟨src,?_⟩
    intro k a h
    rcases List.mem_append.mp h with prev | last
    · exact ih.2 _ _ prev
    · obtain ⟨rfl,rfl⟩ := Expr.fvar.inj (List.mem_singleton.mp last)
      have bound := ih.1
      change max a.lbr (body.lbr - 1) = 0 at bound
      omega

theorem closeEq {abs} {e out : Expr} {xs : List Expr}
    (decode : ∀ a s d k b, abs a s d k b → Abs a s d k b)
    (row : CloseLam abs e xs out) (names : Names) (index : Nat → Nat)
    (inj : Function.Injective index) :
    term names index out = closeAt names index xs (term names index e) := by
  induction row with
  | close_lam_nil => rfl
  | close_lam_snoc e ty body out d p bound ab _ _ _ ih =>
    rw [ih]
    simp only [closeAt,List.foldr_append,List.foldr_cons,List.foldr_nil,term]
    rw [abstractMapped names (decode _ _ _ _ _ ab) index bound (fun _ lt eq => (Nat.ne_of_lt lt) (inj eq))]

theorem appsEq {e out : Expr} {xs : List Expr} (row : Apps e xs out) :
    out = xs.foldl Expr.app e := by induction row <;> simp_all

theorem concatList {xs ys out : List Expr} (row : Concat xs ys out) :
    out = xs ++ ys := by induction row <;> simp_all

-- Read the minor and its argument list from the row that supplied the public
-- equation. At a nonrecursive constructor the hypothesis fold contributes no
-- extra arguments. This identifies the open body under every stored lambda.
set_option maxHeartbeats 1500000 in
theorem familyRuleExpression {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (providers : PlainHypsRows s j) (decode : ∀ a xs d k b, j.abs a xs d k b → Abs a xs d k b)
    {pubs : List Publication} (row : InductiveFamily s j pubs) {r idx k nf rhs rank : Cell}
    (published : (⟨1,.fixed,.interfaceRule rank r idx k nf rhs⟩ : Publication) ∈ pubs)
    (names : Names) (index : Nat → Nat) (inj : Function.Injective index) :
    ∃ family fields minor calls,
      j.available (.familyContext family) ∧ family.recursor = r ∧ family.rank = rank ∧
      (s.terms fields).length = nf.val ∧
      (s.terms family.minors)[(family.offset + idx).val]? = some (s.term minor) ∧
      ((∀ n ax rec er nl spec rules,
        (⟨1,.free,.familyChain family n ax rec er nl spec rules⟩ : Publication) ∈ pubs → rec = 0) →
        s.terms calls = []) ∧
      term names index (s.term rhs) =
        closeAt names index (s.terms family.pre ++ s.terms fields)
          (ConLeche.Expr.mkAppN (term names index (s.term minor))
            ((s.terms fields ++ s.terms calls).map (term names index))) := by
  cases row <;> simp [MemberPublication.outputs] at published
  case family_ctor =>
    expose_names
    obtain ⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩ := published
    refine ⟨family,fields,minor,calls,‹j.read (.familyContext family)›.1,
      by rw [‹family = _›],by rw [‹family = _›],
      ((v.exprArrays fields (by apply ‹s.allStored .exprArray _›; simp)).2.1).symm,?_,?_,?_⟩
    · simpa only [‹family = _›] using lookupExpr ‹j.read (.get minors (offset + idx) minor)›.2
    · intro chain
      have zero := chain (idx+1) memberAxioms (bitOr prevRecursive isRec) (prevErasable*erasable)
        (prevNullary * bit ((s.exprArray fields).len = 0)) nextSpec nextRules (by simp)
      have noRec : isRec = 0 := by
        rcases ‹IsBit prevRecursive› with h | h <;> rcases ‹IsBit isRec› with eq | eq <;>
          first | exact eq | simp +decide [bitOr,h,eq] at zero
      have read := ‹j.read (.familyHyps ..)›.1
      rw [noRec] at read
      exact (plainHyps v providers read).2
    · rw [‹family = _›]
      have h := closeEq decode ‹j.read (.closeLam rhsTail rhsBinders rhs)›.2 names index inj
      rw [concatList ‹j.read (.concat pre fields rhsBinders)›.2,
        appsEq ‹j.read (.apps rhsBody calls rhsTail)›.2,
        appsEq ‹j.read (.apps minor fields rhsBody)›.2, ← List.foldl_append,
        RecursorProof.translateApps] at h
      exact h

end VLean.AdmissionSoundness
