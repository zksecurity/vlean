/- A reference telescope needs only its syntax. Ordinary admission checks
the types, sorts and scopes of its locals separately. The reference can
choose canonical depths and does not have to replay those judgments. -/
import Proof.Families.DeterministicOpening
import Proof.Families.ExampleTyping

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission

/-- The syntax read by deterministic raw family opening. -/
inductive RawOpening (ann : Nat → Option Nat) : Nat → Expr → List Expr → List Expr → Expr → Prop
  | nil (t : Expr) : RawOpening ann 0 t [] [] t
  | pi {A B X opened z : Expr} {d shared : Nat} {xs ds : List Expr}
      (strip : shared = 0 → Strips ann A X)
      (inst : Inst B [.fvar d X] 0 opened)
      (tail : RawOpening ann (shared-1) opened xs ds z) :
      RawOpening ann shared (.pi A B) (.fvar d X :: xs) (A :: ds) z

theorem Opens.rawOpening {ann : Nat → Option Nat} {G : Context} {k : Nat}
    {e z : Expr} {xs ds : List Expr} (h : Opens ann G true k e xs ds z) :
    RawOpening ann k e xs ds z := by
  induction h with
  | nil t _ => exact .nil t
  | pi head strip _ _ _ _ _ inst _ ih =>
    rcases head with rfl | ⟨error,_⟩
    · exact .pi strip inst ih
    · contradiction

/-- Align an admitted telescope with a syntax-only reference. -/
theorem RawOpening.translateUnique {ann ann' : Nat → Option Nat} {n n' : Names} {r r' : Nat → Nat}
    (wrappers : ∀ c c', n.constant c = n'.constant c' → ann c = ann' c')
    {p : Nat} {e f z z' : Expr} {xs ys ds es : List Expr}
    (left : RawOpening ann p e xs ds z) (right : RawOpening ann' p f ys es z')
    (same : term n r e = term n' r' f)
    (positions : xs.map (r ∘ localDepth) = ys.map (r' ∘ localDepth))
    (shared : (xs.take p).map (term n r) = (ys.take p).map (term n' r')) :
    xs.map (term n r) = ys.map (term n' r') ∧
      ds.map (term n r) = es.map (term n' r') ∧ term n r z = term n' r' z' := by
  induction left generalizing f z' ys es with
  | nil =>
    cases right with
    | nil => exact ⟨rfl,rfl,same⟩
    | pi => cases positions
  | @pi A B X body z d p xs ds strip inst tail ih =>
    cases right with
    | nil => cases positions
    | @pi C D Y body' z' d' _ ys es strip' inst' tail' =>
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

private def spineParts : Expr → Expr × List Expr
  | .app f a => let (head,args) := spineParts f; (head,args ++ [a])
  | e => (e,[])

private theorem spineParts_reads (e : Expr) : Spine e (spineParts e).1 (spineParts e).2 := by
  induction e <;> try exact .spine_head _ (fun _ _ h => nomatch h)
  case app f a ih _ => exact .spine_app _ _ _ _ ih

/-- Compute wrapper stripping from the finite reference expression. Fuel
failure rejects a proposed reference, not a source history. -/
def referenceStrip (ann : Nat → Option Nat) : Nat → Expr → Option Expr
  | 0, _ => none
  | k+1, e =>
    match spineParts e with
    | (.const c _,x :: xs) =>
      if ann c = some (xs.length+1) then referenceStrip ann k x else some e
    | _ => some e

theorem referenceStrip_sound {ann : Nat → Option Nat} (nonzero : ∀ c, ann c ≠ some 0)
    {fuel : Nat} {e y : Expr} (hit : referenceStrip ann fuel e = some y) :
    Strips ann e y := by
  induction fuel generalizing e y with
  | zero => contradiction
  | succ k ih =>
    have sp := spineParts_reads e
    generalize q : spineParts e = pair at sp hit
    obtain ⟨hd,xs⟩ := pair
    change Spine e hd xs at sp
    cases hd <;> cases xs <;> simp only [referenceStrip,q] at hit
    all_goals first
    | rename_i c us x xs
      by_cases arity : ann c = some (xs.length+1)
      · rw [ite_eq_left arity] at hit
        exact .wrapper sp arity (ih hit)
      · rw [ite_eq_right arity] at hit
        obtain rfl := Option.some.inj hit
        exact .keep sp (fun _ _ same => by cases same; exact arity)
    | obtain rfl := Option.some.inj hit
      exact .keep sp (by
        intro c us eq
        cases eq <;> exact nonzero _)

structure ReferenceOpening where
  vars : List Expr
  domains : List Expr
  terminal : Expr

/-- Open a fixed number of binders with fresh successive depths. Shared
parameters are the actual opened variables, not a renormalized copy. -/
def referenceOpen (strip : Expr → Option Expr) : Nat → Nat → List Expr → Expr → Option ReferenceOpening
  | 0, _, [], e => some ⟨[],[],e⟩
  | 0, _, _ :: _, _ => none
  | n+1, d, params, .pi A B => do
    let x ← match params with
      | [] => (strip A).map (.fvar d)
      | x :: _ => some x
    match x with
    | .fvar _ _ =>
      if x.lbr = 0 ∧ B.lbr ≤ 1 then
        (referenceOpen strip n (d+1) params.tail (Example.plug [x] 0 B)).map
          (fun opened => ⟨x :: opened.vars,A :: opened.domains,opened.terminal⟩)
      else none
    | _ => none
  | _+1, _, _, _ => none

/-- The reference checker builds the same raw opening evidence as the
syntax component of an admitted frame. -/
theorem referenceOpen_sound {ann : Nat → Option Nat} {strip : Expr → Option Expr}
    (correct : ∀ a x, strip a = some x → Strips ann a x) {count d : Nat} {params : List Expr}
    {e : Expr} {o : ReferenceOpening} (success : referenceOpen strip count d params e = some o) :
    RawOpening ann params.length e o.vars o.domains o.terminal := by
  induction count generalizing d params e o with
  | zero =>
    cases params with
    | nil =>
      have eq : ReferenceOpening.mk [] [] e = o := Option.some.inj success
      subst o
      exact .nil _
    | cons => contradiction
  | succ k ih =>
    cases e <;> try contradiction
    rename_i A B
    cases params with
    | nil =>
      cases hit : strip A with
      | none => simp [referenceOpen,hit] at success
      | some X =>
        simp only [referenceOpen,hit,Option.map_some,Option.bind_eq_bind,Option.bind_some,List.tail_nil] at success
        split at success
        next bounds =>
          obtain ⟨opened,read,rfl⟩ := Option.map_eq_some_iff.mp success
          have inst := Example.plugCorrect [.fvar d X]
            (by simp [arrayLbr,bounds.1]) B 0 (by simpa using bounds.2)
          exact .pi (fun _ => correct A X hit) inst (ih read)
        next => contradiction
    | cons x xs =>
      cases x <;> try contradiction
      rename_i i X
      change (if (Expr.fvar i X).lbr = 0 ∧ B.lbr ≤ 1 then _ else _) = _ at success
      split at success
      next bounds =>
        obtain ⟨opened,read,rfl⟩ := Option.map_eq_some_iff.mp success
        have inst := Example.plugCorrect [.fvar i X]
          (by simp [arrayLbr,bounds.1]) B 0 (by simpa using bounds.2)
        exact .pi (fun h => nomatch h) inst (ih read)
      next => contradiction

/-- The selected depths are precisely the old parameter depths followed
by consecutive fresh depths. This makes the reference renaming explicit. -/
theorem referenceOpen_positions {strip : Expr → Option Expr} {count d : Nat} {params : List Expr}
    {e : Expr} {o : ReferenceOpening} (success : referenceOpen strip count d params e = some o) :
    o.vars.map localDepth = params.map localDepth ++ List.range' (d+params.length) (count-params.length) := by
  induction count generalizing d params e o with
  | zero =>
    cases params with
    | nil =>
      have eq : ReferenceOpening.mk [] [] e = o := Option.some.inj success
      subst o
      rfl
    | cons => contradiction
  | succ k ih =>
    cases e <;> try contradiction
    rename_i A B
    cases params with
    | nil =>
      cases hit : strip A with
      | none => simp [referenceOpen,hit] at success
      | some X =>
        simp only [referenceOpen,hit,Option.map_some,Option.bind_eq_bind,Option.bind_some,List.tail_nil] at success
        split at success
        next bounds =>
          obtain ⟨opened,read,rfl⟩ := Option.map_eq_some_iff.mp success
          have rest := ih read
          simp only [List.map_nil,List.length_nil,Nat.add_zero,Nat.sub_zero,List.nil_append] at rest
          simp only [List.map_cons,localDepth,List.map_nil,List.length_nil,Nat.add_zero,Nat.sub_zero,
            List.nil_append,List.range'_succ,rest]
        next => contradiction
    | cons x xs =>
      cases x <;> try contradiction
      rename_i i X
      change (if (Expr.fvar i X).lbr = 0 ∧ B.lbr ≤ 1 then _ else _) = _ at success
      split at success
      next bounds =>
        obtain ⟨opened,read,rfl⟩ := Option.map_eq_some_iff.mp success
        have rest := ih read
        have start : d + 1 + xs.length = d + (xs.length + 1) := by omega
        simp only [List.map_cons,List.cons_append,List.length_cons,Nat.succ_sub_succ_eq_sub,
          localDepth,rest,List.tail_cons,start]
      next => contradiction

end VLean.Core.Families
