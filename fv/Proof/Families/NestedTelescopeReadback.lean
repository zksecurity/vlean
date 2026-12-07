import Spec.Rules.Families.NestedAgreement
import Proof.CoreSoundness.Substitution
import Proof.Families.RuleBinders
import ConLeche.Verify.InstList
import Proof.CoreSoundness.Recursor

set_option autoImplicit false
namespace VLean.Core.Families.Nested
open VLean.CoreSoundness
open VLean.TermAdmission (OpensLambdas openRuleBinders)

/-- Opening the constructor's parameter binders one by one in the public
walk is the private specializer's bulk substitution on the peeled body.
This statement does not compare the two level-instantiation policies. -/
theorem instPisWith_of_stripPis (args : List ConLeche.Expr) :
    ∀ {e tail : ConLeche.Expr} {ds : List ConLeche.Expr},
      e.stripPis args.length = some (ds,tail) →
      ConLeche.instPisWith args e = some (tail.instantiateList args.reverse) := by
  induction args with
  | nil =>
    intro e tail ds h
    simp only [List.length_nil,ConLeche.Expr.stripPis,Option.some.injEq,Prod.mk.injEq] at h
    simp [ConLeche.instPisWith,← h.2,ConLeche.Expr.instantiateList_nil]
  | cons a args ih =>
    intro e tail ds h
    cases e <;> try contradiction
    case forallE A B =>
      simp only [List.length_cons,ConLeche.Expr.stripPis] at h
      obtain ⟨⟨doms,z⟩,s,eq⟩ := Option.map_eq_some_iff.mp h
      have tailEq : z = tail := congrArg Prod.snd eq
      subst z
      have b : ((B.instantiate1 a).stripPis args.length).isSome = true :=
        ConLeche.Expr.stripPis_instantiate1_isSome args.length 0 (by rw [s]; rfl)
      obtain ⟨⟨newDoms,newTail⟩,newSpine⟩ := Option.isSome_iff_exists.mp b
      have tailInst := (ConLeche.Expr.stripPis_instantiate1_eq args.length 0 s newSpine).1
      rw [ConLeche.instPisWith,ih newSpine,tailInst,List.reverse_cons,
        ConLeche.Expr.instantiateList_append_one,List.length_reverse]

private theorem piTail_strip {e tail : Expr} {count : Nat} (h : PiTail e count tail) (n : Names) :
    ∃ ds, (term n id e).stripPis count = some (ds,term n id tail) := by
  induction h with
  | pi_tail_nil => exact ⟨[],rfl⟩
  | pi_tail_step A _ _ _ _ ih =>
    obtain ⟨ds,h⟩ := ih
    exact ⟨term n id A :: ds,by simp [term,ConLeche.Expr.stripPis,h]⟩

/-- The private level-shifted template instantiates by the same Pi reader
the public positivity walk uses, before the latter abstracts any frames.
The result is the opened body that the private specializer then closes
over the new block's parameters. -/
theorem Specialize.publicPiRead {type out : Expr} {levels : List Level} {args params : List Expr}
    (h : Specialize type levels args params out) (n : Names) :
    ∃ shifted body : Expr, LInstS type levels shifted ∧
      ConLeche.instPisWith (args.map (term n id)) (term n id shifted) = some (term n id body) ∧
      ClosePi Abs body params out := by
  obtain ⟨shifted,tail,body,univ,pis,sub,closed⟩ := h
  obtain ⟨ds,read⟩ := piTail_strip pis n
  refine ⟨shifted,body,univ,?_,closed⟩
  have opening := instPisWith_of_stripPis (args.map (term n id))
    (by simpa only [List.length_map] using read)
  rw [opening,substitutionAgreement n id tail body args.reverse 0 sub,List.map_reverse]

/-- In contrast to the simplifying specialization, a literal copy reads
back at exactly the level syntax used by the public constructor walk. -/
theorem LiteralCopy.publicPiRead {c : Compiler} {a : Auxiliary} {k : Nat}
    (h : LiteralCopy c a k) (n : Names) :
    ∃ old raw levels args params body, a.source.ctors[k]? = some old ∧
      a.rawCtors[k]? = some raw ∧ CloseLam Abs (apps (.const a.source.former.index levels) args) params a.recipe ∧
      ClosePi Abs body params raw ∧
      ∀ ps : List ConLeche.Name, ps.Nodup → levels.length = ps.length →
        ConLeche.instPisWith (args.map (term n id))
          ((term (declarationNames n ps) id old.type).instantiateLevelParams ps (levels.map (level n))) =
            some (term n id body) := by
  obtain ⟨old,raw,levels,args,params,shifted,tail,body,oldAt,rawAt,_,_,recipe,univ,pis,sub,closed⟩ := h
  refine ⟨old,raw,levels,args,params,body,oldAt,rawAt,recipe,closed,?_⟩
  intro ps nd arity
  obtain ⟨ds,read⟩ := piTail_strip pis n
  have opening := instPisWith_of_stripPis (args.map (term n id))
    (by simpa only [List.length_map] using read)
  rw [← plainView n id ps levels nd arity univ,opening,
    substitutionAgreement n id tail body args.reverse 0 sub,List.map_reverse]

private theorem lamTail_strip {e tail : Expr} {count : Nat} (h : LamTail e count tail) (n : Names) :
    ∃ ds, (term n id e).stripLams count = some (ds,term n id tail) := by
  induction h with
  | lam_tail_nil => exact ⟨[],rfl⟩
  | lam_tail_step A _ _ _ _ ih =>
    obtain ⟨ds,h⟩ := ih
    exact ⟨term n id A :: ds,by simp [term,ConLeche.Expr.stripLams,h]⟩

private theorem openedLambdas_body {args : List ConLeche.Expr} {e opened : ConLeche.Expr}
    (h : OpensLambdas args e opened) :
    ∀ {ds tail}, e.stripLams args.length = some (ds,tail) →
      opened = tail.instantiateList args.reverse := by
  induction h with
  | nil e =>
    intro ds tail h
    simp only [List.length_nil,ConLeche.Expr.stripLams,Option.some.injEq,Prod.mk.injEq] at h
    simp [← h.2,ConLeche.Expr.instantiateList_nil]
  | @cons args B opened A i next ih =>
    intro ds tail h
    simp only [List.length_cons,ConLeche.Expr.stripLams] at h
    obtain ⟨⟨doms,z⟩,s,eq⟩ := Option.map_eq_some_iff.mp h
    have tailEq : z = tail := congrArg Prod.snd eq
    subst z
    have b : ((B.instantiate1 (.fvar i A)).stripLams args.length).isSome = true :=
      ConLeche.Expr.stripLams_instantiate1_isSome args.length 0 (by rw [s]; rfl)
    obtain ⟨⟨newDoms,newTail⟩,newSpine⟩ := Option.isSome_iff_exists.mp b
    have tailInst := (ConLeche.Expr.stripLams_instantiate1_eq args.length 0 s newSpine).1
    rw [ih newSpine,tailInst,List.reverse_cons,ConLeche.Expr.instantiateList_append_one,List.length_reverse]

/-- Read the actual container key at any visit. A hit can use the copy's
original abstraction or a later `Expand.reuse` abstraction with the same
peeled key. The binders' annotations are not used in reopening the key. -/
theorem openedKeyRead {recipe key : Expr} {slot : Nat} {us : List Level}
    {args params : List Expr}
    (close : CloseLam Abs (apps (.const slot us) args) params recipe)
    (tail : LamTail recipe params.length key) (n : Names) :
    (term n id key).instantiateList (params.map (term n id)).reverse =
      ConLeche.Expr.mkAppN (.const (n.constant slot) (us.map (level n))) (args.map (term n id)) := by
  obtain ⟨ds,h⟩ := lamTail_strip tail n
  have opening := openRuleBinders close n
  have keyRead := openedLambdas_body opening (by simpa only [List.length_map] using h)
  rw [← keyRead]
  exact RecursorProof.translateApps n id args (.const slot us)

end VLean.Core.Families.Nested
