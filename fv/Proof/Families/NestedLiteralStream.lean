import ConLeche.Verify.Inductives.StreamRecsInv

/-!
Literal comparisons suffice for the stream-comparison stage.  The
generator still has to be identified independently: the hypotheses here
are equalities of types, rules and finite binder readings, not runs of
inference or definitional equality.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedLiteralStream
open ConLeche

inductive Pairs {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Pairs R [] []
  | cons {a b as bs} (head : R a b) (tail : Pairs R as bs) : Pairs R (a :: as) (b :: bs)

structure RuleLiteral (rP : Nat) (r : RecRule) (g : Expr) : Prop where
  rhs : r.rhs = g
  binders : (r.rhs.stripLams (rP + r.nfields)).isSome = true

structure RecLiteral (rc : RecShape) (g : ConstantVal × TargetMajor × List Expr) : Prop where
  type : rc.cvR.type = g.1.type
  shape : rc.rules.map (fun r => (r.ctor,r.nfields)) =
    g.2.1.ctors.map (fun c => (c.1.name,c.2))
  major : streamNestedOk rc.cvR.type rc.mI rc.rP (generatedFire g.2.1 rc.rP) = true
  rules : Pairs (RuleLiteral rc.rP) rc.rules g.2.2

theorem ruleBinds_of_literal {rec : Name} {rP : Nat} {r : RecRule} {g : Expr}
    (h : RuleLiteral rP r g) : ruleBinds (m := CheckM) rec rP r = .ok () := by
  simp [ruleBinds,h.binders,pure,Except.pure]

theorem streamRulesShape_of_literal {rec : Name} :
    ∀ (rs : List RecRule) (cs : List (ConstantVal × Nat)),
      rs.map (fun r => (r.ctor,r.nfields)) = cs.map (fun c => (c.1.name,c.2)) →
      streamRulesShape (m := CheckM) rec rs cs = .ok ()
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | r :: rs, c :: cs, h => by
    simp only [List.map_cons,List.cons.injEq,Prod.mk.injEq] at h
    have ih := streamRulesShape_of_literal (rec := rec) rs cs h.2
    simp [streamRulesShape,h.1.1,h.1.2,ih]

theorem streamRulesCheck_of_literal {ops : CheckerOps CheckM} {fe : FEnv}
    {rec : Name} {lps : List Name} {rP : Nat} {rs : List RecRule} {gs : List Expr}
    (h : Pairs (RuleLiteral rP) rs gs) :
    streamRulesCheck ops fe rec lps rP rs gs = .ok () := by
  induction h with
  | nil => rfl
  | @cons r g rs gs h _ ih =>
    have binds := ruleBinds_of_literal (rec := rec) h
    simp [streamRulesCheck,binds,h.rhs,ih,bind,Except.bind]

theorem streamRecCheck_of_literal {ops : CheckerOps CheckM} {fe : FEnv}
    {rc : RecShape} {g : ConstantVal × TargetMajor × List Expr} (h : RecLiteral rc g) :
    streamRecCheck ops fe rc g = .ok () := by
  have shape := streamRulesShape_of_literal (rec := rc.cvR.name) rc.rules g.2.1.ctors h.shape
  have rules := streamRulesCheck_of_literal (ops := ops) (fe := fe) (rec := g.1.name)
    (lps := g.1.levelParams) h.rules
  have major : streamNestedOk g.1.type rc.mI rc.rP (generatedFire g.2.1 rc.rP) = true := by
    simpa only [h.type] using h.major
  simp [streamRecCheck,streamRecCompare,shape,h.type,major,rules,bind,Except.bind]

theorem streamRecsCheck_of_literal {ops : CheckerOps CheckM} {fe : FEnv}
    {rs : List RecShape} {gs : List (ConstantVal × TargetMajor × List Expr)}
    (h : Pairs RecLiteral rs gs) : streamRecsCheck ops fe rs gs = .ok () := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    simp [streamRecsCheck,streamRecCheck_of_literal (ops := ops) (fe := fe) h,ih,
      bind,Except.bind]

theorem streamKCheck_of_literal {p : BlockShape} {rs : List RecShape}
    {gs : List (ConstantVal × TargetMajor × List Expr)}
    (h : Pairs (fun rc g => rc.isK = recKExpected p g.2.1) rs gs) :
    streamKCheck (m := CheckM) p rs gs = .ok () := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [streamKCheck,h,ih]

end VLean.FamilySoundness.NestedLiteralStream
