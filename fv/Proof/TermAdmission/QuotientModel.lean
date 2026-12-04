import Spec.Rules.QuotientAdmission
import Proof.TermAdmission.CheckedReferences
import ConLeche.Model.BasisQuot
import ConLeche.Model.BasisCover

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness
open VLean.AdmissionSoundness.QuotientPackage (Part template memberName)
open ConLeche.Model ConLeche.Sem

private def qkind : Part → ConLeche.QuotKind
  | .former => .type | .ctor => .ctor | .lift => .lift | .ind => .ind

private abbrev pin (k : Part) := ConLeche.quotPin (qkind k)

/-- The quotient templates are positional in the declared universes, so the
same translations apply when the auxiliary checker used its own binder names. -/
theorem quotientTypeAt {Γ after : Families.Context} {d : QuotientEntry} {known : Nat → Option ConLeche.Name}
    (step : QuotientStep known Γ d after) (n : Names)
    (names : ∀ i name, known i = some name →
      name ∈ [ConLeche.eqName,ConLeche.quotName,ConLeche.quotMkName] → n.constant i = name)
    (ps : List ConLeche.Name)
    (arity : ps.length = (ConLeche.quotPin d.quotKind).toConstantVal.levelParams.length) :
    term (declarationNames n ps) id (template d.eqIndex d.former d.ctor d.part) =
      ((ConLeche.quotPin d.quotKind).toConstantVal.atLps ps).type := by
  rcases step with ⟨_,_,eqName,_,former,ctor,_,_⟩
  have he := names _ _ eqName (by decide)
  have hq := fun h => names _ _ (former h) (by decide)
  have hm := fun h => names _ _ (ctor h) (by decide)
  rcases d with ⟨i,k,e,q,mk⟩
  cases k <;> (rcases ps with _ | ⟨u,ps⟩; contradiction)
  all_goals first
    | (change ps.length.succ = 1 at arity; obtain rfl := List.length_eq_zero_iff.mp (Nat.succ.inj arity))
    | (change ps.length.succ = 2 at arity; rcases ps with _ | ⟨v,ps⟩; contradiction;
       obtain rfl := List.length_eq_zero_iff.mp (Nat.succ.inj (Nat.succ.inj arity)))
  all_goals repeat' first
    | rfl
    | apply congr (congrArg ConLeche.Expr.forallE _) _
    | apply congr (congrArg ConLeche.Expr.app _) _

  all_goals change ConLeche.Expr.const _ _ = ConLeche.Expr.const _ _
  all_goals congr 1 <;> first | exact he | exact hq (fun h => nomatch h) | exact hm rfl | rfl

theorem quotientType {Γ after : Families.Context} {d : QuotientEntry} {known : Nat → Option ConLeche.Name}
    (step : QuotientStep known Γ d after) (n : Names)
    (names : ∀ i name, known i = some name →
      name ∈ [ConLeche.eqName,ConLeche.quotName,ConLeche.quotMkName] → n.constant i = name) :
    let ci := ConLeche.quotPin d.quotKind
    term (declarationNames n ci.toConstantVal.levelParams) id (template d.eqIndex d.former d.ctor d.part) =
      ci.toConstantVal.type := by
  refine (quotientTypeAt step n names _ rfl).trans ?_
  rcases d with ⟨_,k,_,_,_⟩
  cases k <;> rfl

private theorem predecessors (E : ConLeche.Env) (k : Part)
    (resolved : (pin k).toConstantVal.type.constsResolve E)
    (eq : (E.find? ConLeche.eqName).isSome)
    (mk : k = .lift → (E.find? ConLeche.quotMkName).isSome) :
    ConLeche.quotPredsOk E.find? (qkind k) := by
  open ConLeche ConLeche.BasisDSL in
    cases k with
    | former => exact eq
    | ctor =>
      change (E.find? quotName).isSome = true
      change quotMkA.toConstantVal.type.constsResolve E = true at resolved
      simpa [quotMkA, quotRel, piI, pi, piA, ap2, cnst, srt, prop, bv,
        ConstantInfo.toConstantVal, Expr.constsResolve] using resolved
    | lift =>
      change quotLiftA.toConstantVal.type.constsResolve E = true at resolved
      change ((E.find? ConLeche.eqName).isSome && (E.find? quotName).isSome && (E.find? quotMkName).isSome) = true
      simp [quotLiftA, quotRel, quotLiftF, quotLiftH, piI, pi, piA, ap2, ap3, cnst, srt, prop, bv,
        ConstantInfo.toConstantVal, Expr.constsResolve, eq] at resolved
      simp [eq,resolved,mk rfl]
    | ind =>
      change quotIndA.toConstantVal.type.constsResolve E = true at resolved
      simp [quotIndA, quotRel, quotIndMk, quotIndMotive, piI, pi, piA, ap2, ap3, cnst, srt, prop, bv,
        ConstantInfo.toConstantVal, Expr.constsResolve] at resolved
      exact Bool.and_eq_true_iff.mpr ⟨resolved.1,resolved.2.1⟩

theorem installQuotient {V : Type _} [ConLeche.SetTheory V] {Γ after : Families.Context}
    {d : QuotientEntry} {known : Nat → Option ConLeche.Name}
    (step : QuotientStep known Γ d after) (n : Names)
    (names : ∀ i name, known i = some name →
      name ∈ [ConLeche.eqName,ConLeche.quotName,ConLeche.quotMkName] → n.constant i = name)
    {E : ConLeche.Env} (m : EnvModel V E)
    (ag : EnvironmentAgreement Γ.1 (declarationNames n (ConLeche.quotPin d.quotKind).toConstantVal.levelParams) E)
    (fresh : E.find? (ConLeche.quotPin d.quotKind).name = none) (cover : LfpCover m []) :
    let ci := ConLeche.quotPin d.quotKind
    ∃ m' : EnvModel V (E.consC ci), AgreeOn E m.M m'.M ∧ m'.lfpBlocks = m.lfpBlocks ∧
      LfpCover m' [] ∧ m'.M ci.name = quotLeafK V d.quotKind ∧
      ci.toConstantVal.type = term (declarationNames n ci.toConstantVal.levelParams) id
        (template d.eqIndex d.former d.ctor d.part) := by
  have kind : qkind d.part = d.quotKind := by cases d with | mk _ k _ _ _ => cases k <;> rfl
  have same := quotientType step n names
  cases step with
  | admit _ _ eqName eqRead former ctor checks liftCtor =>
    have read (c u t q) (h : Γ.1.constType c u t q) : (E.find? (n.constant c)).isSome := by
      obtain ⟨ci,hit,_⟩ := ag.typeLookup c u q t h
      exact Option.isSome_iff_exists.mpr ⟨ci,hit⟩
    obtain ⟨q,hr⟩ := eqRead
    have eqFound := names _ _ eqName (by decide) ▸ read _ _ _ _ hr
    have mkFound (h : d.part = .lift) : (E.find? ConLeche.quotMkName).isSome := by
      obtain ⟨hn,_,q,hr⟩ := liftCtor h
      exact names _ _ hn (by decide) ▸ read _ _ _ _ hr
    obtain ⟨t,hc⟩ := checks
    have res := AdmissionSoundness.closedCheckResolves m ag hc (by cases d.part <;> rfl)
    rw [same] at res
    have pre := predecessors E d.part (by simpa only [pin,kind] using res) eqFound mkFound
    rw [kind] at pre
    obtain ⟨m',val,blocks⟩ := declQuot consTransport m pre (Option.isNone_iff_eq_none.mpr fresh)
    have run : ConLeche.Semantics.DeclQuotRun E d.quotKind (ConLeche.quotPin d.quotKind).toConstantVal
        (E.consC (ConLeche.quotPin d.quotKind)) := by
      refine ⟨?_,pre,?_,?_⟩
      · cases d with | mk _ k _ _ _ => cases k <;> rfl
      · apply Option.isNone_iff_eq_none.mpr
        cases d with | mk _ k _ _ _ => cases k <;> exact fresh
      · cases d with | mk _ k _ _ _ => cases k <;> rfl
    refine ⟨m',?_,blocks,quotCover m m' cover run blocks,?_,same.symm⟩
    · rw [val]
      exact agreeOn_MWith _ fresh
    · rw [val,MWith_self]

end VLean.TermAdmission
