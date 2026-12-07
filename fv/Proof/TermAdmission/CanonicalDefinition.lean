import Proof.TermAdmission.PointPrefix
import Proof.TermAdmission.HistoryNames

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness
open ConLeche.Model

private def fixtureNames (h : Reserved.History) (ps : List ConLeche.Name) : Names :=
  ⟨fun i => (h i).getD .anonymous,fun i => ps[i]?.getD .anonymous⟩

private theorem sameLevels {h : Reserved.History} {n : Names} {ps : List ConLeche.Name} (u : Level) :
    level (fixtureNames h ps) u = level (declarationNames n ps) u := by induction u <;> simp_all [level,fixtureNames,declarationNames]

/-- Every named reference of the fixture resolves in the auxiliary environment.
An unrecognised index translates there to anonymous, which has no declaration. -/
private theorem sameTemplate {h : Reserved.History} {n : Names} {E : ConLeche.Env}
    (emptyName : E.find? .anonymous = none)
    (names : ∀ i k, h i = some k → (E.find? k).isSome = true → n.constant i = k)
    (ps : List ConLeche.Name) (e : Expr)
    (resolved : (term (fixtureNames h ps) id e).constsResolve E = true) :
    term (fixtureNames h ps) id e = term (declarationNames n ps) id e := by
  have key (i : Nat) (look : (E.find? ((h i).getD .anonymous)).isSome = true) :
      (h i).getD .anonymous = n.constant i := by
    cases hit : h i with
    | none => simp [hit,emptyName] at look
    | some k => exact (names i k hit (by simpa only [hit,Option.getD_some] using look)).symm
  induction e with
  | bvar | natLit | strLit => rfl
  | sort => exact congrArg ConLeche.Expr.sort (sameLevels _)
  | const i us =>
    change ConLeche.Expr.const _ _ = ConLeche.Expr.const _ _
    congr 1
    · exact key _ resolved
    · apply List.map_congr_left; intros; apply sameLevels
  | proj i j e ih =>
    obtain ⟨pin,hr⟩ := Bool.and_eq_true_iff.mp resolved
    change ConLeche.Expr.proj ((h i).getD .anonymous) j _ = ConLeche.Expr.proj (n.constant i) j _
    rw [key _ pin,ih hr]
  | fvar i e ih => exact congrArg (ConLeche.Expr.fvar _) (ih resolved)
  | app f x fI xI | lam f x fI xI | pi f x fI xI =>
    obtain ⟨rf,rx⟩ := Bool.and_eq_true_iff.mp resolved
    simp only [term,fI rf,xI rx]
  | letE t v b it iv ib =>
    obtain ⟨tv,rb⟩ := Bool.and_eq_true_iff.mp resolved
    obtain ⟨rt,rv⟩ := Bool.and_eq_true_iff.mp tv
    simp only [term,it rt,iv rv,ib rb]

/-- The prior names in the statement of an authenticated axiom or theorem
can be read through the common naming of the entire admission history. -/
theorem matchedTypeReading {xs : List Declaration} {d : Point} {n : Names} {E : ConLeche.Env}
    (emptyName : E.find? .anonymous = none)
    (names : ∀ i k, canonical xs i = some k → (E.find? k).isSome = true → n.constant i = k)
    {cv : ConLeche.ConstantVal} (resolved : cv.type.constsResolve E)
    (matched : Reserved.matchesType (canonical xs) ⟨d.index,d.name,d.type⟩ d.universes cv = true) :
    cv.levelParams.length = d.universes ∧ cv.type = term (declarationNames n cv.levelParams) id d.type := by
  obtain ⟨ha,eq⟩ := Bool.and_eq_true_iff.mp matched
  have translated : term (fixtureNames (canonical xs) cv.levelParams) id d.type = cv.type := beq_iff_eq.mp eq
  exact ⟨(beq_iff_eq.mp (Bool.and_eq_true_iff.mp ha).2).symm,
    translated.symm.trans (sameTemplate emptyName names _ d.type (translated ▸ resolved))⟩

theorem matchedStatement {xs : List Declaration} {d : Point} {n : Names} {E : ConLeche.Env}
    (emptyName : E.find? .anonymous = none)
    (names : ∀ i k, canonical xs i = some k → (E.find? k).isSome = true → n.constant i = k)
    {cv : ConLeche.ConstantVal} (resolved : cv.type.constsResolve E)
    (matched : Reserved.pointMatches (canonical xs) d = true)
    (record : (Reserved.record d.name = some (.axiomDecl cv) ∧ d.value = .axiomDecl) ∨
      ∃ old v, Reserved.record d.name = some (.thmDecl cv old) ∧ d.value = .theoremDecl v) :
    cv.levelParams.length = d.universes ∧ cv.type = term (declarationNames n cv.levelParams) id d.type := by
  have ht : (((d.name == cv.name) && (d.universes == cv.levelParams.length)) &&
      (term (fixtureNames (canonical xs) cv.levelParams) id d.type == cv.type)) = true := by
    rcases record with ⟨hit,kind⟩ | ⟨old,v,hit,kind⟩ <;>
      (simp only [Reserved.pointMatches,hit,kind] at matched; exact matched)
  exact matchedTypeReading emptyName names resolved ht

/-- Matching the full declaration fixes the arity, translated type, and
translated body of an installed primitive or other canonical definition. -/
theorem reuseMatchedDefinitionFields {V : Type _} [ConLeche.SetTheory V] {xs Γ after d auth}
    (earlier : Admits xs Γ) (step : PointStep auth Γ d after) {n : Names} {E : ConLeche.Env}
    (m : EnvModel V E) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    {v : Expr} (body : d.value = .definition v)
    (member : n.constant d.index = d.name)
    {cv : ConLeche.ConstantVal} {rhs : ConLeche.Expr} {hint : ConLeche.ReducibilityHint}
    (matchedType : Reserved.matchesType (canonical xs) ⟨d.index,d.name,d.type⟩ d.universes cv = true)
    (matchedBody : Reserved.namedTerm (canonical xs) cv.levelParams v = rhs)
    (distinct : cv.levelParams.Nodup)
    {base : ConLeche.Env} (bm : EnvModel V base) (emptyName : base.find? .anonymous = none)
    (names : ∀ i k, canonical xs i = some k → (base.find? k).isSome = true → n.constant i = k)
    (stored : base.find? d.name = some (.defnInfo cv rhs hint))
    (kept : E.find? d.name = base.find? d.name) :
    CoreSoundness.Agreements after.1 after.2 n E ∧
    ∀ vs, m.M (n.constant d.index) vs = evaluate V m.M n cv.levelParams vs v := by
  obtain ⟨_,_,typeRes,_,values,_⟩ := bm.wf.consts _ (ConLeche.Env.find?_mem stored)
  have bodyRes := (values cv rhs hint rfl).2.2.1
  obtain ⟨arity,ty⟩ := matchedTypeReading emptyName names typeRes matchedType
  have bodyEq : term (fixtureNames (canonical xs) cv.levelParams) id v = rhs := matchedBody
  have val := sameTemplate emptyName names cv.levelParams v (bodyEq ▸ bodyRes)
  apply reuseDefinition earlier step m ag body (fun _ => member) (cv := cv) (hint := hint)
  · rw [member,kept,← val,bodyEq,stored]
  · exact ty
  · exact arity
  · exact distinct

theorem reuseMatchedDefinition {V : Type _} [ConLeche.SetTheory V] {xs Γ after d auth}
    (earlier : Admits xs Γ) (step : PointStep auth Γ d after) {n : Names} {E : ConLeche.Env}
    (m : EnvModel V E) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    {v : Expr} (body : d.value = .definition v)
    (matched : Reserved.pointMatches (canonical xs) d = true)
    (member : n.constant d.index = d.name)
    {cv : ConLeche.ConstantVal} {rhs : ConLeche.Expr} {hint : ConLeche.ReducibilityHint}
    (fixture : Reserved.record d.name = some (.defnDecl cv rhs hint))
    (distinct : cv.levelParams.Nodup)
    {base : ConLeche.Env} (bm : EnvModel V base) (emptyName : base.find? .anonymous = none)
    (names : ∀ i k, canonical xs i = some k → (base.find? k).isSome = true → n.constant i = k)
    (stored : base.find? d.name = some (.defnInfo cv rhs hint))
    (kept : E.find? d.name = base.find? d.name) :
    CoreSoundness.Agreements after.1 after.2 n E ∧
    ∀ vs, m.M (n.constant d.index) vs = evaluate V m.M n cv.levelParams vs v := by
  simp only [Reserved.pointMatches,fixture,body,Bool.and_eq_true] at matched
  exact reuseMatchedDefinitionFields earlier step m ag body member matched.1
    (beq_iff_eq.mp matched.2) distinct bm emptyName names stored kept

end VLean.TermAdmission
