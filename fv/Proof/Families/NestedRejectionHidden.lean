import Proof.Families.NestedRejectionBlocks

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRejection
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested VLean.Core.Admission
open VLean.Core.Families.Nested.PublicCheck

attribute [local cbv_eval] ConLeche.Expr.bvarB_eq ConLeche.Expr.fvarB_eq ConLeche.Expr.hasLP_bvar
  ConLeche.Expr.hasLP_fvar ConLeche.Expr.hasLP_sort ConLeche.Expr.hasLP_const ConLeche.Expr.hasLP_lit
  ConLeche.Expr.hasLP_app ConLeche.Expr.hasLP_lam ConLeche.Expr.hasLP_forallE ConLeche.Expr.hasLP_letE
  ConLeche.Expr.hasLP_proj

/-- A nested step for `p` after `prior` is a relaxed certificate. -/
theorem certificate_of_admits {prior : List Declaration} {p : PublicBlock} {Γ : Context}
    (h : Admits (.nested p :: prior) Γ) :
    ∃ before roles ann src w, RelaxedCertificate roles ann (sourceGroups prior) before p src w Γ := by
  cases h with
  | nested _ _ _ step => exact ⟨_, _, _, _, _, step⟩

def hole : ConLeche.Expr := .fvar 0 (.sort (.succ .zero))

theorem ctx_eq (t : Nat) (field : Expr) {before : Context} {groups : List SourceGroup}
    (src : Sources before groups) (w : RelaxedWitness) :
    relaxedCtx src (hiddenBlock t field) w =
      { names := [indexNames.constant t], lps := [], nP := 0, nIdxs := [0], params := w.params,
        sort := w.sort, find? := src.environment.find?,
        formers := [encodeConstant [] ⟨t,tName,.sort one⟩] } := rfl

theorem holes_eq (t : Nat) (field : Expr) {before : Context} {groups : List SourceGroup}
    (src : Sources before groups) (w : RelaxedWitness) (hp : w.params = []) :
    ConLeche.nestHoles (relaxedCtx src (hiddenBlock t field) w) = some [hole] := by
  rw [ctx_eq, hp]; rfl


/-- The member `T`'s only constructor as the shape stores it. -/
def mkCtor (t : Nat) (field : Expr) : ConLeche.ConstantVal × Nat :=
  (encodeConstant [] ⟨t+1,tName.str "mk",.pi field (tee t)⟩, 1)

/-- The declared-site obligation of a certificate for a hidden block: the `mk` field, opened after
the hole replacement, must be literal at some fuel. -/
theorem site_of_certificate (t : Nat) (field : Expr) {roles : Roles} {ann : Nat → Option Nat}
    {groups : List SourceGroup} {before after : Context} {src : Sources before groups}
    {w : RelaxedWitness}
    (step : RelaxedCertificate roles ann groups before (hiddenBlock t field) src w after) :
    w.params = [] ∧ ∃ crest fields rest fuel,
      ConLeche.nestCrest [indexNames.constant t] [] [] [hole]
        ((mkCtor t field).1.type.instantiateLevelParams [] []) = some crest ∧
      ConLeche.openPisAtFvars 1 crest 1 = some (fields, rest) ∧
      ∀ (i : Nat) fld, fields[i]? = some fld →
        literalSite (relaxedCtx src (hiddenBlock t field) w) fuel (1 + i) fld.fvarTypeD = true := by
  have hp : w.params = [] := List.eq_nil_of_length_eq_zero step.parameters
  have hh : w.holes = [hole] := by
    have := step.root.holesRead
    rw [holes_eq t field src w hp] at this
    exact (Option.some.inj this).symm
  refine ⟨hp, ?_⟩
  have := step.rootSites [mkCtor t field] (List.mem_singleton_self _) (mkCtor t field)
    (List.mem_singleton_self _)
  rw [ctx_eq t field src w, hp, hh] at this
  rw [ctx_eq t field src w, hp]
  exact this

def listC (x : ConLeche.Expr) : ConLeche.Expr :=
  .app (.const (indexNames.constant 0) [.zero]) x
def typeC : ConLeche.Expr := .sort (.succ .zero)

def betaDom : ConLeche.Expr := .app (.lam typeC (listC (.bvar 0))) hole

set_option maxRecDepth 100000 in
theorem beta_crest : ConLeche.nestCrest [indexNames.constant 4] [] [] [hole]
    ((mkCtor 4 betaField).1.type.instantiateLevelParams [] []) = some (.forallE betaDom hole) := by
  cbv

set_option maxRecDepth 100000 in
theorem beta_open : ConLeche.openPisAtFvars 1 (.forallE betaDom hole) 1 =
    some ([.fvar 1 betaDom], hole) := by
  cbv

theorem beta_literal {before : Context} {groups : List SourceGroup} (src : Sources before groups)
    (w : RelaxedWitness) (fuel : Nat) :
    literalSite (relaxedCtx src betaBlock w) fuel 1 betaDom = false := by
  cases fuel <;> rfl

/-- **Beta-hidden container**: `inductive T | mk : (fun X => UserList X) T → T` after `UserList` is not
admitted. -/
theorem betaHiddenRejected : ∀ Γ, ¬ Admits (.nested betaBlock :: listPrior) Γ := by
  intro Γ h
  obtain ⟨_, _, _, src, w, step⟩ := certificate_of_admits h
  obtain ⟨_, crest, fields, rest, fuel, hc, ho, hl⟩ := site_of_certificate 4 betaField step
  rw [beta_crest] at hc
  cases hc
  rw [beta_open] at ho
  cases ho
  exact Bool.false_ne_true ((beta_literal src w fuel).symm.trans (hl 0 _ rfl))

def letDom : ConLeche.Expr := .letE typeC hole (listC (.bvar 0))

set_option maxRecDepth 100000 in
theorem let_crest : ConLeche.nestCrest [indexNames.constant 4] [] [] [hole]
    ((mkCtor 4 letField).1.type.instantiateLevelParams [] []) = some (.forallE letDom hole) := by
  cbv

set_option maxRecDepth 100000 in
theorem let_open : ConLeche.openPisAtFvars 1 (.forallE letDom hole) 1 =
    some ([.fvar 1 letDom], hole) := by
  cbv

theorem let_literal {before : Context} {groups : List SourceGroup} (src : Sources before groups)
    (w : RelaxedWitness) (fuel : Nat) :
    literalSite (relaxedCtx src letBlock w) fuel 1 letDom = false := by
  cases fuel <;> rfl

/-- **Let-hidden container**: `inductive T | mk : (let X := T; UserList X) → T` after `UserList` is not
admitted. -/
theorem letHiddenRejected : ∀ Γ, ¬ Admits (.nested letBlock :: listPrior) Γ := by
  intro Γ h
  obtain ⟨_, _, _, src, w, step⟩ := certificate_of_admits h
  obtain ⟨_, crest, fields, rest, fuel, hc, ho, hl⟩ := site_of_certificate 4 letField step
  rw [let_crest] at hc
  cases hc
  rw [let_open] at ho
  cases ho
  exact Bool.false_ne_true ((let_literal src w fuel).symm.trans (hl 0 _ rfl))

def deltaDom : ConLeche.Expr := .app (.const (indexNames.constant 4) []) hole

set_option maxRecDepth 100000 in
theorem delta_crest : ConLeche.nestCrest [indexNames.constant 5] [] [] [hole]
    ((mkCtor 5 deltaField).1.type.instantiateLevelParams [] []) = some (.forallE deltaDom hole) := by
  cbv

set_option maxRecDepth 100000 in
theorem delta_open : ConLeche.openPisAtFvars 1 (.forallE deltaDom hole) 1 =
    some ([.fvar 1 deltaDom], hole) := by
  cbv

def isInd : Option ConLeche.ConstantInfo → Bool
  | some (.indInfo _ _) => true
  | _ => false

theorem delta_literal_eq {before : Context} {groups : List SourceGroup} (src : Sources before groups)
    (w : RelaxedWitness) (fuel : Nat) :
    literalSite (relaxedCtx src deltaBlock w) (fuel + 1) 1 deltaDom =
      isInd (src.environment.find? (indexNames.constant 4)) := rfl

theorem record_name (e : SourceEntry) : e.record.name = indexNames.constant e.index := by
  cases e <;> rfl

theorem former_of_ind {e : SourceEntry} {cv : ConLeche.ConstantVal} {caps : ConLeche.IndCaps}
    (h : e.record = .indInfo cv caps) : ∃ g m, e = .former g m := by
  cases e with
  | former g m => exact ⟨g, m, rfl⟩
  | typeOnly => cases h
  | ctor => cases h
  | alias => cases h
  | definition => cases h

/-- A source view lists an inductive only at a former of a preceding group. -/
theorem find_ind {before : Context} {groups : List SourceGroup} (src : Sources before groups)
    {i : Nat} {cv : ConLeche.ConstantVal} {caps : ConLeche.IndCaps}
    (h : src.environment.find? (indexNames.constant i) = some (.indInfo cv caps)) :
    ∃ g ∈ groups, ∃ m ∈ g.members, m.former.index = i := by
  have hmem := List.mem_of_find?_eq_some h
  have hname := List.find?_some h
  obtain ⟨e, he, hrec⟩ := List.mem_map.mp hmem
  obtain ⟨g, m, rfl⟩ := former_of_ind hrec
  have hn : (SourceEntry.former g m).record.name = indexNames.constant i := by
    rw [hrec]; exact beq_iff_eq.mp hname
  rw [record_name] at hn
  have hi : m.former.index = i := (ConLeche.Name.num.inj hn).2
  obtain ⟨_, _, hg, hm, _⟩ := src.valid _ he
  exact ⟨g, hg, m, hm, hi⟩

theorem alias_not_ind {before : Context} (src : Sources before (sourceGroups aliasPrior)) :
    isInd (src.environment.find? (indexNames.constant 4)) = false := by
  cases h : src.environment.find? (indexNames.constant 4) with
  | none => rfl
  | some c =>
    cases c with
    | indInfo cv caps =>
      obtain ⟨g, hg, m, hm, hi⟩ := find_ind src h
      have hg' : g = SourceGroup.ofBlock NestedRose.listBlock := by
        simpa [sourceGroups] using hg
      subst hg'
      have hm' : m ∈ [_] := hm
      rw [List.mem_singleton] at hm'
      subst hm'
      cases hi
    | _ => rfl

/-- **Definition-hidden container**: after `UserList` and `def Alias := fun X => UserList X`,
`inductive T | mk : Alias T → T` is not admitted. -/
theorem deltaHiddenRejected : ∀ Γ, ¬ Admits (.nested deltaBlock :: aliasPrior) Γ := by
  intro Γ h
  obtain ⟨_, _, _, src, w, step⟩ := certificate_of_admits h
  obtain ⟨_, crest, fields, rest, fuel, hc, ho, hl⟩ := site_of_certificate 5 deltaField step
  rw [delta_crest] at hc
  cases hc
  rw [delta_open] at ho
  cases ho
  have hs := hl 0 _ rfl
  cases fuel with
  | zero => exact Bool.false_ne_true hs
  | succ n =>
    exact Bool.false_ne_true ((alias_not_ind src).symm.trans
      ((delta_literal_eq src w n).symm.trans hs))

end VLean.FamilySoundness.NestedRejection
