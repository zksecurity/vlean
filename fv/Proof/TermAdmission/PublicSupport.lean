import Proof.TermAdmission.HistoryNames
import Proof.TermAdmission.PublicRename

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness PublicRename

def renameParams (publicNames storedNames : List ConLeche.Name) (p : ConLeche.Name) : ConLeche.Name :=
  ((publicNames.zip storedNames).lookup p).getD .anonymous

theorem renameParams_at {ps qs : List ConLeche.Name} (nd : ps.Nodup) (len : ps.length = qs.length)
    {i : Nat} (hi : i < ps.length) (hj : i < qs.length := by omega) :
    renameParams ps qs ps[i] = qs[i] := by
  have pair : (ps.zip qs)[i]? = some (ps[i],qs[i]) :=
    List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj⟩
  have unique : ((ps.zip qs).map Prod.fst).Nodup := by rw [List.map_fst_zip (Nat.le_of_eq len)]; exact nd
  have mem : (ps[i],qs[i]) ∈ ps.zip qs := List.mem_iff_getElem?.mpr ⟨i,pair⟩
  simp only [renameParams,lookupOfMem unique mem,Option.getD_some]

theorem renameParams_map {ps qs : List ConLeche.Name} (nd : ps.Nodup) (len : ps.length = qs.length) :
    ps.map (renameParams ps qs) = qs := by
  apply List.ext_getElem (by simpa using len)
  intro i hi _
  rw [List.getElem_map]
  exact renameParams_at nd len (by simpa using hi)

theorem renameParams_injective {ps qs : List ConLeche.Name} (hn : ps.Nodup) (hq : qs.Nodup)
    (len : ps.length = qs.length) {p q : ConLeche.Name} (hp : p ∈ ps) (hm : q ∈ ps)
    (same : renameParams ps qs p = renameParams ps qs q) : p = q := by
  have unique : (ps.map (renameParams ps qs)).Nodup := by rw [renameParams_map hn len]; exact hq
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hp
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hm
  have lt : i < (ps.map (renameParams ps qs)).length := by
    simp only [List.length_map]
    by_cases small : i < ps.length
    · exact small
    · rw [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt small)] at hi
      contradiction
  have ij := unique.eq_of_getElem?_eq lt (j := j) (by simp [hi,hj,same])
  subst j
  exact Option.some.inj (hi.symm.trans hj)

/-- Every source constant and projection owner mentioned by an expression. -/
def References (P : Nat → Prop) : Expr → Prop
  | .const i _ => P i
  | .proj i _ e => P i ∧ References P e
  | .fvar _ t => References P t
  | .app f a | .lam f a | .pi f a => References P f ∧ References P a
  | .letE t v b => References P t ∧ References P v ∧ References P b
  | _ => True

theorem renameTranslatedLevel {a b : Names} {g : ConLeche.Name → ConLeche.Name}
    (agree : ∀ i, g (a.levelParam i) = b.levelParam i) (l : Level) :
    renameLevel g (level a l) = level b l := by
  induction l <;> simp_all [renameLevel,level]

theorem renameTranslatedTerm {a b : Names} {f g : ConLeche.Name → ConLeche.Name} {P : Nat → Prop}
    (agree : ∀ i, P i → f (a.constant i) = b.constant i)
    (params : ∀ i, g (a.levelParam i) = b.levelParam i) (index : Nat → Nat)
    {e : Expr} (within : References P e) :
    renameExpr f g (term a index e) = term b index e := by
  induction e with
  | const j us =>
    simp only [term,renameExpr,agree j within,List.map_map,Function.comp_def,renameTranslatedLevel params]
  | proj j k e ih =>
    simp only [References] at within
    simp only [term,renameExpr,agree j within.1,ih within.2]
  | sort l => exact congrArg ConLeche.Expr.sort (renameTranslatedLevel params l)
  | _ => simp_all [term,renameExpr,References]

theorem references_mono {P Q : Nat → Prop} (included : ∀ i, P i → Q i)
    {e : Expr} (ref : References P e) : References Q e := by
  induction e <;> simp_all [References]

private def CheckedReferences (P : Nat → Prop) : Expr → Prop
  | .const i _ => P i
  | .proj i _ e => P i ∧ CheckedReferences P e
  | .app f a | .lam f a | .pi f a => CheckedReferences P f ∧ CheckedReferences P a
  | .letE t v b => CheckedReferences P t ∧ CheckedReferences P v ∧ CheckedReferences P b
  | _ => True

private theorem refsBeforeInst {P : Nat → Prop} {e xs k t} (h : Inst e xs k t) :
    CheckedReferences P t → CheckedReferences P e := by
  induction h <;> simp_all [CheckedReferences]

private def referencesCheck (P : Nat → Prop) : Core.Recursive.Fact → Prop
  | .check e _ => CheckedReferences P e
  | _ => True

private theorem checkReferences {Γ : Families.Context} {P : Nat → Prop}
    (known : ∀ i, HasType Γ i → P i) {f : Core.Recursive.Fact}
    (h : Core.Recursive.Full Γ.1 Γ.2 f) : referencesCheck P f := by
  induction h with
  | step inputs row premises ih =>
    cases row <;> try trivial
    case core row =>
      cases row <;> try trivial
      case check_proj =>
        obtain ⟨ty,_,_,_,_,_,_,_,us,_,_,_,_,_,_,_,_,_,typed,_,_,_,_,_,_,_,_,_,_,fty,_⟩ :=
          ‹ProjectionRows.TypeRow ..›
        exact ⟨known _ ⟨_,_,_,fty⟩,ih (.check _ ty) typed⟩
      case base rule =>
        cases rule <;> try trivial
        case check_const => exact known _ ⟨_,_,_,by assumption⟩
        all_goals
          have refs {e t} (h : Core.Recursive.Check inputs e t) : CheckedReferences P e :=
            ih (.check e t) h
          first
          | exact ⟨refs (by assumption),refs (by assumption)⟩
          | exact ⟨refs (by assumption),refsBeforeInst (by assumption) (refs (by assumption))⟩
          | exact ⟨refs (by assumption),refs (by assumption),refsBeforeInst (by assumption) (refs (by assumption))⟩

theorem closedCheckReferences {Γ : Families.Context} {P : Nat → Prop}
    (known : ∀ i, HasType Γ i → P i)
    {e t : Expr} (h : Core.Check Γ.1 Γ.2 e t) (closed : e.fvb = 0) : References P e := by
  have refs : CheckedReferences P e := checkReferences known h
  clear h
  induction e <;> simp_all [References,CheckedReferences,Expr.fvb]

theorem pointSupported {ds Γ} (run : Admits ds Γ) {d : Point} (mem : Declaration.point d ∈ ds) :
    (Families.Closed d.universes d.type ∧ References (fun i => ∃ k, (i,k) ∈ historyEntries ds) d.type) ∧
      ∀ v, d.value.body? = some v →
        Families.Closed d.universes v ∧ References (fun i => ∃ k, (i,k) ∈ historyEntries ds) v := by
  have extend {prior head} {e : Expr} (ref : References (fun i => ∃ k, (i,k) ∈ historyEntries prior) e) :
      References (fun i => ∃ k, (i,k) ∈ historyEntries (head :: prior)) e :=
    references_mono (fun _ ⟨k,old⟩ => ⟨k,List.mem_append_right _ old⟩) ref
  have carry {prior head} (data :
      (Families.Closed d.universes d.type ∧ References (fun i => ∃ k, (i,k) ∈ historyEntries prior) d.type) ∧
        ∀ v, d.value.body? = some v →
          Families.Closed d.universes v ∧ References (fun i => ∃ k, (i,k) ∈ historyEntries prior) v) :
      (Families.Closed d.universes d.type ∧ References (fun i => ∃ k, (i,k) ∈ historyEntries (head :: prior)) d.type) ∧
        ∀ v, d.value.body? = some v →
          Families.Closed d.universes v ∧ References (fun i => ∃ k, (i,k) ∈ historyEntries (head :: prior)) v :=
    ⟨⟨data.1.1,extend data.1.2⟩,fun v eq => ⟨(data.2 v eq).1,extend (data.2 v eq).2⟩⟩
  induction run with
  | empty => contradiction
  | @point prior before after p prev _ step ih =>
    rcases List.mem_cons.mp mem with eq | old
    · obtain rfl := Declaration.point.inj eq
      cases step with
      | admit _ _ closed _ formed body _ =>
        have known (i) (existsType : HasType before i) :=
          (typeInHistory prev i).mp existsType
        refine ⟨⟨closed,extend (closedCheckReferences known formed.choose_spec.1 closed.1)⟩,?_⟩
        intro v hv
        obtain ⟨ce,_,check,_⟩ := body v hv
        exact ⟨ce,extend (closedCheckReferences known check ce.1)⟩
    · exact carry (ih old)
  | quotient _ _ _ ih => exact carry (ih ((List.mem_cons.mp mem).resolve_left (by intro h; cases h)))
  | family _ _ _ _ _ ih => exact carry (ih ((List.mem_cons.mp mem).resolve_left (by intro h; cases h)))
  | nested _ _ _ _ ih => exact carry (ih ((List.mem_cons.mp mem).resolve_left (by intro h; cases h)))

theorem pointTypePublished {ds Γ} (run : Admits ds Γ) {p : Point}
    (mem : Declaration.point p ∈ ds) : ∃ q, Γ.1.constType p.index p.universes p.type q := by
  induction run with
  | empty => contradiction
  | point _ _ step ih =>
    rcases List.mem_cons.mp mem with eq | old
    · obtain rfl := Declaration.point.inj eq
      cases step
      exact ⟨0,.inr ⟨rfl,rfl,rfl⟩⟩
    · obtain ⟨q,h⟩ := ih old
      cases step
      exact ⟨q,.inl h⟩
  | @quotient _ _ _ d _ _ step ih =>
    obtain ⟨q,h⟩ := ih ((List.mem_cons.mp mem).resolve_left (by intro h; cases h))
    cases step
    rcases d with ⟨_,part,_,_,_⟩
    cases part <;> exact ⟨q,.inl h⟩
  | family _ _ _ _ step ih =>
    obtain ⟨q,h⟩ := ih ((List.mem_cons.mp mem).resolve_left (by intro h; cases h))
    rw [familyResult step]
    exact ⟨q,.inl h⟩
  | nested _ _ _ step ih =>
    obtain ⟨q,h⟩ := ih ((List.mem_cons.mp mem).resolve_left (by intro h; cases h))
    rw [step.publication]
    exact ⟨q,.inl (.inl h)⟩

theorem pointOrigin {ds Γ} (run : Admits ds Γ) {p : Point}
    (mem : Declaration.point p ∈ ds) :
    ∃ prior before after, prior <:+ ds ∧ Admits prior before ∧
      PointStep (fun d => d.name ∈ Reserved.protectedNames →
        Reserved.pointMatchesWithAutoParam (nestedBlocks prior) (canonical prior) d = true) before p after := by
  induction run with
  | empty => contradiction
  | @point prior before after d prev _ step ih =>
    rcases List.mem_cons.mp mem with eq | old
    · obtain rfl := Declaration.point.inj eq
      exact ⟨_,_,_,List.suffix_cons _ _,prev,step⟩
    · obtain ⟨ps,g,g',suf,history,point⟩ := ih old
      exact ⟨ps,g,g',suf.trans (List.suffix_cons _ _),history,point⟩
  | quotient _ _ _ ih =>
    obtain ⟨ps,g,g',suf,history,point⟩ := ih ((List.mem_cons.mp mem).resolve_left (by intro h; cases h))
    exact ⟨ps,g,g',suf.trans (List.suffix_cons _ _),history,point⟩
  | family _ _ _ _ _ ih =>
    obtain ⟨ps,g,g',suf,history,point⟩ := ih ((List.mem_cons.mp mem).resolve_left (by intro h; cases h))
    exact ⟨ps,g,g',suf.trans (List.suffix_cons _ _),history,point⟩
  | nested _ _ _ _ ih =>
    obtain ⟨ps,g,g',suf,history,point⟩ := ih ((List.mem_cons.mp mem).resolve_left (by intro h; cases h))
    exact ⟨ps,g,g',suf.trans (List.suffix_cons _ _),history,point⟩

end VLean.TermAdmission
