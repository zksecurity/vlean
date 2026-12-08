import Proof.TermAdmission.HistoryModel
import ConLeche.Model.BasisQuot
import ConLeche.Model.BasisCover

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness
open ConLeche.Model ConLeche.Sem

/-- Every constant named by a translated term lies in a fixed list. -/
def namesWithin (L : List ConLeche.Name) : ConLeche.Expr → Bool
  | .bvar _ | .sort _ | .lit _ => true
  | .const n _ => L.contains n
  | .fvar _ ty => namesWithin L ty
  | .app f a => namesWithin L f && namesWithin L a
  | .lam ty b | .forallE ty b => namesWithin L ty && namesWithin L b
  | .letE ty v b => namesWithin L ty && namesWithin L v && namesWithin L b
  | .proj s _ e => L.contains s && namesWithin L e

private theorem sameLevels {h : Reserved.History} {n : Names} {ps : List ConLeche.Name} (u : Level) :
    level ⟨fun i => (h i).getD .anonymous,fun i => ps[i]?.getD .anonymous⟩ u =
      level (declarationNames n ps) u := by
  induction u <;> simp_all [level,declarationNames]

/-- Reading a template through the canonical names agrees with the history
naming at every constant whose canonical name is among the listed ones. -/
theorem sameTemplateWithin {h : Reserved.History} {n : Names} {L : List ConLeche.Name}
    (anon : ConLeche.Name.anonymous ∉ L)
    (names : ∀ i k, h i = some k → k ∈ L → n.constant i = k)
    (ps : List ConLeche.Name) (e : Expr)
    (within : namesWithin L (Reserved.namedTerm h ps e) = true) :
    Reserved.namedTerm h ps e = term (declarationNames n ps) id e := by
  have key (i : Nat) (look : L.contains ((h i).getD .anonymous) = true) :
      (h i).getD .anonymous = n.constant i := by
    cases hit : h i with
    | none => simp [hit] at look; exact absurd (List.contains_iff_mem.mp (by simpa [hit] using look)) anon
    | some k => exact (names i k hit (by simpa [hit] using List.contains_iff_mem.mp look)).symm
  unfold Reserved.namedTerm at within ⊢
  induction e with
  | bvar | natLit | strLit => rfl
  | sort => exact congrArg ConLeche.Expr.sort (sameLevels _)
  | const i us =>
    change ConLeche.Expr.const _ _ = ConLeche.Expr.const _ _
    congr 1
    · exact key _ within
    · apply List.map_congr_left; intros; apply sameLevels
  | proj i j e ih =>
    obtain ⟨pin,hr⟩ := Bool.and_eq_true_iff.mp within
    change ConLeche.Expr.proj ((h i).getD .anonymous) j _ = ConLeche.Expr.proj (n.constant i) j _
    rw [key _ pin,ih hr]
  | fvar i e ih => exact congrArg (ConLeche.Expr.fvar _) (ih within)
  | app f x fI xI | lam f x fI xI | pi f x fI xI =>
    obtain ⟨rf,rx⟩ := Bool.and_eq_true_iff.mp within
    simp only [term,fI rf,xI rx]
  | letE t v b it iv ib =>
    obtain ⟨tv,rb⟩ := Bool.and_eq_true_iff.mp within
    obtain ⟨rt,rv⟩ := Bool.and_eq_true_iff.mp tv
    simp only [term,it rt,iv rv,ib rb]


private theorem soundRecord : Reserved.record ConLeche.quotSoundName =
    some (.axiomDecl ConLeche.quotSoundA.toConstantVal) := by
  have h1 : ConLeche.quotSoundName ≠ ConLeche.Name.str .anonymous "optParam" := by decide
  have h2 : ConLeche.quotSoundName ≠ ConLeche.Name.str .anonymous "outParam" := by decide
  have h3 : ConLeche.quotSoundName ≠ ConLeche.Name.str .anonymous "semiOutParam" := by decide
  have h4 : ConLeche.quotSoundName ≠ ConLeche.eagerReduceName := by decide
  simp [Reserved.record,h1,h2,h3,h4]

/-- Authentication against the canonical record fixes the arity and the
translated type of the axiom. -/
theorem quotSoundStatement {xs : List Declaration} {d : Point} {n : Names}
    (names : ∀ i k, canonical xs i = some k →
      k ∈ [ConLeche.eqName,ConLeche.quotName,ConLeche.quotMkName] → n.constant i = k)
    (name : d.name = ConLeche.quotSoundName)
    (matched : Reserved.pointMatches (canonical xs) d = true) :
    d.value = .axiomDecl ∧ d.universes = 1 ∧
      term (declarationNames n [ConLeche.BasisDSL.uN]) id d.type =
        ConLeche.quotSoundA.toConstantVal.type := by
  rcases d with ⟨i,nm,u,t,v⟩
  dsimp only at name
  subst name
  cases v <;> simp [Reserved.pointMatches,soundRecord,Reserved.matchesType] at matched
  obtain ⟨⟨_,len⟩,eq⟩ := matched
  refine ⟨rfl,len,?_⟩
  have within : namesWithin [ConLeche.eqName,ConLeche.quotName,ConLeche.quotMkName]
      (Reserved.namedTerm (canonical xs) [ConLeche.BasisDSL.uN] t) = true := by
    rw [show [ConLeche.BasisDSL.uN] = ConLeche.quotSoundA.toConstantVal.levelParams from rfl,eq]
    decide
  exact (sameTemplateWithin (by decide) names _ t within).symm.trans
    (by rw [show [ConLeche.BasisDSL.uN] = ConLeche.quotSoundA.toConstantVal.levelParams from rfl]; exact eq)

theorem HistoryModel.quotSoundRecord {V : Type _} [ConLeche.SetTheory V] {xs Γ after d n a baseEnv}
    (s : HistoryModel V xs Γ n a baseEnv)
    (step : PointStep (fun p => p.name ∈ Reserved.protectedNames →
      Reserved.pointMatches (canonical xs) p = true) Γ d after)
    (name : d.name = ConLeche.quotSoundName) :
    d.value = .axiomDecl ∧ d.universes = 1 ∧
      term (declarationNames n [ConLeche.BasisDSL.uN]) id d.type =
        ConLeche.quotSoundA.toConstantVal.type ∧
      ConLeche.quotPredsOk s.env.find? .sound = true := by
  have matched : Reserved.pointMatches (canonical xs) d = true := by
    cases step with
    | admit _ auth => exact auth (by rw [name]; decide)
  obtain ⟨isAxiom,len,ty⟩ := quotSoundStatement (xs := xs) (n := n) (fun i k hit h => s.interprets.1 i k hit (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;> decide)) name matched
  have res : (ConLeche.quotSoundA.toConstantVal.type).constsResolve s.env = true := by
    rw [← ty]
    cases step with
    | admit _ _ closed u formation _ _ =>
      exact closedCheckResolves s.model (bindParameters s.agreements [ConLeche.BasisDSL.uN]).environment
        formation.choose_spec.1 closed.1
  have pre : ConLeche.quotPredsOk s.env.find? .sound = true := by
    open ConLeche ConLeche.BasisDSL in
      simp [quotSoundA, quotRel, piI, piA, ap2, ap3, cnst, srt, prop, bv,
        ConstantInfo.toConstantVal, Expr.constsResolve] at res
    simp [ConLeche.quotPredsOk,res.1.1,res.1.2,res.2]
  exact ⟨isAxiom,len,ty,pre⟩

/-- Admitting the canonical `Quot.sound` axiom. Its denotation is the point,
as the quotient basis extension fixes, so the axiom valuation must agree. -/
theorem HistoryModel.quotSoundExtension {V : Type _} [ConLeche.SetTheory V] {xs Γ after d n a baseEnv}
    (s : HistoryModel V xs Γ n a baseEnv) (earlier : Admits xs Γ)
    (step : PointStep (fun p => p.name ∈ Reserved.protectedNames →
      Reserved.pointMatches (canonical xs) p = true) Γ d after)
    (name : d.name = ConLeche.quotSoundName) (member : n.constant d.index = d.name)
    (pinned : PinnedNames (.point d :: xs) n)
    (vacant : s.env.find? (n.constant d.index) = none)
    (real : ∀ vs, vs.length = d.universes → a d.index vs = ptLeaf V vs) :
    Nonempty (s.Extension (.point d :: xs) after) := by
  let ci := ConLeche.quotPin .sound
  have hci : ci = ConLeche.quotSoundA := rfl
  have cn : ci.name = n.constant d.index := by rw [member,name]; rfl
  have fresh : Fresh Γ d.index := by cases step; assumption
  obtain ⟨isAxiom,len,ty,pre⟩ := s.quotSoundRecord step name
  have hfr : s.env.find? ci.name = none := by rw [cn]; exact vacant
  obtain ⟨m',val,blocks⟩ := declQuot consTransport s.model pre (Option.isNone_iff_eq_none.mpr hfr)
  have run : ConLeche.Semantics.DeclQuotRun s.env .sound ci.toConstantVal (s.env.consC ci) :=
    ⟨rfl,pre,Option.isNone_iff_eq_none.mpr hfr,rfl⟩
  have keep : Keeps s.env (s.env.consC ci) := keepsCons hfr
  have agree : AgreeOn s.env s.model.M m'.M := by rw [val]; exact agreeOn_MWith _ hfr
  have cover := quotCover s.model m' s.cover run blocks
  have found : (s.env.consC ci).find? (n.constant d.index) = some ci := cn ▸ s.env.find?_cons_self ci
  have old := transportCons (ci := ci) s.agreements (owned earlier).1 hfr
  have ag : CoreSoundness.Agreements after.1 after.2 n (s.env.consC ci) := by
    have next := pointAgreements earlier fresh old (fun _ => member)
      ⟨ci,found,by rw [len]; rfl,by decide,ty.symm⟩ (fun v h => by
        simp [isAxiom,PointValue.published?] at h)
    cases step
    exact next
  have prior := keep.interprets agree s.references s.interprets
  refine ⟨⟨⟨s.env.consC ci,m',cover,ag,⟨pinned,prior.2.1,?_,?_,?_⟩,?_,?_,?_⟩,keep,keepsTablesCons keep,agree⟩⟩
  · intro block mem
    exact prior.2.2.1 block ((List.mem_cons.mp mem).resolve_left (by intro h; contradiction))
  · intro q mem
    exact prior.2.2.2.1 q ((List.mem_cons.mp mem).resolve_left (by intro h; contradiction))
  · intro p hp
    rcases List.mem_cons.mp hp with he | hp
    · obtain rfl := Declaration.point.inj he
      refine ⟨ci,found,by rw [len]; rfl,ty.symm,fun vs hv => ?_⟩
      rw [val,← cn,MWith_self]
      simp [isAxiom,PointValue.body?,real vs (by simpa [len] using hv),quotLeafK]
    · exact prior.2.2.2.2 p hp
  · intro p hp v hv levels
    apply keep.references
    rcases List.mem_cons.mp hp with he | hp
    · obtain rfl := Declaration.point.inj he
      simp [isAxiom,PointValue.body?] at hv
    · exact s.references p hp v hv levels
  · cases step
    exact scopePublish s.scope (scopeCons cn s.interprets.2.1)
  · intro p hp k
    rcases List.mem_cons.mp hp with he | prev
    · obtain rfl := Declaration.point.inj he
      exact ⟨_,found.trans (congrArg some hci)⟩
    · obtain ⟨cv,hit⟩ := s.pointKinds p prev k
      exact ⟨cv,keep _ _ hit⟩

theorem HistoryModel.quotSound {V : Type _} [ConLeche.SetTheory V] {xs Γ after d n a baseEnv}
    (s : HistoryModel V xs Γ n a baseEnv) (earlier : Admits xs Γ)
    (step : PointStep (fun p => p.name ∈ Reserved.protectedNames →
      Reserved.pointMatches (canonical xs) p = true) Γ d after)
    (name : d.name = ConLeche.quotSoundName) (member : n.constant d.index = d.name)
    (pinned : PinnedNames (.point d :: xs) n)
    (vacant : s.env.find? (n.constant d.index) = none)
    (real : ∀ vs, vs.length = d.universes → a d.index vs = ptLeaf V vs) :
    Nonempty (HistoryModel V (.point d :: xs) after n a baseEnv) :=
  HistoryModel.Extension.nonemptyAfter (s.quotSoundExtension earlier step name member pinned vacant real)

end VLean.TermAdmission
