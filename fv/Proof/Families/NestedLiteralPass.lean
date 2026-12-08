import Proof.Families.NestedLiteralMajors
import Proof.Families.NestedLiteralRoot
import Proof.Families.NestedLiteralSeeds
import Proof.Families.NestedLiteralRules

/-!
The public pass, assembled from finite literal certificates. Inference,
normalization and the whole checker are never hypotheses. This module
collects the proved stages so that the remaining recursor argument can
consume the actual pass and its table invariant together.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedLiteralPass
open ConLeche VLean.FamilySoundness.NestedLiteralInference
  VLean.FamilySoundness.NestedLiteralFormers VLean.FamilySoundness.NestedLiteralCtors
  VLean.FamilySoundness.NestedLiteralMajors VLean.FamilySoundness.NestedLiteralStream
  VLean.Families.NestedLiteralRoot VLean.Families.NestedLiteralWalkRows
  VLean.Families.NestedLiteralSeeds

def formerEnv (env : Env) (p : BlockShape) (s : Level) (isRec : Bool) : Env :=
  consBlockInds (p.withSort s) isRec (p.members.map (·.declared)) 0 env

structure FormerCert (env : Env) (p : BlockShape) (s : Level) (params : List Expr) : Prop where
  nonempty : p.members ≠ []
  guards : ∀ m ∈ p.members, ConstantSyntax env m.cvT
  typed : ∀ m ∈ p.members, ∃ u, LiteralInfer env 0 m.cvT.type (.sort u)
  telescopes : ∀ m ∈ p.members, ∃ ds, m.cvT.type.stripPis (p.nP + m.nIdx) = some (ds,.sort s)
  parameters : params.length = p.nP
  opened : ∀ m ∈ p.members, ∃ body, openPisAtFvars p.nP m.cvT.type 0 = some (params,body)

theorem FormerCert.run {env : Env} {p : BlockShape} {s : Level} {params : List Expr}
    (h : FormerCert env p s params) (isRec : Bool) :
    checkBlockInds (pureOps .verified) env p isRec = .ok (formerEnv env p s isRec,p.withSort s) := by
  obtain ⟨m,rest,hm⟩ : ∃ m rest, p.members = m :: rest := by
    cases he : p.members with
    | nil => exact (h.nonempty he).elim
    | cons m rest => exact ⟨m,rest,rfl⟩
  exact checkBlockInds_of_literal hm h.guards h.typed h.telescopes h.parameters h.opened

structure ClassesCert (env : Env) (p : BlockShape) (params : List Expr)
    (rd : ClassRead) (Ms : List TargetMajor) : Prop where
  read : classRead p.nP (classNPcOf p (mkFEnv env)) p.recs = some rd
  scopeKeys : ∀ key ∈ rd.classes, ((classKeyCanon params key).ds.all
    (fun x => x.bvarB == 0 && x.fvarB ≤ p.nP)) = true
  majors : Pairs (fun key M => MajorLiteral (mkFEnv env) p params key M ∧
    PinsLiteral (mkFEnv env) p.nP M) (rd.classes.map (classKeyCanon params)) Ms
  members : (List.range p.k).all (fun t => (Ms.filter (·.member == some t)).length == 1) = true

theorem ClassesCert.run {env : Env} {p : BlockShape} {params : List Expr}
    {rd : ClassRead} {Ms : List TargetMajor} (h : ClassesCert env p params rd Ms) :
    checkBlockClasses (pureOps .verified) (mkFEnv env) p params = .ok (rd,Ms) :=
  checkBlockClasses_of_literal h.read h.scopeKeys h.majors h.members

structure RootCert (P : NestCtorNf → Prop) (env : Env) (p : BlockShape)
    (params holes : List Expr) : Prop where
  head : ∃ cv body, p.formers.head? = some cv ∧
    openPisAtFvars p.nP cv.type 0 = some (params,body)
  holesRead : nestHoles (p.nestCtx params env.find?) = some holes
  uniform : ∀ cs ∈ p.memberCtors, ∀ ctor ∈ cs,
    nestUniformOk (p.nestCtx params env.find?) ctor.1 = true
  walk : ∀ cs ∈ p.memberCtors, ∃ n,
    (∀ x ∈ cs, ∀ crest,
      nestCrest p.memberNames (p.lps.map .param) params holes
        (x.1.type.instantiateLevelParams x.1.levelParams (p.lps.map .param)) = some crest →
      n ≤ whnfWalkFuel crest) ∧
    VLean.Families.NestedLiteralWalkRows.LiteralWalkP P env (p.nestCtx params env.find?) n
      (.ctors [] [] ((p.nestCtx params env.find?).hiAt 0) (p.lps.map .param) params
        p.memberNames holes cs)
  fields : ∀ cs ∈ p.memberCtors, ∀ ctor ∈ cs,
    RootTele P env (p.nestCtx params env.find?) holes ctor

theorem RootCert.context {P : NestCtorNf → Prop} {env : Env} {p : BlockShape}
    {params holes : List Expr} (h : RootCert P env p params holes) :
    blockNestCtx (m := CheckM) p env.find? = .ok (p.nestCtx params env.find?,holes) := by
  obtain ⟨cv,body,head,opened⟩ := h.head
  simp [blockNestCtx,head,opened,h.holesRead,unwrapOr,bind,Except.bind,pure,Except.pure]

theorem RootCert.run {P : NestCtorNf → Prop} {env : Env} {p : BlockShape}
    {params holes : List Expr} (h : RootCert P env p params holes) :
    ∃ outs pos, checkBlockPositivity (pureOps .verified) env env.find? p = .ok (outs,pos) ∧
      RInvP P pos [] := by
  obtain ⟨cv,body,head,opened⟩ := h.head
  obtain ⟨outs,pos,run,rows⟩ := checkBlockPositivity_of_literal head opened h.holesRead h.uniform h.walk h.fields
  have active : pos.active = [] := by
    obtain ⟨cv',params',body',holes',outs',head',opened',holesRead',_,root',_,_,_⟩ :=
      checkBlockPositivity_inv (show PositivityRun (pureOps .verified) env env.find? p
        (nestOutKinds outs) (outs.map (·.map (·.2))) pos from ⟨outs,run,rfl,rfl⟩)
    rw [head] at head'
    obtain rfl := Option.some.inj head'
    rw [opened] at opened'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj opened')
    rw [h.holesRead] at holesRead'
    obtain rfl := Option.some.inj holesRead'
    obtain ⟨outs₀,pos₀,root₀,inv₀,_,_,_⟩ := nestRoot_literalRows (P := P)
      (env := env) (ctx := p.nestCtx params env.find?) (holes := holes) p.memberCtors {}
      ⟨rfl,fun e he => by simp at he⟩ h.walk
    have same := congrArg Prod.snd (Except.ok.inj (root₀.symm.trans root'))
    change pos₀ = pos at same
    rw [← same]
    exact inv₀.1

  exact ⟨outs,pos,run,active,rows⟩

theorem pass_of_literal {P : NestCtorNf → Prop} {env : Env} {p : BlockShape} {s : Level}
    {params holes : List Expr} {rd : ClassRead} {Ms : List TargetMajor} (isRec : Bool)
    (formers : FormerCert env p s params)
    (ctors : ∀ m ∈ p.members, ∀ c ∈ m.ctors,
      CtorLiteral (formerEnv env p s isRec) (formerEnv env p s isRec) m.cvT.name p.lps p.nP m.nIdx s
        (p.withSort s).isProp p.large m.cvT c.1 c.2)
    (classes : ClassesCert (formerEnv env p s isRec) (p.withSort s) params rd Ms)
    (root : RootCert P (formerEnv env p s isRec) (p.withSort s) params holes)
    (seeds : ∀ seed ∈ classSeeds ((p.withSort s).nestCtx params (formerEnv env p s isRec).find?) holes Ms,
      SeedCert P (formerEnv env p s isRec)
        ((p.withSort s).nestCtx params (formerEnv env p s isRec).find?) seed) :
    ∃ q, checkBlockPass (pureOps .verified) env p isRec = .ok q ∧
      q.env₁ = formerEnv env p s isRec ∧ q.p = p.withSort s ∧ q.params = params ∧
      q.rd = rd ∧ q.cls = Ms ∧ ∀ e ∈ q.tbl.toList, P e := by
  have formerRun := formers.run isRec
  have ctorRun := checkBlockCtors_of_literal (p := p.withSort s) p.members ctors
  have classRun := classes.run
  have ctxRun := root.context
  obtain ⟨outs,pos,rootRun,inv⟩ := root.run
  obtain ⟨st,seedRun,stInv⟩ := nestSeeds_literalRows _ pos inv seeds
  refine ⟨⟨formerEnv env p s isRec,p.withSort s,nestOutKinds outs,params,rd,Ms,st.ctorNfs⟩,?_,
    rfl,rfl,rfl,rfl,rfl,stInv.2⟩
  have membersEq : (p.withSort s).members = p.members := rfl
  have ctxParams : ((p.withSort s).nestCtx params (formerEnv env p s isRec).find?).params = params := rfl
  simp only [checkBlockPass,formerRun,membersEq,ctorRun,ctxRun,ctxParams,classRun,rootRun,seedRun,
    bind,Except.bind,pure,Except.pure]

end VLean.FamilySoundness.NestedLiteralPass
