import Proof.TermAdmission.HistoryModel
import ConLeche.Model.AxiomMem

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness
open ConLeche.Model ConLeche.SetTheory

/-- An auxiliary theorem can carry a different proof. Formation at Prop
forces its existing interpretation and the newly checked body to be the
same proof point at each declared universe instance. -/
theorem HistoryModel.reuseTheoremExtension {V : Type _} [ConLeche.SetTheory V] {xs Γ after d auth n a base}
    (s : HistoryModel V xs Γ n a base) (earlier : Admits xs Γ) (step : PointStep auth Γ d after)
    {v : Expr} (body : d.value = .theoremDecl v) (pinned : PinnedNames (.point d :: xs) n)
    (name : d.name ∈ Reserved.protectedNames → n.constant d.index = d.name)
    {ci : ConLeche.ConstantInfo} (hit : s.env.find? (n.constant d.index) = some ci)
    (len : ci.toConstantVal.levelParams.length = d.universes) (distinct : ci.toConstantVal.levelParams.Nodup)
    (ty : ci.toConstantVal.type = term (declarationNames n ci.toConstantVal.levelParams) id d.type) :
    Nonempty (s.Extension (.point d :: xs) after) := by
  apply s.reuseExtension step pinned (kinded := fun k => by simp [body,PointValue.kind] at k)
  · cases step with
    | admit fresh =>
      exact pointAgreements earlier fresh s.agreements name ⟨ci,hit,len,distinct,ty⟩
        (fun _ h => by simp [body,PointValue.published?] at h)
  intro other found vs hv
  have eq := Option.some.inj (found.symm.trans hit)
  subst other
  let ps := ci.toConstantVal.levelParams
  let φ := ConLeche.Level.assign ps vs
  let ag := bindParameters s.agreements ps
  have mval := (s.model.const_ty _ ci hit vs (hv.trans len.symm)).2
  rw [ty] at mval
  cases step with
  | admit _ _ closed u sort bodies prop =>
    obtain ⟨T,ct,rt⟩ := sort
    obtain ⟨sc,cv⟩ := bodies v (by simp [body,PointValue.body?])
    have zero := prop v body
    have mem := (TermAdmission.formedInUniverse s.model ag ct rt closed.1 closed.2.1 φ).2
    rw [zeroLevel _ _ _ zero] at mem
    have point := TermAdmission.proofBodyAtZero s.model ag ct rt zero
      (v := v) ⟨⟨T,u,ct,rt⟩,fun _ => cv⟩ closed.1 closed.2.1 sc.1 sc.2.1 φ
    simpa only [body,PointValue.body?,evaluate,ConLeche.Model.evalS,φ,ps] using
      (mem_univ_zero mem mval).trans point.symm

theorem HistoryModel.reuseTheorem {V : Type _} [ConLeche.SetTheory V] {xs Γ after d auth n a base}
    (s : HistoryModel V xs Γ n a base) (earlier : Admits xs Γ) (step : PointStep auth Γ d after)
    {v : Expr} (body : d.value = .theoremDecl v) (pinned : PinnedNames (.point d :: xs) n)
    (name : d.name ∈ Reserved.protectedNames → n.constant d.index = d.name)
    {ci : ConLeche.ConstantInfo} (hit : s.env.find? (n.constant d.index) = some ci)
    (len : ci.toConstantVal.levelParams.length = d.universes) (distinct : ci.toConstantVal.levelParams.Nodup)
    (ty : ci.toConstantVal.type = term (declarationNames n ci.toConstantVal.levelParams) id d.type) :
    Nonempty (HistoryModel V (.point d :: xs) after n a base) :=
  HistoryModel.Extension.nonemptyAfter (s.reuseTheoremExtension earlier step body pinned name hit len distinct ty)

/-- An auxiliary axiom whose type is a proposition agrees with every
valid realizer at its declared level instances. -/
theorem HistoryModel.reuseProofAxiomExtension {V : Type _} [ConLeche.SetTheory V] {xs Γ after d auth n a base}
    (s : HistoryModel V xs Γ n a base) (earlier : Admits xs Γ) (step : PointStep auth Γ d after)
    (axiomKind : d.value = .axiomDecl) (pinned : PinnedNames (.point d :: xs) n)
    (name : d.name ∈ Reserved.protectedNames → n.constant d.index = d.name)
    {ci : ConLeche.ConstantInfo} (hit : s.env.find? (n.constant d.index) = some ci)
    (len : ci.toConstantVal.levelParams.length = d.universes) (distinct : ci.toConstantVal.levelParams.Nodup)
    (ty : ci.toConstantVal.type = term (declarationNames n ci.toConstantVal.levelParams) id d.type)
    (prop : ∀ vs, vs.length = d.universes → evaluate V s.model.M n ci.toConstantVal.levelParams vs d.type ∈ˢ univ 0)
    (real : AxiomMembership s.model.M n d (a d.index)) (stored : ∃ cv, ci = .axiomInfo cv) :
    Nonempty (s.Extension (.point d :: xs) after) := by
  apply s.reuseExtension step pinned
    (kinded := fun _ => by obtain ⟨cv,rfl⟩ := stored; exact ⟨cv,hit⟩)
  · cases step with
    | admit fresh =>
      exact pointAgreements earlier fresh s.agreements name ⟨ci,hit,len,distinct,ty⟩
        (fun _ h => by simp [axiomKind,PointValue.published?] at h)
  intro other found vs hv
  have eq := Option.some.inj (found.symm.trans hit)
  subst other
  have old := (s.model.const_ty _ ci hit vs (hv.trans len.symm)).2
  rw [ty] at old
  have newValue := real _ vs distinct len hv
  exact (mem_univ_zero (prop vs hv) old).trans (by simpa only [axiomKind,PointValue.body?] using
    (mem_univ_zero (prop vs hv) newValue).symm)

theorem HistoryModel.reuseProofAxiom {V : Type _} [ConLeche.SetTheory V] {xs Γ after d auth n a base}
    (s : HistoryModel V xs Γ n a base) (earlier : Admits xs Γ) (step : PointStep auth Γ d after)
    (axiomKind : d.value = .axiomDecl) (pinned : PinnedNames (.point d :: xs) n)
    (name : d.name ∈ Reserved.protectedNames → n.constant d.index = d.name)
    {ci : ConLeche.ConstantInfo} (hit : s.env.find? (n.constant d.index) = some ci)
    (len : ci.toConstantVal.levelParams.length = d.universes) (distinct : ci.toConstantVal.levelParams.Nodup)
    (ty : ci.toConstantVal.type = term (declarationNames n ci.toConstantVal.levelParams) id d.type)
    (prop : ∀ vs, vs.length = d.universes → evaluate V s.model.M n ci.toConstantVal.levelParams vs d.type ∈ˢ univ 0)
    (real : Realizers V (.point d :: xs) a) (stored : ∃ cv, ci = .axiomInfo cv) :
    Nonempty (HistoryModel V (.point d :: xs) after n a base) :=
  HistoryModel.Extension.nonemptyAfter (s.reuseProofAxiomExtension earlier step axiomKind pinned name hit len distinct ty prop
    (real [] d xs rfl axiomKind n s.env s.model s.interprets) stored)

open ConLeche.Sem ConLeche.SetModel

/-- Both axioms in the export closure for this toolchain have proposition
types. Their realizers can therefore be identified with the stored value. -/
theorem propextInProp {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env}
    (m : EnvModel V E) (eq : (E.find? ConLeche.eqName).isSome)
    (φ : ConLeche.Name → Nat) : evalS m.M φ ConLeche.propextA.type ∈ˢ (univ 0 : V) := by
  obtain ⟨ci,found,params⟩ := m.laws.basis_pinned.eqStored eq
  have law (A B : V) (ha : A ∈ˢ (univ 0 : V)) (hb : B ∈ˢ (univ 0 : V)) :
      app (app (app (m.M ConLeche.eqName [1]) (univ 0)) A) B = eqv A B :=
    (m.laws.eq_law ci _ found params 1 (univ 0) A B (univ_mem_univ 0) ha hb).1
  unfold evalS
  rw [propext_type_eq rfl,univ_zero]
  simp only [eval_forallE,eval_app,eval_const,eval_bvar,eval_sort,ConLeche.push,List.map,ConLeche.Level.eval]
  exact piV_mem_univZero_of fun A ha => piV_mem_univZero_of fun B hb =>
    piV_mem_univZero_of fun _ _ => by rw [law A B ha hb]; exact eqv_mem_univZero A B

theorem quotSoundInProp {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env}
    (m : EnvModel V E) (eq : (E.find? ConLeche.eqName).isSome)
    (q : (E.find? ConLeche.quotName).isSome) (mk : (E.find? ConLeche.quotMkName).isSome)
    (φ : ConLeche.Name → Nat) : evalS m.M φ ConLeche.quotSoundA.toConstantVal.type ∈ˢ (univ 0 : V) := by
  unfold evalS
  rw [eval_quotSoundA_type _ _ (quotLeaf_of m.laws.basis_pinned q _) (quotMkLeaf_of m.laws.basis_pinned mk _)
    (eqAt_of_laws m.laws.eq_law m.laws.basis_pinned eq _),univ_zero]
  exact piV_mem_univZero_of fun _ _ => piV_mem_univZero_of fun _ _ =>
    piV_mem_univZero_of fun _ _ => piV_mem_univZero_of fun _ _ =>
      piV_mem_univZero_of fun _ _ => eqv_mem_univZero _ _

end VLean.TermAdmission
