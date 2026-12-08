import Proof.TermAdmission.PublicPointModel
import Proof.TermAdmission.HistoryModel

set_option autoImplicit false
namespace VLean.TermAdmission
open ConLeche ConLeche.Model ConLeche.Sem ConLeche.SetTheory

/-- The extra operation law in con-leche's definition installer. The rows
which type the actual stored body need not come from con-leche's checker. -/
theorem certifiedDivisionLaws {V : Type _} [SetTheory V] {E : Env} (m : EnvModel V E)
    (off : OffBase E m.M) {c : Name} {t v : ConLeche.Expr} {hint : ReducibilityHint}
    (ordinary : c ∉ natOpNames) (op : c ∈ natDivModNames)
    (vacant : E.find? c = none)
    (wf : EnvWF (E.consC (.defnInfo ⟨c,[],t⟩ v hint)))
    (guard : divModEnvGuard (E.consC (.defnInfo ⟨c,[],t⟩ v hint)) c = true)
    {ps : NatOpPinSet}
    (certs : checkDivModCerts (pureOps .verified) E c v
      (divModCertStmts c) (divModCertProofs ps c) = .ok true)
    (nf : v.hasFvar = false) (nb : v.looseBVarsBounded 0 = true)
    (nl : v.allLevelParamsDefined [] = true)
    (row : ∀ φ : Name → Nat, WellDenoted m.M φ σ₀ ρ₀ v ∧
      eval m.M φ σ₀ ρ₀ v ∈ˢ eval m.M φ σ₀ ρ₀ t) :
    OwnedLaws (E.consC (.defnInfo ⟨c,[],t⟩ v hint)) (MWith m.M c (valueLeaf m.M [] v)) := by
  have agr := agreeOn_MWith (M := m.M) (valueLeaf m.M [] v) vacant
  refine ⟨consTransport.nat_ops m vacant wf agr ordinary,?_,
    recRulesS_cons_fresh consTransport m vacant wf agr (fun _ _ _ _ _ h => nomatch h),
    consTransport.tower_ok m vacant wf agr⟩
  apply divModS_install m.wf (fun φ => inferClaimV m off φ) (fun φ => defEqClaimV m off φ)
    m.laws.div_mod m.laws.nat_ops m.laws.eq_law m.laws.basis_pinned
    (fun _ _ hf => m.constTyS hf) op vacant guard certs nf nb
    (fun φ => (row φ).1) (fun φ => (row φ).2) agr
  intro φ
  rw [MWith_self]
  exact eval_congr_φ (ps := []) (fun _ h => nomatch h) ρ₀ nl


open Core Core.Admission CoreSoundness

def divisionRecord (n : Names) (d : Point) (v : VLean.Expr) : ConstantInfo :=
  let tr := term (declarationNames n []) id
  .defnInfo ⟨n.constant d.index,[],tr d.type⟩ (tr v) .abbrev

private theorem monoBounds {n : Names} {e : VLean.Expr} (closed : Families.Closed 0 e) :
    let t := term (declarationNames n []) id e
    t.hasFvar = false ∧ t.looseBVarsBounded 0 = true ∧ t.allLevelParamsDefined [] = true := by
  obtain ⟨fv,lb,lvs⟩ := closed
  refine ⟨?_,ConLeche.Expr.looseBVarsBounded_iff.mpr (by rw [boundedTerm,lb]; exact Nat.le_refl _),
    termLevelsDefined _ _ _ lvs⟩
  clear lb lvs
  induction e <;> simp_all [VLean.Expr.fvb,term,ConLeche.Expr.hasFvar]

private theorem certifiedName {k : Name} (e : k ∈ natDivModNames) :
    litGuardNames.contains k = false ∧ reservedBasisNames.contains k = false ∧
      k ∉ reduceOpNames ∧ k ∉ natOpNames := by
  simp only [natDivModNames,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Install the authenticated body at its history position. The body and type
are justified by the admission derivation. Only the arithmetic equations
need the independent checker certificate. -/
theorem certifiedDivisionModel {V : Type _} [SetTheory V] {Γ after : Families.Context}
    {d : Point} {auth : Point → Prop} (step : PointStep auth Γ d after)
    {n : Names} {E : Env} (m : EnvModel V E)
    (ag : Agreements Γ.1 Γ.2 (declarationNames n []) E)
    (off : OffBase E m.M) (cover : LfpCover m [])
    (member : n.constant d.index ∈ natDivModNames)
    (fresh : E.find? (n.constant d.index) = none)
    (arity : d.universes = 0)
    {v : VLean.Expr} (body : d.value = .definition v)
    (guard : divModEnvGuard (E.consC (divisionRecord n d v)) (n.constant d.index) = true)
    {ps : NatOpPinSet}
    (certs : checkDivModCerts (pureOps .verified) E (n.constant d.index)
      (term (declarationNames n []) id v) (divModCertStmts (n.constant d.index))
      (divModCertProofs ps (n.constant d.index)) = .ok true) :
    ∃ m' : EnvModel V (E.consC (divisionRecord n d v)), AgreeOn E m.M m'.M ∧
      LfpCover m' [] ∧ m'.M (n.constant d.index) = valueLeaf m'.M [] (term (declarationNames n []) id v) := by
  cases step with
  | admit freshSrc _ closed u sort bodies _ =>
    let k := n.constant d.index
    let tr := term (declarationNames n []) id
    let ci := divisionRecord n d v
    obtain ⟨bc,bt⟩ := bodies v (by simp [body,PointValue.body?])
    let typed : Typing Γ.1 Γ.2 d.type v True := ⟨⟨_,u,sort.choose_spec⟩,fun _ => bt⟩
    have rows := pointSemantics m ag typed closed.1 closed.2.1 (fun _ => ⟨bc.1,bc.2.1⟩)
    have rt : (tr d.type).constsResolve E := closedCheckResolves m ag.environment sort.choose_spec.1 closed.1
    have rv : (tr v).constsResolve E := closedCheckResolves m ag.environment bt.choose_spec.1 bc.1
    obtain ⟨lvTy,bvTy,uTy⟩ := monoBounds (n := n) (arity ▸ closed)
    obtain ⟨lvV,bvV,uV⟩ := monoBounds (n := n) (arity ▸ bc)
    let L := valueLeaf m.M [] (tr v)
    have agree := agreeOn_MWith (M := m.M) L fresh
    have wf : EnvWF (E.consC ci) := by
      apply EnvWF.cons (c := ci) (litShapeOk_of_not_lit (certifiedName member).1) m.wf _
        (.of_not_ind (fun _ _ h => nomatch h)) (.of_not_ctor (fun _ _ _ _ h => nomatch h))
        (.of_not_rec (fun _ _ _ _ _ h => nomatch h))
      exact ⟨lvTy,uTy,Expr.constsResolve_mono rt,bvTy,
        (fun cv v' hint h => by
          change ConstantInfo.defnInfo ⟨k,[],tr d.type⟩ (tr v) .abbrev = .defnInfo cv v' hint at h
          cases h
          exact ⟨lvV,uV,Expr.constsResolve_mono rv,bvV⟩),
        (fun _ _ _ _ _ h => nomatch h)⟩
    have ty : ConstTy (MWith m.M k L) ci := by
      apply constTyS_of_rows (c₀ := ci) m fresh rt
      intro vs _
      exact ⟨(rows _).1,((rows _).2 trivial).2⟩
    have defn : Defn (MWith m.M k L) ci := by
      intro cv w hint h vs
      change ConstantInfo.defnInfo ⟨k,[],tr d.type⟩ (tr v) .abbrev = .defnInfo cv w hint at h
      cases h
      change MWith m.M k L k vs = _ ∧ _
      rw [MWith_self]
      exact ⟨eval_congr_M agree _ rv,(WD_congr_M agree _ rv).mp ((rows _).2 trivial).1⟩
    obtain ⟨m',hM,hB⟩ := harvestCons m (c₀ := ci) L fresh wf (certifiedName member).2.1
      (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h) ty defn
      (reduceOpsS_cons_fresh m.laws.reduce_ops fresh agree (Or.inr (certifiedName member).2.2.1))
      (certifiedDivisionLaws m off (certifiedName member).2.2.2 member fresh wf guard certs lvV bvV uV
        (fun φ => (rows φ).2 trivial)) (consTransport.lfp m fresh wf agree)
    have agr : AgreeOn E m.M m'.M := hM ▸ agree
    refine ⟨m',agr,cover.consValue fresh hB (fun _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h),?_⟩
    funext vs
    calc
      m'.M (n.constant d.index) vs = L vs := by rw [hM]; exact congrFun (MWith_self ..) vs
      _ = valueLeaf m'.M [] (tr v) vs := eval_congr_M agr _ rv

theorem HistoryModel.certifiedDivisionExtension {V : Type _} [SetTheory V]
    {prior Γ Δ p auth n a base} (s : HistoryModel V prior Γ n a base) (earlier : Admits prior Γ)
    (step : PointStep auth Γ p Δ)
    (pinned : PinnedNames (.point p :: prior) n)
    (key : n.constant p.index = p.name)
    (member : p.name ∈ natDivModNames)
    (vacant : s.env.find? p.name = none)
    (arity : p.universes = 0)
    {v : VLean.Expr} (body : p.value = .definition v)
    (guard : divModEnvGuard (s.env.consC (divisionRecord n p v)) p.name = true)
    {ps : NatOpPinSet}
    (certs : checkDivModCerts (pureOps .verified) s.env p.name
      (term (declarationNames n []) id v) (divModCertStmts p.name) (divModCertProofs ps p.name) = .ok true) :
    Nonempty (s.Extension (.point p :: prior) Δ) := by
  let ci := divisionRecord n p v
  let E := s.env.consC ci
  let m := s.model.normalize
  have vac : s.env.find? ci.name = none := by
    change s.env.find? (n.constant p.index) = none
    rw [key]; exact vacant
  obtain ⟨m',agree,cover,bodyRead⟩ :=
    certifiedDivisionModel step m (bindParameters s.agreements [])
      s.model.normalize_offBase (s.cover.ofLfpBlocks s.model.normalize_lfpBlocks)
      (key ▸ member) vac arity body (key ▸ guard) (key ▸ certs)
  have keep : Keeps s.env E := keepsCons vac
  have seen : E.find? (n.constant p.index) = some ci := s.env.find?_cons_self ci
  have old := keep.interprets agree s.references s.normalizedInterprets
  have ga := transportCons (ci := ci) s.agreements (owned earlier).1 vac
  have age : Agreements Δ.1 Δ.2 n E := by
    cases step with
    | admit fresh =>
      apply pointAgreements earlier fresh ga (fun _ => key)
        ⟨ci,seen,arity.symm,List.nodup_nil,rfl⟩
      intro w hw
      have eq : v = w := Option.some.inj (by simpa only [body,PointValue.published?] using hw)
      rw [← eq]
      exact ⟨_,.abbrev,seen⟩
  refine ⟨⟨⟨E,m',cover,age,⟨pinned,old.2.1,?_,?_,?_⟩,?_,?_,?_⟩,keep,keepsTablesCons keep,
    fun k hk => (s.model.normalize_agree k hk).trans (agree k hk)⟩⟩
  · intro b mem; exact old.2.2.1 b ((List.mem_cons.mp mem).resolve_left (by intro h; contradiction))
  · intro q mem; exact old.2.2.2.1 q ((List.mem_cons.mp mem).resolve_left (by intro h; contradiction))
  · intro d hd
    rcases List.mem_cons.mp hd with he | hd
    · obtain rfl := Core.Admission.Declaration.point.inj he
      refine ⟨ci,seen,arity.symm,rfl,fun vs _ => ?_⟩
      rw [bodyRead]
      simp only [body,PointValue.body?,ci,divisionRecord,ConstantInfo.toConstantVal,valueLeaf,evaluate]
    · exact old.2.2.2.2 d hd
  · intro d mem w hw levels
    apply keep.references
    rcases List.mem_cons.mp mem with he | hd
    · obtain rfl := Core.Admission.Declaration.point.inj he
      cases step with
      | admit _ _ _ _ _ bodies =>
        exact closedCheckResolves s.model (bindParameters s.agreements levels).environment
          (bodies w hw).2.choose_spec.1 (bodies w hw).1.1
    · exact s.references d hd w hw levels
  · cases step
    exact scopePublish s.scope (scopeCons rfl s.interprets.2.1)
  · intro d hd k
    rcases List.mem_cons.mp hd with he | hd
    · obtain rfl := Core.Admission.Declaration.point.inj he
      simp [body,PointValue.kind] at k
    · obtain ⟨cv,hit⟩ := s.pointKinds d hd k
      exact ⟨cv,keep _ _ hit⟩

end VLean.TermAdmission
