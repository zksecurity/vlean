import Proof.Families.RecursiveSemanticSplit
import Proof.Families.IndexedFire
import Proof.Families.RuleInputs

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- The ι law of a recursive member's rule, from the right-hand side's
computation at fitting arguments and the fit of the generated calls.
The right-hand side mentions the recursor itself, so it is read in the
post-recursor model `M` throughout; only the universe instantiation is
transported. -/
theorem RecursiveFrame.iotaOfComputation {ann Γ b member roles} (o : RecursiveFrame roles ann Γ b member)
    (family : RecursiveMember roles ann Γ b member) (n : Names) (j : Fin member.ctors.length)
    (branches : ∀ j : Fin member.ctors.length, RecursiveBranchReadout o n j)
    (cc : Closed b.numUniverses member.ctors[j].type)
    (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (rhsClosed : Closed (b.numUniverses+b.large.toNat) member.ctors[j].rhs)
    {E F : ConLeche.Env} (m : EnvModel V E)
    (M₀ : ConLeche.Name → List Nat → V) (isorts : List (List ConLeche.Level))
    (formers : let G := withTypes Γ b roles b.formers; Agreements G.1 G.2 n E)
    (recorded : (BlockData.ofRun M₀ (o.shape n) isorts).toLfp ∈ m.lfpBlocks)
    (own : LfpOwn E (BlockData.ofRun M₀ (o.shape n) isorts).toLfp)
    (split : ∀ ψ, (recursiveRecursorFamily m _ recorded (Nat.zero_lt_succ _) ψ
      (member.recursor.translate n b.recFormals).type (b.motiveUniverse n ψ)
      (recursiveBranchCalls branches M₀ ψ)).Split)
    (extended : EnvExtS E F) {M : ConLeche.Name → List Nat → V} (agree : AgreeOn E m.M M)
    (leaf : ∀ vals : List Nat, let ψ := ConLeche.Level.assign b.recFormals vals
      M (n.constant member.recursor.index) vals =
        ((recursiveRecursorFamily m _ recorded (Nat.zero_lt_succ _) ψ
          (member.recursor.translate n b.recFormals).type (b.motiveUniverse n ψ)
          (recursiveBranchCalls branches M₀ ψ)).fam (split ψ)).leaf 0)
    (computes : ∀ vals : List Nat, vals.length = b.recFormals.length →
      let ψ := ConLeche.Level.assign b.recFormals vals
      let G := recursiveRecursorFamily m _ recorded (Nat.zero_lt_succ _) ψ
        (member.recursor.translate n b.recFormals).type (b.motiveUniverse n ψ)
        (recursiveBranchCalls branches M₀ ψ)
      ∀ front fs : List V,
        FitsS (teleS m.M ψ o.prefixVars.length (member.recursor.translate n b.recFormals).type) front →
        FitsS (teleS m.M ψ (b.numParams+member.ctors[j].numFields)
          (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type)
          (front.take b.numParams ++ fs) →
        appList (evalS M ψ (blockRule b n member.ctors[j]).rhs) (front ++ fs) =
          appList (front.getD (b.numParams+1+j) empty)
            (fs ++ ((branches j).generated M₀ ψ (front.take b.numParams) fs).map (fun q =>
              lamTele q.tele (fun bs => appList ((G.fam (split ψ)).leaf q.t) (front ++ q.is bs ++ [q.x bs])))) ∧
        SpineOk (evalS M ψ (blockRule b n member.ctors[j]).rhs) (front ++ fs))
    (callFits : ∀ vals : List Nat, vals.length = b.recFormals.length →
      let ψ := ConLeche.Level.assign b.recFormals vals
      let D := (BlockData.ofRun M₀ (o.shape n) isorts).toLfp
      let G := recursiveRecursorFamily m _ recorded (Nat.zero_lt_succ _) ψ
        (member.recursor.translate n b.recFormals).type (b.motiveUniverse n ψ)
        (recursiveBranchCalls branches M₀ ψ)
      ∀ front ix fs : List V,
        FitsS (teleS m.M ψ o.prefixVars.length (member.recursor.translate n b.recFormals).type) front →
        FitsS (D.params ψ) (front.take b.numParams) →
        FitsS (D.ids 0 ψ (front.take b.numParams)) ix →
        D.HFits ψ (front.take b.numParams) (D.carrier ψ (front.take b.numParams))
          (ptAt (D.u 0 ψ) (mkTower ix)) 0 j fs →
        ∀ q ∈ recursiveBranchCalls branches M₀ ψ front 0 j fs, q.t < 1 ∧
          ∀ bs, FitsS q.tele bs → FitsS (G.T q.t) (front ++ q.is bs ++ [q.x bs]))
    (stored : E.find? (n.constant member.ctors[j].index) = some (.ctorInfo
      (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)) b.numParams member.ctors[j].numFields
      (n.constant member.former.index)))
    (resolved : (member.recursor.translate n b.recFormals).type.constsResolve E = true)
    (graded : ∀ ψ, WellDenoted m.M ψ ConLeche.σ₀ ConLeche.ρ₀ (member.recursor.translate n b.recFormals).type)
    (φ : ConLeche.Name → Nat) : GenIotaLaw F M φ (n.constant member.recursor.index)
      (member.recursor.translate n b.recFormals) (b.recPrefix+member.numIndices) b.recPrefix
      (blockRule b n member.ctors[j]) := by
  let D := (BlockData.ofRun M₀ (o.shape n) isorts).toLfp
  let cv := member.recursor.translate n b.recFormals
  let ctor := member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)
  let rl := blockRule b n member.ctors[j]
  let rP := b.recPrefix
  let nI := member.numIndices
  have hc : 0 < D.k := Nat.zero_lt_succ _
  have ct := o.ctorAt n j
  have nm : D.ctorName 0 j = rl.ctor := congrArg (·.1.name) ct
  have nf : D.nF 0 j = member.ctors[j].numFields := congrArg Prod.snd ct
  have count : D.nctors 0 = member.ctors.length := by change (member.ctors.map _).length = _; simp
  have ord : j.val < D.nctors 0 := by rw [count]; exact j.isLt
  have rp : rP = D.nP+1+D.nctors 0 := by
    rw [count]; simp [rP,Block.recPrefix,Block.constructors,family.single,List.zipIdx]; rfl
  have enough : D.nP ≤ rP := by omega
  have idx : D.nIdx 0 = nI := rfl
  have uq (q : ConLeche.Name) (hq : q ∈ D.lps) : q ∈ cv.levelParams := by
    change q ∈ familyFormals b.numUniverses at hq
    change q ∈ b.recFormals; unfold Block.recFormals; split <;> simp [hq]
  have lev := plainRuleLevels m D recorded hc cv (b.motiveUniverse n) extended φ
    ord nm.symm (by rfl : rl.fire = .plain) (familyFormalsDistinct _) uq
  have levels := (genLv_of (recRuleLevelsS_plain (rl := rl) rfl) lev).1
  have arity : b.recFormals.length = b.numUniverses+b.large.toNat := by
    cases flag : b.large <;> simp [Block.recFormals,flag,familyFormals]
  have slot := m.wf.consts _ (ConLeche.Env.find?_mem stored)
  have ext := extended.find _ _ stored
  change F.find? rl.ctor = some (.ctorInfo ctor _ _ _) at ext
  intro us hus _ cj np f parent hit usj xs ys hx hy husj sub _ _ pin fr fy agreeP
  change F.find? rl.ctor = _ at hit
  rw [ext] at hit
  cases hit
  let ψ := ConLeche.Level.assign cv.levelParams (lv φ us)
  have valsLen : (lv φ us).length = b.recFormals.length := by
    simp only [lv,List.length_map]; exact hus
  let x := ctorApp M φ rl usj ys
  have inst : lv φ usj = D.lps.map ψ := levels us hus ctor _ _ _ ext usj husj (by
    change _ = ConLeche.Level.substFn φ ctor.levelParams (cmpLevels rl b.numParams cv ctor (D.nP+1+D.nctors 0) us)
    rw [← rp]; exact sub)
  have stored' : E.find? (D.ctorName 0 j) = some (.ctorInfo ctor D.nP (D.nF 0 j) (n.constant member.former.index)) := by
    rw [nm,nf]; exact stored
  have known : (E.find? rl.ctor).isSome = true := by change (E.find? (n.constant member.ctors[j].index)).isSome = true; rw [stored]; rfl
  have fired : x = appList (m.M (D.ctorName 0 j) (lv φ usj)) ys := by
    unfold x ctorApp
    rw [nm,agree rl.ctor known]
  have definedR : cv.type.allLevelParamsDefined cv.levelParams = true :=
    templateLevels n _ _ (arity ▸ rc.2.2)
  have thisFit : FitsS (teleS m.M ψ (rP+nI+1) cv.type) (xs ++ [x]) := by
    change FitsS (teleS M φ _ (cv.type.instantiateLevelParams cv.levelParams us)) _ at fr
    rw [teleS_instLevels_assign hus definedR] at fr
    unfold teleS at fr
    rwa [← evalTele_congr_M agree _ ConLeche.ρ₀ resolved] at fr
  have ctorRefs : (ctor.type.instantiateLevelParams ctor.levelParams usj).constsResolve E = true := by
    rw [ConLeche.Expr.constsResolve_instantiateLevelParams]
    exact slot.2.2.1
  have fitC : FitsS (teleS m.M φ ys.length (ctor.type.instantiateLevelParams ctor.levelParams usj)) ys := by
    change FitsS (teleS M φ _ (ctor.type.instantiateLevelParams ctor.levelParams usj)) _ at fy
    unfold teleS at fy
    rwa [← evalTele_congr_M agree _ ConLeche.ρ₀ ctorRefs] at fy
  have blockOk := m.lfp_ok D recorded
  have hyD : ys.length = D.nP + D.nF 0 j := by rw [nf]; exact hy
  obtain ⟨ctorPs,ctorFs,_,ctorArgs,body,sz,resIdx⟩ := ctorSpine_class m recorded hc ord stored' own.ctorConcl
    (lfpCtorParsBackS_of blockOk.2.2.2.2.2.1) blockOk.2.2.2.2.2.2
    (familyFormalsDistinct _) husj inst hyD fitC
  obtain ⟨ds,endBody,major⟩ := o.majorDomain family.single n
  have raw : (cv.type.stripPis (rP+nI)).isSome = true := by rw [major]; rfl
  have pre := (fitsS_evalTele_split (rP+nI) 1 ConLeche.ρ₀ _ raw thisFit).1
  rw [List.take_left' hx] at pre
  obtain ⟨pars,indices,maj⟩ := gradedIndexedMajor m (D := D) recorded hc (pre := rP) enough major ψ
    ConLeche.σ₀ ConLeche.ρ₀ xs (graded ψ) pre
  let ps := xs.take D.nP
  let qs := ys.take D.nP
  let fs := ys.drop D.nP
  let ix := xs.drop rP
  let front := xs.take rP
  have compared (point : x = pt) : qs = ps ∧ D.resIdx ψ 0 j qs (D.holes ψ qs (D.carrier ψ qs)) fs = ix := by
    have pin' := ((iotaIndexPinS_iff agree ctorRefs
      ys.length ys D.nP (rP+nI) rP xs).1).mpr (pin point)
    refine ⟨?_,resIdx.symm.trans (readPinnedIndices hx body (by rwa [idx] at sz) pin')⟩
    obtain ⟨_,_,lookup,_,_,hp,_⟩ := blockOk.2.2.2.1.2 0 hc j ord
    obtain rfl := (ConLeche.ConstantInfo.ctorInfo.inj (Option.some.inj (lookup.symm.trans stored'))).1
    have bare : (ctor.type.stripPis D.nP).isSome = true := by
      obtain ⟨v,p,f,k,h,ds,args,strip,_⟩ := own.ctorConcl 0 hc j ord
      obtain ⟨rfl,rfl,rfl,_⟩ := ConLeche.ConstantInfo.ctorInfo.inj (Option.some.inj (h.symm.trans stored'))
      exact Rules.stripPis_mono (by rw [strip]; rfl) (Nat.le_add_right ..)
    exact comparedParameterLists (by rfl : rl.fire = .plain) agreeP point
      (show D.nP ≤ rP+nI by omega) (teleTy_of_WD _ bare (by
        obtain ⟨l,chk⟩ := (branches j).certificate.formed
        exact (chk.closedDenotation m
          (agreementsAtFormals (Γ := withTypes Γ b roles b.formers) formers _) cc ψ).1))
      (hp ψ qs ctorPs bare) (hp ψ ps pars bare)
  have fired' : x = appList (m.M (D.ctorName 0 j) (D.lps.map ψ)) (qs ++ fs) := by
    rw [fired,inst,show qs ++ fs = ys from List.take_append_drop ..]
  obtain ⟨tag,hole⟩ := firedIndexedConstructor blockOk.1 hc ord pars ctorPs indices ctorFs
    (fired' ▸ (maj x).mp thisFit) (fun point => compared (fired'.trans point))
  have prefixFit := (fitsS_evalTele_split rP nI ConLeche.ρ₀ xs
    (Rules.stripPis_mono raw (Nat.le_add_right ..)) pre).1
  have prefixFit' : FitsS (teleS m.M ψ o.prefixVars.length cv.type) front :=
    (o.prefixLength family.single).symm ▸ prefixFit
  have psEq : front.take b.numParams = ps := by
    change b.numParams ≤ rP at enough
    change (xs.take rP).take b.numParams = xs.take b.numParams
    rw [List.take_take,Nat.min_eq_left enough]
  obtain ⟨cs,ctn,cnF,key,fnd,bs,as,bodyStrip,_⟩ := own.ctorConcl 0 hc j ord
  obtain ⟨rfl,rfl,rfl,_⟩ := ConLeche.ConstantInfo.ctorInfo.inj (Option.some.inj (fnd.symm.trans stored'))
  have spC : (ctor.type.stripPis (D.nP+D.nF 0 j)).isSome = true := by rw [bodyStrip]; rfl
  have fit := storedConstructorFit m (D := D) recorded hc stored' spC pars hole
  change FitsS (teleS m.M ψ (D.nP+D.nF 0 j) ctor.type) (ps ++ fs) at fit
  rw [nf,← psEq] at fit
  have rhs := computes (lv φ us) valsLen front fs prefixFit' fit
  let G := recursiveRecursorFamily m D recorded hc ψ cv.type (b.motiveUniverse n ψ)
    (recursiveBranchCalls branches M₀ ψ)
  have frontLen : front.length = G.rP := by
    change front.length = D.nP+1+D.nctors 0
    rw [← rp,List.length_take,hx]; exact Nat.min_eq_left (Nat.le_add_right ..)
  have argSpine : front ++ ix ++ [x] = xs ++ [x] := by simp [front,ix,List.take_append_drop]
  have full : FitsS (G.T 0) (front ++ ix ++ [x]) := by
    rw [argSpine]; change FitsS (teleS m.M ψ (D.nP+1+D.nctors 0+D.nIdx 0+1) _) _
    rw [← rp,idx]; exact thisFit
  have listed : recursiveBranchCalls branches M₀ ψ front 0 j fs =
      (branches j).generated M₀ ψ (front.take b.numParams) fs := by
    simp only [recursiveBranchCalls,ite_true,dite_eq_left j.isLt]
  have hih : ∀ q ∈ G.ihd front 0 j fs, q.t < 1 ∧
      ∀ bs, FitsS q.tele bs → FitsS (G.T q.t) (front ++ q.is bs ++ [q.x bs]) :=
    callFits (lv φ us) valsLen front ix fs prefixFit' (psEq ▸ pars) (psEq ▸ indices) (psEq ▸ hole)
  have e : appList ((G.fam (split ψ)).leaf 0) (front ++ ix ++ [x]) =
      appList (evalS M ψ rl.rhs) (front ++ fs) := by
    apply recLeaf_iota_rule (G.fam (split ψ)) (by decide : 0 < 1) (j := j.val) (is := ix) (fs := fs)
      frontLen full
    · have hfit : G.C.fit front 0 (G.C.tupOf 0 ix) j fs := by
        change D.HFits ψ (front.take D.nP) (D.carrier ψ (front.take D.nP))
          (ptAt (D.u 0 ψ) (mkTower ix)) 0 j fs
        rw [show D.nP = b.numParams from rfl,psEq]
        exact hole
      exact GenFam.iota_dec (split ψ) (by decide) frontLen full hole.1 hfit (fired'.trans tag)
    · have step := GenFam.iota_step (G := G) (c := 0) (j := j.val) (fs := fs) (split ψ) frontLen hih
      change _ = appList (front.getD (b.numParams+1+j) empty)
        (fs ++ (recursiveBranchCalls branches M₀ ψ front 0 j fs).map _) at step
      rw [listed] at step
      exact rhs.1.trans step.symm
  have rhsVal : evalS M φ (rl.rhs.instantiateLevelParams cv.levelParams us) = evalS M ψ rl.rhs := by
    unfold evalS
    have defined : rl.rhs.allLevelParamsDefined cv.levelParams = true :=
      templateLevels n b.recFormals member.ctors[j].rhs (arity ▸ rhsClosed.2.2)
    rw [eval_instLevels_assign hus defined ConLeche.ρ₀]
  change appList (M _ (lv φ us)) (xs ++ [x]) = appList (evalS M φ (rl.rhs.instantiateLevelParams cv.levelParams us)) _ ∧ _
  rw [leaf,rhsVal]
  exact ⟨argSpine ▸ e,rhs.2⟩

end VLean.Core.Families
