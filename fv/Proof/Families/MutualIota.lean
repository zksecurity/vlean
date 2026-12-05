import Proof.Families.MutualInstances
import Proof.Families.MutualCarrierStage
import Proof.Families.MutualShape
import Proof.Families.MutualRecursorValue
import Proof.Families.MutualBranchData
import Proof.Families.MutualFire
import Proof.Families.IndexedFire
import Proof.Families.RuleInputs

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- The ι law of a recursive member's rule, from the right-hand side's
computation at fitting arguments and the fit of the generated calls.
The right-hand side mentions the recursor itself, so it is read in the
post-recursor model `M` throughout; only the universe instantiation is
transported. -/
theorem MutualFamily.iotaOfComputation {ann Γ b L roles} (family : MutualFamily roles ann Γ b L)
    (n : Names) (i : Fin b.members.length) (j : Fin b.members[i].ctors.length)
    (branches : ∀ (i : Fin b.members.length) (j : Fin b.members[i].ctors.length), MutualBranchReadout family n i j)
    (types : Nat → ConLeche.Expr) (typeAt : types i = (b.members[i].recursor.translate n b.recFormals).type)
    (cc : Closed b.numUniverses b.members[i].ctors[j].type)
    (rc : Closed (b.numUniverses+b.large.toNat) b.members[i].recursor.type)
    (rhsClosed : Closed (b.numUniverses+b.large.toNat) b.members[i].ctors[j].rhs)
    {E F : ConLeche.Env} (m : EnvModel V E)
    (M₀ : ConLeche.Name → List Nat → V) (isorts : List (List ConLeche.Level))
    (formers : let G := withTypes Γ b roles b.formers; Agreements G.1 G.2 n E)
    (recorded : (BlockData.ofRun M₀ (family.shape n) isorts).toLfp ∈ m.lfpBlocks)
    (own : LfpOwn E (BlockData.ofRun M₀ (family.shape n) isorts).toLfp)
    (split : ∀ ψ, (mutualRecursorFamily m _ recorded ψ types (b.motiveUniverse n ψ)
      (mutualBranchCalls branches M₀ ψ)).Split)
    (extended : EnvExtS E F) {M : ConLeche.Name → List Nat → V} (agree : AgreeOn E m.M M)
    (leaf : ∀ vals : List Nat, let ψ := ConLeche.Level.assign b.recFormals vals
      M (n.constant b.members[i].recursor.index) vals =
        ((mutualRecursorFamily m _ recorded ψ types (b.motiveUniverse n ψ)
          (mutualBranchCalls branches M₀ ψ)).fam (split ψ)).leaf i)
    (computes : ∀ vals : List Nat, vals.length = b.recFormals.length →
      let ψ := ConLeche.Level.assign b.recFormals vals
      let G := mutualRecursorFamily m _ recorded ψ types (b.motiveUniverse n ψ)
        (mutualBranchCalls branches M₀ ψ)
      ∀ front fs : List V,
        FitsS (teleS m.M ψ L.prefixVars.length (b.members[i].recursor.translate n b.recFormals).type) front →
        FitsS (teleS m.M ψ (b.numParams+b.members[i].ctors[j].numFields)
          (b.members[i].ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type)
          (front.take b.numParams ++ fs) →
        appList (evalS M ψ (blockRule b n b.members[i].ctors[j]).rhs) (front ++ fs) =
          appList (front.getD (mutualMinorOffset (BlockData.ofRun M₀ (family.shape n) isorts).toLfp i+j) empty)
            (fs ++ ((branches i j).generated M₀ ψ (front.take b.numParams) fs).map (fun q =>
              lamTele q.tele (fun bs => appList ((G.fam (split ψ)).leaf q.t) (front ++ q.is bs ++ [q.x bs])))) ∧
        SpineOk (evalS M ψ (blockRule b n b.members[i].ctors[j]).rhs) (front ++ fs))
    (callFits : ∀ vals : List Nat, vals.length = b.recFormals.length →
      let ψ := ConLeche.Level.assign b.recFormals vals
      let D := (BlockData.ofRun M₀ (family.shape n) isorts).toLfp
      let G := mutualRecursorFamily m _ recorded ψ types (b.motiveUniverse n ψ)
        (mutualBranchCalls branches M₀ ψ)
      ∀ front ix fs : List V,
        FitsS (teleS m.M ψ L.prefixVars.length (b.members[i].recursor.translate n b.recFormals).type) front →
        FitsS (D.params ψ) (front.take b.numParams) →
        FitsS (D.ids i ψ (front.take b.numParams)) ix →
        D.HFits ψ (front.take b.numParams) (D.carrier ψ (front.take b.numParams))
          (ptAt (D.u i ψ) (mkTower ix)) i j fs →
        ∀ q ∈ mutualBranchCalls branches M₀ ψ front i j fs, q.t < (family.shape n).k ∧
          ∀ bs, FitsS q.tele bs → FitsS (G.T q.t) (front ++ q.is bs ++ [q.x bs]))
    (stored : E.find? (n.constant b.members[i].ctors[j].index) = some (.ctorInfo
      (b.members[i].ctors[j].toConstant.translate n (familyFormals b.numUniverses)) b.numParams b.members[i].ctors[j].numFields
      (n.constant b.members[i].former.index)))
    (resolved : (b.members[i].recursor.translate n b.recFormals).type.constsResolve E = true)
    (graded : ∀ ψ, WellDenoted m.M ψ ConLeche.σ₀ ConLeche.ρ₀ (b.members[i].recursor.translate n b.recFormals).type)
    (φ : ConLeche.Name → Nat) : GenIotaLaw F M φ (n.constant b.members[i].recursor.index)
      (b.members[i].recursor.translate n b.recFormals) (b.recPrefix+b.members[i].numIndices) b.recPrefix
      (blockRule b n b.members[i].ctors[j]) := by
  let D := (BlockData.ofRun M₀ (family.shape n) isorts).toLfp
  let cv := b.members[i].recursor.translate n b.recFormals
  let ctor := b.members[i].ctors[j].toConstant.translate n (familyFormals b.numUniverses)
  let rl := blockRule b n b.members[i].ctors[j]
  let rP := b.recPrefix
  let nI := b.members[i].numIndices
  have hc : i.val < D.k := by change i.val < (family.shape n).k; rw [family.shape_k]; exact i.isLt
  have ct := family.shape_ctor n i.isLt j.isLt
  have nm : D.ctorName i j = rl.ctor := congrArg (·.1.name) ct
  have nf : D.nF i j = b.members[i].ctors[j].numFields := congrArg Prod.snd ct
  have count : D.nctors i = b.members[i].ctors.length := family.shape_ctorCount n i.isLt
  have ord : j.val < D.nctors i := by rw [count]; exact j.isLt
  have rp : rP = mutualRecursorPrefix D := (mutualBlock_prefix b n (family.normalized n) (family.shape n).resSort M₀ isorts).symm
  have enough : D.nP ≤ rP := by rw [rp]; unfold mutualRecursorPrefix; omega
  have idx : D.nIdx i = nI := (family.shape_member n i).2
  have dlps : D.lps = familyFormals b.numUniverses := family.shape_lps n
  have uq (q : ConLeche.Name) (hq : q ∈ D.lps) : q ∈ cv.levelParams := by
    rw [dlps] at hq
    change q ∈ b.recFormals; unfold Block.recFormals; split <;> simp [hq]
  let Gm := fun ψ => mutualRecursorFamily m D recorded ψ types (b.motiveUniverse n ψ) (mutualBranchCalls branches M₀ ψ)
  have lev : GenLvAt F Gm φ cv (mutualRecursorPrefix D) rl i := by
    obtain ⟨v,iT,found,_,levels,_⟩ := (m.lfp_ok D recorded).2.2.2.1.2 i hc j ord
    intro us len v' np nf parent lookup
    rw [nm.symm,extended.find _ _ found] at lookup
    cases lookup
    refine ⟨levels,?_,?_⟩
    · rw [levels,dlps]; exact familyFormalsDistinct _
    · change lv φ (cmpLevels rl D.nP cv v (mutualRecursorPrefix D) us) =
        D.lps.map (ConLeche.Level.assign cv.levelParams (lv φ us))
      simp only [cmpLevels,ConLeche.recFireComparands,show rl.fire = .plain from rfl,lv,levels,List.map_map]
      apply List.map_congr_left
      intro p hp
      rw [Function.comp_apply,ConLeche.Level.eval_subst]
      exact (assign_map_eval φ cv.levelParams us len p (uq p hp)).symm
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
    change _ = ConLeche.Level.substFn φ ctor.levelParams (cmpLevels rl b.numParams cv ctor (mutualRecursorPrefix D) us)
    rw [← rp]; exact sub)
  have stored' : E.find? (D.ctorName i j) = some (.ctorInfo ctor D.nP (D.nF i j) (n.constant b.members[i].former.index)) := by
    rw [nm,nf]; exact stored
  have known : (E.find? rl.ctor).isSome = true := by change (E.find? (n.constant b.members[i].ctors[j].index)).isSome = true; rw [stored]; rfl
  have fired : x = appList (m.M (D.ctorName i j) (lv φ usj)) ys := by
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
  have hyD : ys.length = D.nP + D.nF i j := by rw [nf]; exact hy
  obtain ⟨ctorPs,ctorFs,_,ctorArgs,body,sz,resIdx⟩ := ctorSpine_class m recorded hc ord stored' own.ctorConcl
    (lfpCtorParsBackS_of blockOk.2.2.2.2.2.1) blockOk.2.2.2.2.2.2
    (by rw [dlps]; exact familyFormalsDistinct _) husj inst hyD fitC
  obtain ⟨ds,endBody,major⟩ := family.majorDomain i n
  have dname : D.member i = n.constant b.members[i].former.index := family.shape_name n i.isLt
  have raw : (cv.type.stripPis (rP+nI)).isSome = true := by rw [major]; rfl
  have pre := (fitsS_evalTele_split (rP+nI) 1 ConLeche.ρ₀ _ raw thisFit).1
  rw [List.take_left' hx] at pre
  rw [← (show D.nIdx i = b.members[i].numIndices from idx),← dlps,← dname] at major
  have preD := pre
  rw [← idx] at preD
  obtain ⟨pars,indices,maj⟩ := gradedIndexedMajor m (D := D) recorded hc (pre := rP) enough major ψ
    ConLeche.σ₀ ConLeche.ρ₀ xs (graded ψ) preD
  let ps := xs.take D.nP
  let qs := ys.take D.nP
  let fs := ys.drop D.nP
  let ix := xs.drop rP
  let front := xs.take rP
  have compared (point : x = pt) : qs = ps ∧ D.resIdx ψ i j qs (D.holes ψ qs (D.carrier ψ qs)) fs = ix := by
    have pin' := ((iotaIndexPinS_iff agree ctorRefs
      ys.length ys D.nP (rP+nI) rP xs).1).mpr (pin point)
    refine ⟨?_,resIdx.symm.trans (readPinnedIndices hx body (by rwa [idx] at sz) pin')⟩
    obtain ⟨_,_,lookup,_,_,hp,_⟩ := blockOk.2.2.2.1.2 i hc j ord
    obtain rfl := (ConLeche.ConstantInfo.ctorInfo.inj (Option.some.inj (lookup.symm.trans stored'))).1
    have bare : (ctor.type.stripPis D.nP).isSome = true := by
      obtain ⟨v,p,f,k,h,ds,args,strip,_⟩ := own.ctorConcl i hc j ord
      obtain ⟨rfl,rfl,rfl,_⟩ := ConLeche.ConstantInfo.ctorInfo.inj (Option.some.inj (h.symm.trans stored'))
      exact Rules.stripPis_mono (by rw [strip]; rfl) (Nat.le_add_right ..)
    exact comparedParameterLists (by rfl : rl.fire = .plain) agreeP point
      (show D.nP ≤ rP+nI by omega) (teleTy_of_WD _ bare (by
        obtain ⟨l,chk⟩ := (branches i j).certificate.formed
        exact (chk.closedDenotation m
          (agreementsAtFormals (Γ := withTypes Γ b roles b.formers) formers _) cc ψ).1))
      (hp ψ qs ctorPs bare) (hp ψ ps pars bare)
  have fired' : x = appList (m.M (D.ctorName i j) (D.lps.map ψ)) (qs ++ fs) := by
    rw [fired,inst,show qs ++ fs = ys from List.take_append_drop ..]
  obtain ⟨tag,hole⟩ := firedMutualConstructor blockOk.1 hc ord pars ctorPs indices ctorFs
    (fired' ▸ (maj x).mp (by rw [idx]; exact thisFit)) (fun point => compared (fired'.trans point))
  have prefixFit := (fitsS_evalTele_split rP nI ConLeche.ρ₀ xs
    (Rules.stripPis_mono raw (Nat.le_add_right ..)) pre).1
  have prefixFit' : FitsS (teleS m.M ψ L.prefixVars.length cv.type) front :=
    family.prefixLength.symm ▸ prefixFit
  have psEq : front.take b.numParams = ps := by
    change b.numParams ≤ rP at enough
    change (xs.take rP).take b.numParams = xs.take b.numParams
    rw [List.take_take,Nat.min_eq_left enough]
  obtain ⟨cs,ctn,cnF,key,fnd,bs,as,bodyStrip,_⟩ := own.ctorConcl i hc j ord
  obtain ⟨rfl,rfl,rfl,_⟩ := ConLeche.ConstantInfo.ctorInfo.inj (Option.some.inj (fnd.symm.trans stored'))
  have spC : (ctor.type.stripPis (D.nP+D.nF i j)).isSome = true := by rw [bodyStrip]; rfl
  have fit := storedConstructorFit m (D := D) recorded hc stored' spC pars hole
  change FitsS (teleS m.M ψ (D.nP+D.nF i j) ctor.type) (ps ++ fs) at fit
  rw [nf,← psEq] at fit
  have rhs := computes (lv φ us) valsLen front fs prefixFit' fit
  let G := mutualRecursorFamily m D recorded ψ types (b.motiveUniverse n ψ)
    (mutualBranchCalls branches M₀ ψ)
  have frontLen : front.length = G.rP := by
    change front.length = mutualRecursorPrefix D
    rw [← rp,List.length_take,hx]; exact Nat.min_eq_left (Nat.le_add_right ..)
  have argSpine : front ++ ix ++ [x] = xs ++ [x] := by simp [front,ix,List.take_append_drop]
  have full : FitsS (G.T i) (front ++ ix ++ [x]) := by
    rw [argSpine]; change FitsS (teleS m.M ψ (mutualRecursorPrefix D+D.nIdx i+1) (types i)) _
    rw [typeAt]
    rw [← rp,idx]; exact thisFit
  have listed : mutualBranchCalls branches M₀ ψ front i j fs =
      (branches i j).generated M₀ ψ (front.take b.numParams) fs := by
    exact mutualBranchCalls_at branches M₀ ψ front i j fs
  have hih : ∀ q ∈ G.ihd front i j fs, q.t < (family.shape n).k ∧
      ∀ bs, FitsS q.tele bs → FitsS (G.T q.t) (front ++ q.is bs ++ [q.x bs]) :=
    callFits (lv φ us) valsLen front ix fs prefixFit' (psEq ▸ pars) (psEq ▸ indices) (psEq ▸ hole)
  have e : appList ((G.fam (split ψ)).leaf i) (front ++ ix ++ [x]) =
      appList (evalS M ψ rl.rhs) (front ++ fs) := by
    apply recLeaf_iota_rule (G.fam (split ψ)) hc (j := j.val) (is := ix) (fs := fs)
      frontLen full
    · have hfit : G.C.fit front i (G.C.tupOf i ix) j fs := by
        change D.HFits ψ (front.take D.nP) (D.carrier ψ (front.take D.nP))
          (ptAt (D.u i ψ) (mkTower ix)) i j fs
        rw [show D.nP = b.numParams from rfl,psEq]
        exact hole
      exact GenFam.iota_dec (split ψ) hc frontLen full hole.1 hfit (fired'.trans tag)
    · have step := GenFam.iota_step (G := G) (c := i) (j := j.val) (fs := fs) (split ψ) frontLen hih
      change _ = appList (front.getD (mutualMinorOffset (BlockData.ofRun M₀ (family.shape n) isorts).toLfp i+j) empty)
        (fs ++ (mutualBranchCalls branches M₀ ψ front i j fs).map _) at step
      rw [listed] at step
      exact rhs.1.trans step.symm
  have rhsVal : evalS M φ (rl.rhs.instantiateLevelParams cv.levelParams us) = evalS M ψ rl.rhs := by
    unfold evalS
    have defined : rl.rhs.allLevelParamsDefined cv.levelParams = true :=
      templateLevels n b.recFormals b.members[i].ctors[j].rhs (arity ▸ rhsClosed.2.2)
    rw [eval_instLevels_assign hus defined ConLeche.ρ₀]
  change appList (M _ (lv φ us)) (xs ++ [x]) = appList (evalS M φ (rl.rhs.instantiateLevelParams cv.levelParams us)) _ ∧ _
  rw [leaf,rhsVal]
  exact ⟨argSpine ▸ e,rhs.2⟩

end VLean.Core.Families
