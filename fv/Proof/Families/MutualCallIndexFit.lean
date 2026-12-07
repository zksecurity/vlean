import Proof.Families.MutualFieldValue
import Proof.Families.MutualEndpointFrames
import Proof.Families.RecursiveCallIndexFit

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

theorem mutualBlockData_nIdx (M : ConLeche.Name → List Nat → V)
    (b : Block) (n : Names) (normalized : Nat → ConLeche.Expr) (result : ConLeche.Level)
    (isorts : List (List ConLeche.Level)) {t : Nat} {tm : Member} (targetAt : b.members[t]? = some tm) :
    (BlockData.ofRun M (mutualBlock b n normalized result) isorts).nIdx t = tm.numIndices := by
  have tlt : t < b.members.length := (List.getElem?_eq_some_iff.mp targetAt).1
  have tmAt : b.members[t] = tm := (List.getElem?_eq_some_iff.mp targetAt).2
  change (blkMem (mutualBlock b n normalized result) t).nIdx = _
  have := mutualBlock_memberAt b n normalized result ⟨t,tlt⟩
  simp only [Fin.getElem_fin] at this
  rw [this]
  simp only [tmAt]

open CallIndexFit in
/-- The checked inductive application at any member fixes the number of indices. -/
theorem IndApp.indexCountAt {b : Block} {tm : Member} {block params indices : List Expr} {t : Nat}
    {terminal : Expr} {us : List Level} {count : Nat}
    (target : terminal = apps (recursiveFamily b tm) (params ++ indices))
    (result : IndApp terminal block t us params count) :
    indices.length = count := by
  cases result
  · rename_i args slot vs _ spine _ length
    have spineForm : ∀ {e h : Expr} {xs : List Expr}, Spine e h xs → e = xs.foldl Expr.app h := by
      intro e h xs s
      induction s <;> simp_all
    have form := spineForm spine
    have depth := congrArg appDepth (target.symm.trans form)
    rw [apps,appDepthFold,appDepthFold] at depth
    simp [recursiveFamily,appDepth] at depth
    omega

theorem MutualFieldView.callIndexFit {ann Γ b params depth domain terminal args domains cursor}
    (view : MutualFieldView ann Γ b params depth domain terminal args domains cursor)
    {n E} (model : EnvModel V E) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (φ : ConLeche.Name → Nat)
    (w : World) (σ : Nat → V) (sc : Scoped w.available domain)
    (fr : Frame w.depth (term n w.index domain))
    (ok : FvarsOk model.M φ σ (term n w.index domain))
    (wt : WellDenotedTy model.M φ σ ConLeche.ρ₀ (term n w.index domain))
    {tm : Member} {indices : List Expr} (target : terminal = apps (recursiveFamily b tm) (params ++ indices))
    (d : BlockData V) (c : Nat) (ps : List V) (X : Nat → V)
    (sized : InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X) (lt : c < d.toLfp.N)
    (headValue : ∀ σ' idx, appList (eval model.M φ σ' ConLeche.ρ₀ (term n idx (recursiveFamily b tm))) ps =
      d.toLfp.holeVal φ ps X c)
    (count : indices.length = d.nIdx c)
    (paramValues : ∀ vs, FitsS (openTele model.M φ ConLeche.ρ₀ σ w.depth (actualDomains n w args domains)) vs →
      params.map (fun x => eval model.M φ (openedValues σ w.depth vs) ConLeche.ρ₀
        (term n (openedWorld w args).index x)) = ps) :
    ∀ vs, FitsS (openTele model.M φ ConLeche.ρ₀ σ w.depth (actualDomains n w args domains)) vs →
      FitsS (d.ids c φ ps) (indices.map (fun x => eval model.M φ (openedValues σ w.depth vs) ConLeche.ρ₀
        (term n (openedWorld w args).index x))) := by
  intro vs fit
  obtain ⟨_,_,typed⟩ := view.readActual model ag φ w σ sc fr ok wt
  have atVs := typed vs fit
  rw [target,apps,RecursorProof.translateApps,List.map_append] at atVs
  have fits := candidateEndpointFits d c φ ps X sized lt model.M (openedValues σ w.depth vs) ConLeche.ρ₀
    (term n (openedWorld w args).index (recursiveFamily b tm))
    (params.map (term n (openedWorld w args).index)) (indices.map (term n (openedWorld w args).index))
    (by rw [List.map_map]; exact paramValues vs fit) (headValue _ _) (by rw [List.length_map,count]) atVs
  rwa [List.map_map] at fits

open CallIndexFit in
/-- A recursive call endpoint of a walked function field uses fitting
indices of a sized candidate at every fitting raw constructor prefix,
after every sequence of values fitting the actual argument telescope. -/
theorem MutualOpening.callIndexFit {b L i member c cl Γ names}
    (opening : MutualOpening b L i member c cl Γ names)
    (numParams : L.params.length = b.numParams)
    {env : ConLeche.Env} (m : EnvModel V env)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 names env) (φ : ConLeche.Name → Nat)
    (formed : FormedAt m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ cl.shifted)
    (shared : SharedLocals m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ L.params)
    {position : Nat} {domain terminal cursor : Expr} {args argDomains indices : List Expr}
    (hit : cl.domains[position]? = some domain)
    (view : MutualFieldView opening.annotation Γ b L.params (max (arrayFvb cl.fields) (arrayFvb L.prefixVars))
      domain terminal args argDomains cursor)
    {t : Nat} {tm : Member} (targetAt : b.members[t]? = some tm)
    (target : terminal = apps (recursiveFamily b tm) (L.params ++ indices))
    (application : IndApp terminal (blockHeads b) t
      (universes b.numUniverses b.large.toNat) L.params tm.numIndices)
    (M : ConLeche.Name → List Nat → V) (normalized : Nat → ConLeche.Expr) (result : ConLeche.Level)
    (isorts : List (List ConLeche.Level))
    (ps prior : List V) (X : Nat → V) (count : ps.length = b.numParams)
    (read : ∀ k (hk : k < b.members.length),
      appList (m.M (names.constant b.members[k].former.index) ((familyFormals b.numUniverses).map φ)) ps =
        (BlockData.ofRun M (mutualBlock b names normalized result) isorts).toLfp.holeVal φ ps X k)
    (sized : let d := BlockData.ofRun M (mutualBlock b names normalized result) isorts
      InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X)
    (fit : FitsS (evalTele m.M φ ConLeche.σ₀ (L.params.length+position) ConLeche.ρ₀
      (term (declarationNames names b.recFormals) emptyWorld.index cl.shifted)) (ps ++ prior)) :
    let d := BlockData.ofRun M (mutualBlock b names normalized result) isorts
    let ns := declarationNames names b.recFormals
    let current := openedWorld emptyWorld ((L.params ++ cl.fields).take (L.params.length+position))
    let compact := openedValues ConLeche.σ₀ 0 (ps ++ prior)
    ∀ vs, FitsS (openTele m.M φ ConLeche.ρ₀ compact current.depth (actualDomains ns current args argDomains)) vs →
      FitsS (d.ids t φ ps) (indices.map (fun x => eval m.M φ (openedValues compact current.depth vs) ConLeche.ρ₀
        (term ns (openedWorld current args).index x))) := by
  intro d ns current compact
  have tlt : t < b.members.length := (List.getElem?_eq_some_iff.mp targetAt).1
  have tmAt : b.members[t] = tm := (List.getElem?_eq_some_iff.mp targetAt).2
  have kD : d.k = b.members.length := mutualBlockData_k M b names normalized result isorts
  have size : ps.length = L.params.length := count.trans numParams.symm
  have atAll : (cl.paramDomains ++ cl.domains)[L.params.length+position]? = some domain := by
    rw [← opening.paramDomainCount,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    exact hit
  have atField := opening.rawTelescope.fieldFormed m (agreementsAtFormals (Γ := Γ) ag b.recFormals) formed
    (by simpa using shared) (L.params.length+position) domain atAll (ps ++ prior) fit
  have valuesCount : (ps ++ prior).length = L.params.length+position := fit.length_eq
  apply view.callIndexFit m (agreementsAtFormals (Γ := Γ) ag b.recFormals) φ current compact
    atField.scope atField.frame atField.leaves atField.type target d t ps X sized
    (by change t < d.k; rw [kD]; exact tlt)
  · intro σ' idx
    simp only [recursiveFamily,term,eval_const]
    rw [selectedFormals b names,List.map_map]
    have r := read t tlt
    simp only [tmAt] at r
    exact r
  · rw [mutualBlockData_nIdx M b names normalized result isorts targetAt]
    exact IndApp.indexCountAt target application
  · intro vs _
    apply List.ext_getElem (by simp [size])
    intro j inMap inPs
    have inParams : j < L.params.length := by simpa using inMap
    let vars := (L.params ++ cl.fields).take (L.params.length+position)
    have positions := fun (j : Nat) (x : Expr) (h : (L.params ++ cl.fields)[j]? = some x) =>
      FieldOpeningAt.position opening.frame h
    obtain ⟨q,A,eq,dq⟩ := positions j L.params[j] (by rw [List.getElem?_append_left inParams]; simp)
    have inTake : ∀ (k : Nat) (x : Expr), vars[k]? = some x → (L.params ++ cl.fields)[k]? = some x := by
      intro k x h
      have lt := (List.getElem?_eq_some_iff.mp h).1
      simp only [vars,List.length_take] at lt
      simpa [vars,List.getElem?_take,show k < L.params.length+position by omega] using h
    have hitTake : vars[j]? = some (.fvar q A) := by
      rw [← eq]
      simp [vars,show j < L.params.length+position by omega,List.getElem?_append_left inParams]
    have allF : ∀ x ∈ vars, ∃ d A, x = .fvar d A := by
      intro x mem
      obtain ⟨k,hk⟩ := List.getElem?_of_mem mem
      obtain ⟨d,B,e,_⟩ := positions k x (inTake k x hk)
      exact ⟨d,B,e⟩
    have distinct : ∀ (k : Nat) (B : Expr), vars[k]? = some (.fvar q B) → k = j := by
      intro k B hk
      obtain ⟨d',B',e,dk⟩ := positions k _ (inTake k _ hk)
      obtain ⟨rfl,_⟩ := Expr.fvar.inj e
      omega
    have outside : ∀ x ∈ args, ∀ B, x ≠ .fvar q B := by
      intro x mem B same
      have after := localsAfterDepth view.order mem
      rw [same] at after
      have below := usesLocalBelow q L.params[j] (by rw [eq]; simp [usesLocal])
      have bound := memberFvbBound (List.getElem_mem inParams)
      have := opening.parameterDepthBound
      change max (arrayFvb cl.fields) (arrayFvb L.prefixVars) ≤ q at after
      omega
    have depthCurrent : current.depth = 0 + vars.length := openedWorldDepth vars emptyWorld allF
    have varsLength : L.params.length ≤ vars.length := by
      have total : (cl.paramDomains ++ cl.domains).length = (L.params ++ cl.fields).length :=
        OpensWith.domainLength opening.rawTelescope
      have := (List.getElem?_eq_some_iff.mp atAll).1
      simp only [vars,List.length_take]
      omega
    simp only [List.getElem_map]
    rw [eq]
    simp only [term,eval_fvar]
    rw [openedWorldSkip q args current outside,
      openedWorldIndexAt q vars emptyWorld j A hitTake allF distinct,
      openedValuesBelow _ _ _ _ (by change 0 + j < current.depth; omega)]
    change openedValues ConLeche.σ₀ 0 (ps ++ prior) (0+j) = _
    rw [openedValuesAt _ _ _ _ (by simp; omega),List.getElem_append_left]

end VLean.Core.Families
