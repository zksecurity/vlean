import Proof.Families.RecursiveFieldValue
import Proof.Families.RecursiveIndexFit
import Proof.Families.RecursiveEndpointFrames

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- A recursive call endpoint of a field view uses fitting indices after
every fitting sequence of actual argument values, given that its
parameters still evaluate to the candidate parameters there. -/
theorem RecursiveFieldView.callIndexFit {ann Γ b member params depth domain terminal args domains cursor}
    (view : RecursiveFieldView ann Γ b member params depth domain terminal args domains cursor)
    {n E} (model : EnvModel V E) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (φ : ConLeche.Name → Nat)
    (w : World) (σ : Nat → V) (sc : Scoped w.available domain)
    (fr : Frame w.depth (term n w.index domain))
    (ok : FvarsOk model.M φ σ (term n w.index domain))
    (wt : WellDenotedTy model.M φ σ ConLeche.ρ₀ (term n w.index domain))
    {indices : List Expr} (target : terminal = apps (recursiveFamily b member) (params ++ indices))
    (d : BlockData V) (c : Nat) (ps : List V) (X : Nat → V)
    (sized : InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X) (lt : c < d.toLfp.N)
    (headValue : ∀ σ' idx, appList (eval model.M φ σ' ConLeche.ρ₀ (term n idx (recursiveFamily b member))) ps =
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
    (term n (openedWorld w args).index (recursiveFamily b member))
    (params.map (term n (openedWorld w args).index)) (indices.map (term n (openedWorld w args).index))
    (by rw [List.map_map]; exact paramValues vs fit) (headValue _ _) (by rw [List.length_map,count]) atVs
  rwa [List.map_map] at fits

namespace CallIndexFit

omit [ConLeche.SetTheory V] in
theorem openedValuesBelow (σ : Nat → V) : ∀ (k : Nat) (vs : List V) (j : Nat), j < k →
    openedValues σ k vs j = σ j := by
  intro k vs
  induction vs generalizing σ k with
  | nil => intro j _; rfl
  | cons v vs ih =>
    intro j lt
    change openedValues (setF σ k v) (k+1) vs j = σ j
    rw [ih _ _ j (by omega)]
    simp [setF,Nat.ne_of_lt lt]

omit [ConLeche.SetTheory V] in
theorem openedValuesAt (σ : Nat → V) : ∀ (k : Nat) (vs : List V) (j : Nat) (lt : j < vs.length),
    openedValues σ k vs (k+j) = vs[j] := by
  intro k vs
  induction vs generalizing σ k with
  | nil => intro j lt; simp at lt
  | cons v vs ih =>
    intro j lt
    change openedValues (setF σ k v) (k+1) vs (k+j) = _
    cases j with
    | zero =>
      rw [openedValuesBelow _ _ _ _ (by omega)]
      simp [setF]
    | succ j =>
      rw [show k+(j+1) = (k+1)+j by omega,ih _ _ j (by simpa using lt)]
      rfl

theorem openedWorldSkip (q : Nat) : ∀ (vars : List Expr) (w : World),
    (∀ x ∈ vars, ∀ A, x ≠ .fvar q A) → (openedWorld w vars).index q = w.index q := by
  intro vars
  induction vars with
  | nil => intro w _; rfl
  | cons x vars ih =>
    intro w other
    have rest := fun y h => other y (List.mem_cons_of_mem _ h)
    cases x
    case fvar d A =>
      change (openedWorld (w.bind d) vars).index q = _
      rw [ih _ rest]
      have ne : q ≠ d := fun h => other _ List.mem_cons_self A (by rw [h])
      simp [World.bind,extend,ne]
    all_goals exact ih w rest

theorem openedWorldDepth : ∀ (vars : List Expr) (w : World),
    (∀ x ∈ vars, ∃ d A, x = .fvar d A) → (openedWorld w vars).depth = w.depth + vars.length := by
  intro vars
  induction vars with
  | nil => intro w _; rfl
  | cons x vars ih =>
    intro w each
    obtain ⟨d,A,rfl⟩ := each _ List.mem_cons_self
    change (openedWorld (w.bind d) vars).depth = _
    rw [ih _ (fun y h => each y (List.mem_cons_of_mem _ h))]
    change w.depth+1+vars.length = _
    simp; omega

theorem openedWorldIndexAt (q : Nat) : ∀ (vars : List Expr) (w : World) (j : Nat) (A : Expr),
    vars[j]? = some (.fvar q A) → (∀ x ∈ vars, ∃ d A, x = .fvar d A) →
    (∀ i B, vars[i]? = some (.fvar q B) → i = j) →
    (openedWorld w vars).index q = w.depth + j := by
  intro vars
  induction vars with
  | nil => intro w j A hit; simp at hit
  | cons x vars ih =>
    intro w j A hit each distinct
    obtain ⟨d,B,rfl⟩ := each _ List.mem_cons_self
    have each' := fun y h => each y (List.mem_cons_of_mem _ h)
    change (openedWorld (w.bind d) vars).index q = _
    cases j with
    | zero =>
      obtain ⟨same,_⟩ := Expr.fvar.inj (Option.some.inj hit)
      subst same
      rw [openedWorldSkip d vars (w.bind d)]
      · simp [World.bind,extend]
      · intro y mem C eq
        obtain ⟨i,hi⟩ := List.getElem?_of_mem mem
        have := distinct (i+1) C (by rw [← eq]; exact hi)
        omega
    | succ j =>
      have ne : q ≠ d := by
        intro h; subst h
        have := distinct 0 B rfl
        omega
      rw [ih (w.bind d) j A hit each' (fun i C h => by have := distinct (i+1) C h; omega)]
      change w.depth+1+j = _
      omega

def appDepth : Expr → Nat
  | .app f _ => appDepth f + 1
  | _ => 0

theorem appDepthFold : ∀ (xs : List Expr) (h : Expr),
    appDepth (xs.foldl Expr.app h) = appDepth h + xs.length := by
  intro xs
  induction xs with
  | nil => intro h; rfl
  | cons x xs ih =>
    intro h
    change appDepth (xs.foldl Expr.app (.app h x)) = _
    rw [ih]
    simp [appDepth]; omega

/-- The checked inductive application fixes the number of indices. -/
theorem IndApp.indexCount {b member params indices} {terminal : Expr} {us : List Level}
    (target : terminal = apps (recursiveFamily b member) (params ++ indices))
    (result : IndApp terminal [recursiveFamily b member] 0 us params member.numIndices) :
    indices.length = member.numIndices := by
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

end CallIndexFit

open CallIndexFit in
/-- A recursive call endpoint of a walked function field uses fitting
indices of a sized candidate at every fitting raw constructor prefix,
after every sequence of values fitting the actual argument telescope. -/
theorem RecursiveOpening.callIndexFit {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names)
    (numParams : params.length = b.numParams)
    {env : ConLeche.Env} (m : EnvModel V env)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 names env) (φ : ConLeche.Name → Nat)
    (formed : FormedAt m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ opening.shifted)
    (shared : SharedLocals m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ params)
    {i : Nat} {domain terminal cursor : Expr} {args argDomains indices : List Expr}
    (hit : opening.fieldDomains[i]? = some domain)
    (view : RecursiveFieldView opening.annotation Γ b member params opening.minimumDepth
      domain terminal args argDomains cursor)
    (target : terminal = apps (recursiveFamily b member) (params ++ indices))
    (application : IndApp terminal [recursiveFamily b member] 0
      (universes b.numUniverses b.large.toNat) params member.numIndices)
    (M : ConLeche.Name → List Nat → V) (normal : ConLeche.Expr) (result : ConLeche.Level)
    (isorts : List (List ConLeche.Level))
    (ps prior : List V) (X : Nat → V) (count : ps.length = b.numParams)
    (read : let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
      appList (m.M (names.constant member.former.index) ((familyFormals b.numUniverses).map φ)) ps =
        d.toLfp.holeVal φ ps X 0)
    (sized : let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
      InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X)
    (fit : FitsS (evalTele m.M φ ConLeche.σ₀ (params.length+i) ConLeche.ρ₀
      (term (declarationNames names b.recFormals) emptyWorld.index opening.shifted)) (ps ++ prior)) :
    let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
    let ns := declarationNames names b.recFormals
    let current := openedWorld emptyWorld ((params ++ opening.fields).take (params.length+i))
    let compact := openedValues ConLeche.σ₀ 0 (ps ++ prior)
    ∀ vs, FitsS (openTele m.M φ ConLeche.ρ₀ compact current.depth (actualDomains ns current args argDomains)) vs →
      FitsS (d.ids 0 φ ps) (indices.map (fun x => eval m.M φ (openedValues compact current.depth vs) ConLeche.ρ₀
        (term ns (openedWorld current args).index x))) := by
  intro d ns current compact
  have size : ps.length = params.length := count.trans numParams.symm
  have atAll : (opening.paramDomains ++ opening.fieldDomains)[params.length+i]? = some domain := by
    rw [← opening.paramDomainCount,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    exact hit
  have atField := opening.rawTelescope.fieldFormed m (agreementsAtFormals (Γ := Γ) ag b.recFormals) formed
    (by simpa using shared) (params.length+i) domain atAll (ps ++ prior) fit
  have valuesCount : (ps ++ prior).length = params.length+i := fit.length_eq
  apply view.callIndexFit m (agreementsAtFormals (Γ := Γ) ag b.recFormals) φ current compact
    atField.scope atField.frame atField.leaves atField.type target d 0 ps X sized (by change 0 < 1; omega)
  · intro σ' idx
    simp only [recursiveFamily,term,eval_const]
    rw [selectedFormals b names,List.map_map]
    exact read
  · exact IndApp.indexCount target application
  · intro vs _
    apply List.ext_getElem (by simp [size])
    intro j inMap inPs
    have inParams : j < params.length := by simpa using inMap
    let vars := (params ++ opening.fields).take (params.length+i)
    have positions := fun (j : Nat) (x : Expr) (h : (params ++ opening.fields)[j]? = some x) =>
      FieldOpeningAt.position opening.frame h
    obtain ⟨q,A,eq,dq⟩ := positions j params[j] (by rw [List.getElem?_append_left inParams]; simp)
    have inTake : ∀ (k : Nat) (x : Expr), vars[k]? = some x → (params ++ opening.fields)[k]? = some x := by
      intro k x h
      have lt := (List.getElem?_eq_some_iff.mp h).1
      simp only [vars,List.length_take] at lt
      simpa [vars,List.getElem?_take,show k < params.length+i by omega] using h
    have hitTake : vars[j]? = some (.fvar q A) := by
      rw [← eq]
      simp [vars,show j < params.length+i by omega,List.getElem?_append_left inParams]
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
      have below := usesLocalBelow q params[j] (by rw [eq]; simp [usesLocal])
      have bound := memberFvbBound (List.getElem_mem inParams)
      have := opening.parameterDepthBound
      change opening.minimumDepth ≤ q at after
      omega
    have depthCurrent : current.depth = 0 + vars.length := openedWorldDepth vars emptyWorld allF
    have varsLength : params.length ≤ vars.length := by
      have total : (opening.paramDomains ++ opening.fieldDomains).length = (params ++ opening.fields).length :=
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
