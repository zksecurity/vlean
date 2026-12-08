import Proof.Families.RecursiveFunctionDomain

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory

private theorem appArgsFold (head : ConLeche.Expr) (args : List ConLeche.Expr) :
    (head.mkAppN args).getAppArgs = head.getAppArgs ++ args := by
  induction args generalizing head with
  | nil => simp [ConLeche.Expr.mkAppN]
  | cons a args ih =>
    change ((ConLeche.Expr.app head a).mkAppN args).getAppArgs = _
    rw [ih]
    simp [ConLeche.Expr.getAppArgs,List.append_assoc]

/-- The selected endpoint's syntactic arguments are precisely the
callee indices. Their readings do not depend on the candidate hole. -/
theorem RecursiveOpening.callTarget {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names)
    (injective : Function.Injective names.constant)
    {domain terminal cursor : Expr} {args domains : List Expr}
    (view : RecursiveFieldView opening.annotation Γ b member params opening.minimumDepth
      domain terminal args domains cursor)
    (target : IndApp terminal [recursiveFamily b member] 0
      (universes b.numUniverses b.large.toNat) params member.numIndices)
    (base : Nat) (fresh : params.length < base) :
    let endpoint := openRestE (opening.walkedTerm (closeArguments args domains terminal)) base args.length
    endpoint = ConLeche.Expr.mkAppN (.fvar params.length (.sort .zero)) endpoint.getAppArgs ∧
      endpoint.getAppArgs.length = member.numIndices ∧
      ∀ index ∈ endpoint.getAppArgs, index.nestOcc [] params.length (params.length+1) = false := by
  intro endpoint
  obtain ⟨ds,indices,strip,count,clear⟩ := opening.targetSpine injective view target
  obtain ⟨output,eq,length,absent⟩ := openRestHoleTarget params.length args.length base _ ds indices strip clear fresh
  have atArgs : endpoint.getAppArgs = output := by change (openRestE _ base args.length).getAppArgs = output; rw [eq,appArgsFold]; rfl
  exact ⟨by rw [atArgs]; exact eq,atArgs ▸ length.trans count,by rwa [atArgs]⟩

variable {V : Type _} [ConLeche.SetTheory V]

/-- The complete function-field domain using the endpoint's explicit
argument expressions, rather than an existential list of readings. -/
theorem RecursiveOpening.callDomain {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names)
    (injective : Function.Injective names.constant)
    {domain terminal cursor : Expr} {args domains : List Expr}
    (view : RecursiveFieldView opening.annotation Γ b member params opening.minimumDepth
      domain terminal args domains cursor)
    (target : IndApp terminal [recursiveFamily b member] 0
      (universes b.numUniverses b.large.toNat) params member.numIndices)
    (base : Nat) (fresh : params.length < base)
    (scope : (opening.walkedTerm (closeArguments args domains terminal)).fvarsBelow base)
    (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (σ : Nat → V) :
    let e := opening.walkedTerm (closeArguments args domains terminal)
    evalF M φ e σ =
      piTele (recursiveArgumentTele base (recursiveSpineDomains M φ args.length base e) σ)
        (fun values => appList (σ params.length)
          ((openRestE e base args.length).getAppArgs.map
            (fun index => evalF M φ index (ConLeche.Model.Rules.setFList σ base values)))) := by
  intro e
  obtain ⟨ds,indices,strip,count,clear⟩ := opening.targetSpine injective view target
  have spine : (e.stripPis args.length).isSome = true := by rw [strip]; rfl
  have endpoint := (opening.callTarget injective view target base fresh).1
  rw [recursiveSpineValue M φ args.length base e spine scope]
  have read : evalF M φ (openRestE e base args.length) =
      holeAppF params.length ((openRestE e base args.length).getAppArgs.map (evalF M φ)) := by
    rw [endpoint]
    funext τ
    simp only [evalF,eval_mkAppN_appList,eval_fvar,holeAppF,List.map_map]
    rw [← endpoint]
    rfl
  rw [read,recursivePiHoleAsTele base _ params.length _ σ fresh]
  simp only [List.map_map]
  rfl


/-- Fix the call's telescope and index readings at the same prefix with
an empty hole list. They then describe the field at every candidate. -/
theorem RecursiveOpening.callDomainAtPrefix {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names)
    (injective : Function.Injective names.constant) {i : Nat}
    {domain terminal cursor : Expr} {args domains : List Expr}
    (view : RecursiveFieldView opening.annotation Γ b member params opening.minimumDepth
      domain terminal args domains cursor)
    (target : IndApp terminal [recursiveFamily b member] 0
      (universes b.numUniverses b.large.toNat) params member.numIndices)
    (hit : opening.walkedDomains[i]? = some (closeArguments args domains terminal))
    (base : Nat) (later : params.length+1+i ≤ base)
    (scope : (opening.walkedTerm (closeArguments args domains terminal)).fvarsBelow base)
    (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (ps prior hs : List V) :
    let e := opening.walkedTerm (closeArguments args domains terminal)
    let frame := blockFrame params.length 1 ps [] prior
    evalF M φ e (blockFrame params.length 1 ps hs prior) =
      piTele (recursiveArgumentTele base (recursiveSpineDomains M φ args.length base e) frame)
        (fun values => appList (hs.getD 0 empty)
          ((openRestE e base args.length).getAppArgs.map
            (fun index => evalF M φ index (ConLeche.Model.Rules.setFList frame base values)))) := by
  intro e frame
  let R : FrameRel V := fun σ τ => ∀ q, ¬ (params.length ≤ q ∧ q < params.length+1) → σ q = τ q
  have agrees : R.AgreesOff (fun q => params.length ≤ q ∧ q < params.length+1) := fun _ _ h => h
  obtain ⟨ds,last,strip,invariant⟩ := opening.argumentDomainInvariants injective hit
    (view.opens.walkedArgumentDomains view.independentDomains) M φ
  have withoutHoles : ∀ D ∈ ds, ∀ ρ,
      InvOnF (fun q => ¬ (params.length ≤ q ∧ q < params.length+1)) (fun σ => eval M φ σ ρ D) := by
    intro D mem ρ
    exact (invariant D mem ρ).mono (fun q allowed => allowed.1)
  have inputs := recursiveSpineInputs M φ (fun q => params.length ≤ q ∧ q < params.length+1)
    args.length base e last ds strip withoutHoles (fun q before => by omega) R agrees
  let source := blockFrame params.length 1 ps hs prior
  have same : R source frame := liftRelAgreesOff params.length 1 ps prior (fun _ _ => True)
    source frame ⟨hs,[],trivial,rfl,rfl⟩
  rw [opening.callDomain injective view target base (by omega) scope M φ source]
  have hole : source params.length = hs.getD 0 empty := by
    change blockFrame params.length 1 ps hs prior params.length = _
    rw [blockFrame_hole (Nat.le_refl _) (by omega),Nat.sub_self]
  rw [hole]
  apply piTele_congr_tele (recursiveArgumentTeleEq R (fun _ => True) base _ inputs source frame same)
  intro values fits
  congr 1
  apply List.map_congr_left
  intro index mem
  exact constOnF_of_nestOcc agrees ((opening.callTarget injective view target base (by omega)).2.2 index mem)
    _ _ (setFListAgreesOff _ source frame same base values)

end VLean.Core.Families
