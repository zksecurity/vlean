import Proof.Families.RecursiveWalkUniform
import Proof.Families.RecursiveCrest
import Proof.Families.RecursiveWalkCandidate
import Proof.Families.RecursivePrefixFormation

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem

theorem IndArgs.abstractAt {args params block}
    (arguments : IndArgs args params block) (depth index : Nat)
    (parameters : params.map (abstractLocal depth index) = params) :
    IndArgs (args.map (abstractLocal depth index)) params block := by
  induction arguments with
  | ind_args_base => rw [parameters]; exact .ind_args_base _ _
  | ind_args_snoc p params block x prev absent ih =>
    simpa only [List.map_append,List.map_singleton] using
      IndArgs.ind_args_snoc _ _ _ _ (ih parameters) (VLean.Core.Families.Occurs.abstractLocal absent depth index)

/-- Closing an argument changes its result indices but preserves the
family head, parameter prefix and exact index arity. -/
theorem IndApp.abstractAt {e block member levels params count}
    (application : IndApp e block member levels params count) (depth index : Nat)
    (parameters : ∀ p ∈ params, usesLocal depth p = false) :
    IndApp (abstractLocal depth index e) block member levels params count := by
  have mapped : params.map (abstractLocal depth index) = params := by
    calc
      params.map (abstractLocal depth index) = params.map id :=
        List.map_congr_left (fun p h => abstractLocalOfClear (parameters p h) index)
      _ = params := by simp
  cases application
  rename_i args slot vs target spine arguments length
  rw [LiftProof.spineForm spine]
  change IndApp (abstractLocal depth index (apps (.const slot levels) args)) block member levels params count
  rw [abstractApps]
  apply IndApp.ind_app _ _ _ _ _ _ _ _ _ (constAppsSpine _ _ _)
    target (IndArgs.abstractAt arguments depth index mapped)
  simpa only [List.length_map] using length

theorem PiTail.abstractAt {e count terminal} (tail : PiTail e count terminal) (depth index : Nat) :
    PiTail (abstractLocal depth index e) count (abstractLocal depth (index+count) terminal) := by
  induction tail generalizing index with
  | pi_tail_nil => exact .pi_tail_nil _
  | pi_tail_step A B terminal n rest ih =>
    simpa only [abstractLocal,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      using PiTail.pi_tail_step _ _ _ _ (ih (index+1))

/-- The selected argument closure is a literal Pi spine whose endpoint
still has the original recursive target and index arity. -/
theorem closeArgumentsTarget {block member levels params count terminal}
    (args domains : List Expr)
    (locals : ∀ x ∈ args, ∃ d A, x = .fvar d A)
    (length : domains.length = args.length)
    (application : IndApp terminal block member levels params count)
    (parameters : ∀ d A, .fvar d A ∈ args → ∀ p ∈ params, usesLocal d p = false) :
    ∃ endpoint, PiTail (closeArguments args domains terminal) args.length endpoint ∧
      IndApp endpoint block member levels params count := by
  induction args generalizing domains with
  | nil => exact ⟨terminal,.pi_tail_nil _,application⟩
  | cons x args ih =>
    obtain ⟨d,X,rfl⟩ := locals x List.mem_cons_self
    cases domains with
    | nil => simp at length
    | cons A domains =>
      obtain ⟨endpoint,spine,target⟩ := ih domains
        (fun x mem => locals x (List.mem_cons_of_mem _ mem)) (Nat.succ.inj length)
        (fun d A mem => parameters d A (List.mem_cons_of_mem _ mem))
      refine ⟨abstractLocal d args.length endpoint,?_,IndApp.abstractAt target d args.length
        (parameters d X List.mem_cons_self)⟩
      simpa only [closeArguments,List.length_cons,Nat.zero_add] using
        PiTail.pi_tail_step A _ _ args.length (PiTail.abstractAt spine d 0)

/-- Translate a literal Pi spine and erase only carried annotations. -/
theorem PiTail.translated {e count terminal} (tail : PiTail e count terminal) (n : Names) (idx : Nat → Nat) :
    ∃ domains, ((term n idx e).eraseFVarTys).stripPis count =
      some (domains,(term n idx terminal).eraseFVarTys) := by
  induction tail with
  | pi_tail_nil => exact ⟨[],rfl⟩
  | pi_tail_step A B terminal count rest ih =>
    obtain ⟨domains,strip⟩ := ih
    refine ⟨(term n idx A).eraseFVarTys :: domains,?_⟩
    simp only [term,ConLeche.Expr.eraseFVarTys,ConLeche.Expr.replaceFVars] at strip ⊢
    simp only [ConLeche.Expr.stripPis,strip,Option.map_some]

theorem translatedNoHole (n : Names) (idx : Nat → Nat) (position : Nat)
    (clear : ∀ d, idx d ≠ position) (e : Expr) :
    ((term n idx e).eraseFVarTys).nestOcc [] position (position+1) = false := by
  rw [erasedMention]
  cases yes : (term n idx e).nestOcc [] position (position+1) with
  | false => rfl
  | true =>
    obtain ⟨d,atHole,_⟩ := termLocalMention n idx e position yes
    exact False.elim (clear d atHole)

/-- Canonical parameter replacement turns a recursive endpoint into
exactly one member hole applied to family-free, hole-free indices. -/
theorem IndApp.holeTarget {b member params endpoint count}
    (application : IndApp endpoint [recursiveFamily b member] 0
      (universes b.numUniverses b.large.toNat) params count)
    (names : Names) (injective : Function.Injective names.constant) (idx : Nat → Nat)
    (clear : ∀ d, idx d ≠ params.length)
    (parameters : params.map (fun p => (term (declarationNames names b.recFormals) idx p).eraseFVarTys) =
      ConLeche.nestPhs params.length) :
    ∃ indices : List ConLeche.Expr, indices.length = count ∧
      ((term (declarationNames names b.recFormals) idx endpoint).eraseFVarTys).replaceApps
        (ConLeche.nestCanonSub [names.constant member.former.index]
          ((familyFormals b.numUniverses).map ConLeche.Level.param) params.length) 0 params.length =
        ConLeche.Expr.mkAppN (.fvar params.length (.sort .zero)) indices ∧
      ∀ a ∈ indices, a.nestOcc [] params.length (params.length+1) = false := by
  cases application
  rename_i args slot vs target spine arguments length
  have hit := lookupExpr target
  have ceq : recursiveFamily b member = .const slot vs := by simpa only [List.getElem?_cons_zero,Option.some.injEq] using hit
  have same : slot = member.former.index := (Expr.const.inj ceq).1.symm
  subst slot
  obtain ⟨tail,argsAt,absent⟩ := IndArgs.extendsParams arguments
  have form : endpoint = apps (recursiveFamily b member) (params ++ tail) := by
    simpa only [argsAt,apps,recursiveFamily] using LiftProof.spineForm spine
  have countTail : tail.length = count := by rw [argsAt,List.length_append] at length; omega
  let ns := declarationNames names b.recFormals
  let tr := fun e => (term ns idx e).eraseFVarTys
  let levels := (familyFormals b.numUniverses).map ConLeche.Level.param
  let substitute := ConLeche.nestCanonSub [names.constant member.former.index] levels params.length
  have unchanged : (tail.map tr).map (fun a => a.replaceApps substitute 0 params.length) = tail.map tr := by
    have every : ∀ a ∈ tail.map tr, a.replaceApps substitute 0 params.length = a := by
      intro a mem
      obtain ⟨e,memberAt,rfl⟩ := List.mem_map.mp mem
      apply plainDomainUnchanged
      simpa [tr,memberNames,recursiveFamily,ns,declarationNames] using
        (occursAfterErase _ _).trans (occurrenceAtRoot ns injective idx (absent e memberAt))
    calc
      _ = (tail.map tr).map id := List.map_congr_left every
      _ = _ := by simp
  have replaced : substitute (names.constant member.former.index) levels =
      some (.fvar params.length (.sort .zero)) := by simp [substitute,ConLeche.nestCanonSub]
  have placeholders : (ConLeche.Expr.mkAppN (.const (names.constant member.former.index) levels)
      (ConLeche.nestPhs params.length)).phApp? 0 params.length =
      some (names.constant member.former.index,levels) := by
    apply phApp?_mkAppN_params _ _ (nestPhs_length _)
    intro i x atIndex
    have bound := (List.getElem?_eq_some_iff.mp atIndex).1
    rw [nestPhs_length] at bound
    exact ⟨_,by simpa using Option.some.inj (atIndex.symm.trans (nestPhs_getElem? bound))⟩
  refine ⟨tail.map tr,by simpa using countTail,?_,?_⟩
  · rw [form]
    unfold apps
    rw [RecursorProof.translateApps,eraseApplication,List.map_map,List.map_append]
    change (ConLeche.Expr.mkAppN (.const (names.constant member.former.index)
      ((universes b.numUniverses b.large.toNat).map (level ns)))
      (params.map tr ++ tail.map tr)).replaceApps substitute 0 params.length = _
    rw [selectedFormals b names,parameters,ConLeche.Expr.replaceApps_mkAppN_hit replaced placeholders,unchanged]
  · intro a mem
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp mem
    exact translatedNoHole ns idx params.length clear e

/-- The complete walked function-field spine has the canonical member
hole as its endpoint, with the original number of indices. -/
theorem RecursiveOpening.targetSpine {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names)
    (injective : Function.Injective names.constant)
    {domain terminal cursor : Expr} {args domains : List Expr}
    (view : RecursiveFieldView opening.annotation Γ b member params opening.minimumDepth
      domain terminal args domains cursor)
    (target : IndApp terminal [recursiveFamily b member] 0
      (universes b.numUniverses b.large.toNat) params member.numIndices) :
    ∃ ds indices, (opening.walkedTerm (closeArguments args domains terminal)).stripPis args.length =
      some (ds,ConLeche.Expr.mkAppN (.fvar params.length (.sort .zero)) indices) ∧
      indices.length = member.numIndices ∧
      ∀ a ∈ indices, a.nestOcc [] params.length (params.length+1) = false := by
  let ns := declarationNames names b.recFormals
  let idx := recursiveDepth params.length 1 opening.depths
  have locals : ∀ x ∈ args, ∃ d A, x = .fvar d A := fun x mem =>
    ⟨localDepth x,localDomain x,(orderedOfLocals view.order).locals x mem⟩
  have parameters : ∀ d A, .fvar d A ∈ args → ∀ p ∈ params, usesLocal d p = false := by
    intro d A mem p parameter
    have later := localsAfterDepth view.order mem
    change opening.minimumDepth ≤ d at later
    exact localClearAbove p d (Nat.le_trans (memberFvbBound parameter)
      (Nat.le_trans opening.parameterDepthBound later))
  obtain ⟨endpoint,spine,application⟩ := closeArgumentsTarget args domains locals
    (OpensWith.domainLength view.opens) target parameters
  obtain ⟨ds,strip⟩ := PiTail.translated spine ns idx
  have transformed := replaceRawFields
    (f := ConLeche.nestCanonSub [names.constant member.former.index]
      ((familyFormals b.numUniverses).map ConLeche.Level.param) params.length) (p := params.length) strip
  obtain ⟨indices,count,hit,clear⟩ := IndApp.holeTarget application names injective idx
    (fun d same => recursiveDepthNoHole params.length 1 opening.depths d (by
      change params.length ≤ idx d ∧ idx d < params.length+1
      rw [same]; omega))
    (FieldOpeningAt.parametersCanonical opening.frame)
  rw [hit] at transformed
  exact ⟨_,indices,transformed,count,clear⟩

theorem nestOccInstantiateClear (e value : ConLeche.Expr) (lo hi index : Nat)
    (clear : e.nestOcc [] lo hi = false) (input : value.nestOcc [] lo hi = false) :
    (e.instantiate1 value index).nestOcc [] lo hi = false := by
  induction e generalizing index with
  | bvar i =>
    simp only [ConLeche.Expr.instantiate1]
    split
    · exact input
    · split <;> rfl
  | _ => simp_all [ConLeche.Expr.instantiate1,ConLeche.Expr.nestOcc]

theorem instantiateApplication (head : ConLeche.Expr) (args : List ConLeche.Expr)
    (value : ConLeche.Expr) (index : Nat) :
    (head.mkAppN args).instantiate1 value index =
      (head.instantiate1 value index).mkAppN (args.map (fun a => a.instantiate1 value index)) := by
  induction args generalizing head with
  | nil => rfl
  | cons a args ih => exact ih (.app head a)

/-- Opening the argument Pis preserves the target hole, arity and
absence of holes from the result index expressions. -/
theorem openRestHoleTarget (hole : Nat) :
    ∀ count base e domains indices, e.stripPis count =
        some (domains,ConLeche.Expr.mkAppN (.fvar hole (.sort .zero)) indices) →
      (∀ a ∈ indices, a.nestOcc [] hole (hole+1) = false) → hole < base →
      ∃ output, openRestE e base count = ConLeche.Expr.mkAppN (.fvar hole (.sort .zero)) output ∧
        output.length = indices.length ∧
        ∀ a ∈ output, a.nestOcc [] hole (hole+1) = false := by
  intro count
  induction count with
  | zero =>
    intro base e domains indices strip clear fresh
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj strip)
    exact ⟨indices,rfl,rfl,clear⟩
  | succ count ih =>
    intro base e domains indices strip clear fresh
    cases e <;> try contradiction
    case forallE A B =>
      obtain ⟨⟨ds,last⟩,rest,eq⟩ := Option.map_eq_some_iff.mp strip
      obtain ⟨_,rfl⟩ := Prod.mk.inj eq
      obtain ⟨after,opened,_⟩ := ConLeche.stripPis_instantiate1_full
        (v := .fvar base A) count 0 rest
      rw [instantiateApplication] at opened
      simp only [Nat.zero_add] at opened
      have clean : ∀ a ∈ indices.map (fun a => a.instantiate1 (.fvar base A) count),
          a.nestOcc [] hole (hole+1) = false := by
        intro a mem
        obtain ⟨a,atIndex,rfl⟩ := List.mem_map.mp mem
        apply nestOccInstantiateClear a (.fvar base A) hole (hole+1) count (clear a atIndex)
        simp only [ConLeche.Expr.nestOcc]
        simp; omega
      obtain ⟨output,endpoint,length,absent⟩ := ih (base+1) _ after _ opened clean (by omega)
      exact ⟨output,endpoint,by simpa using length,absent⟩

/-- After opening the selected function-field arguments, its endpoint
reads as the canonical hole application, with constant index readings
along every relation that agrees away from that hole. -/
theorem RecursiveOpening.targetReading {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names)
    (injective : Function.Injective names.constant)
    {domain terminal cursor : Expr} {args domains : List Expr}
    (view : RecursiveFieldView opening.annotation Γ b member params opening.minimumDepth
      domain terminal args domains cursor)
    (target : IndApp terminal [recursiveFamily b member] 0
      (universes b.numUniverses b.large.toNat) params member.numIndices)
    (base : Nat) (fresh : params.length < base)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) :
    ∃ indices : List ((Nat → V) → V), indices.length = member.numIndices ∧
      evalF M φ (openRestE (opening.walkedTerm (closeArguments args domains terminal)) base args.length) =
        holeAppF params.length indices ∧
      ∀ R : FrameRel V, R.AgreesOff (fun q => params.length ≤ q ∧ q < params.length+1) →
        ∀ e ∈ indices, ConstOnF R e := by
  obtain ⟨ds,indices,strip,count,clear⟩ := opening.targetSpine injective view target
  obtain ⟨output,endpoint,length,absent⟩ := openRestHoleTarget params.length args.length base _ ds indices strip clear fresh
  refine ⟨output.map (evalF M φ),by simpa using length.trans count,?_,?_⟩
  · rw [endpoint]
    funext σ
    simp only [evalF,eval_mkAppN_appList,eval_fvar,holeAppF,List.map_map]
    rfl
  · intro R agree e mem
    obtain ⟨a,atIndex,rfl⟩ := List.mem_map.mp mem
    exact constOnF_of_nestOcc agree (absent a atIndex)

end VLean.Core.Families
