import Proof.Families.MutualCallDenoted
import Proof.Families.MutualBranchData
import Proof.Families.MutualCallIndexFit
import Proof.Families.MutualPrefixRead
import Proof.Families.RecursiveEquationDenoted

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

private theorem appsJoin (h : Expr) (xs ys : List Expr) : apps (apps h xs) ys = apps h (xs ++ ys) := by
  simp [apps,List.foldl_append]

/-- The minor of constructor `j` of member `i` is a binder of the common prefix. -/
theorem MutualFamily.minorMem {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (i : Fin b.members.length) (j : Fin b.members[i].ctors.length) :
    (family.constructorLayout i j).minor ∈ L.prefixVars := by
  rw [L.prefixVars_eq]
  apply List.mem_append_right
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨family.memberLayout i,List.getElem_mem _,List.mem_map.mpr ⟨family.constructorLayout i j,List.getElem_mem _,rfl⟩⟩

/-- The motive of member `t` is a binder of the common prefix. -/
theorem MutualFamily.motiveMem {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (t : Fin b.members.length) : (family.memberLayout t).motive ∈ L.prefixVars := by
  rw [L.prefixVars_eq]
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_of_getElem? (family.motiveAt t)))

/-- The equation of constructor `j` of member `i` is well-denoted wherever
every member's recursor type is, once every recursor's value lies in its
type. Each actual recursive call reads the recursor of its own target
member; the fields and calls are read from the checked minor and its rows. -/
theorem MutualBranchReadout.equationDenoted {roles ann Γ b L}
    {family : MutualFamily roles ann Γ b L} {n : Names}
    {i : Fin b.members.length} {j : Fin b.members[i].ctors.length}
    (branch : MutualBranchReadout family n i j)
    (rc : ∀ t : Fin b.members.length, Closed (b.numUniverses+b.large.toNat) b.members[t].recursor.type)
    (rhsClosed : Closed (b.numUniverses+b.large.toNat) b.members[i].ctors[j].rhs)
    {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat}
    (typed : ∀ t : Fin b.members.length,
      WellDenoted M φ ConLeche.σ₀ ConLeche.ρ₀ (b.members[t].recursor.translate n b.recFormals).type)
    (leafType : ∀ t : Fin b.members.length,
      M (n.constant b.members[t].recursor.index) (b.recFormals.map φ) ∈ˢ
        evalS M φ (b.members[t].recursor.translate n b.recFormals).type) :
    WellDenoted M φ ConLeche.σ₀ ConLeche.ρ₀ (blockRule b n b.members[i].ctors[j]).rhs := by
  let ns := declarationNames n b.recFormals
  let r := branch.readout
  let cl := family.constructorLayout i j
  have eF : (family.constructorLayout i j).fields.length = cl.fields.length := rfl
  have eH : (family.constructorLayout i j).hyps.length = cl.hyps.length := rfl
  let pre := L.prefixVars
  let hi := arrayFvb pre
  let low := max (arrayFvb cl.fields) (arrayFvb pre)
  have shape := r.minorShape
  have hiLow : hi ≤ low := Nat.le_max_right _ _
  have recShape := (family.memberAt i).recursor
  -- the opened recursor prefix of member `i`
  have tf := translatedNoFvar ns (rc i).1
  have rf := translatedNoFvar ns rhsClosed.1
  have t0 := ConLeche.Expr.WScoped.of_not_hasFvar (d := 0) tf
  have r0 := ConLeche.Expr.WScoped.of_not_hasFvar (d := 0) rf
  have openR := reopenBinders (fun _ _ _ _ _ => id) recShape.typeShape ns id
  simp only [List.append_assoc,List.map_append] at openR
  obtain ⟨_,po⟩ := openR.first
  have ord : OrderedBinders pre := (orderedOfLocals recShape.localOrder).left.left
  have bound (x) (hx : x ∈ pre.map (term ns id)) : binderKey x < hi := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have size := memberFvbBound hy
    conv at size => lhs; arg 1; rw [ord.locals y hy]
    conv => lhs; arg 1; arg 3; rw [ord.locals y hy]
    exact size
  have below {e : ConLeche.Expr} (he : e.fvarsBelow 0) := ConLeche.Expr.fvarsBelow_mono (Nat.zero_le hi) he
  have domains := po.domainsBelow (below t0.fvarsBelow) bound
  -- the minor of this constructor
  have minorEq : cl.minor = .fvar cl.minorDepth cl.minorType := shape.localExpr
  have inPre : Expr.fvar cl.minorDepth cl.minorType ∈ pre := by
    rw [← minorEq]; exact family.minorMem i j
  have minorHit := List.mem_map_of_mem (f := term ns id) inPre
  have minB := domains cl.minorDepth (term ns id cl.minorType) minorHit
  -- the equation's lambdas
  have lam := openRuleBinders shape.equationBody ns
  rw [List.map_append] at lam
  obtain ⟨_,lp,lf⟩ := lam.splitAt
  have tailB := lp.scoped (below r0.fvarsBelow) bound
  change WellDenoted M φ ConLeche.σ₀ ConLeche.ρ₀ (term ns id b.members[i].ctors[j].rhs)
  apply lp.wellDenoted po (orderedFrom ord (fun _ _ => Nat.zero_le _) ns) r0.fvarsBelow t0.fvarsBelow _ _ (typed i)
  intro σ _ ps
  have wt := (WD_fvar_irrel tf ConLeche.σ₀ σ ConLeche.ρ₀).mp (typed i)
  have wtSlots := po.typedBinders wt (fun f mem => by
    have non := ConLeche.Expr.fvarLeaves_eq_nil_of_not_hasFvar tf
    rw [non] at mem; contradiction) ps
  have formed := (wtSlots _ _ minorHit).1.1
  have value := ps _ _ minorHit
  have mf := reopenBinders (fun _ _ _ _ _ => id) shape.typeShape ns id
  rw [List.map_append] at mf
  obtain ⟨_,mfFields⟩ := mf.first
  apply lf.wellDenoted mfFields (orderedFrom (orderedOfLocals r.fieldOrder) (fun _ => localsAfterDepth r.fieldOrder) ns)
    tailB minB σ _ formed
  intro τ keep fv
  have depthLt := bound _ minorHit
  change cl.minorDepth < hi at depthLt
  have old := eval_congr_σ (M := M) (φ := φ) keep ConLeche.ρ₀ minB
  have mem : τ cl.minorDepth ∈ˢ eval M φ τ ConLeche.ρ₀ (term ns id cl.minorType) := by
    rw [keep _ depthLt,old]; exact value
  have wf := (WD_congr_σ (M := M) (φ := φ) keep ConLeche.ρ₀ minB).mpr formed
  -- the prefix stays typed at every valuation agreeing below the calls
  have preAt (υ : Nat → V) (agree : ∀ l, l < low → υ l = τ l) :
      BinderMembers (M := M) (φ := φ) υ ConLeche.ρ₀ (pre.map (term ns id)) := by
    intro d A hit
    have dlt : d < hi := bound _ hit
    have agreeHi : ∀ l, l < hi → υ l = σ l := fun l lt =>
      (agree l (Nat.lt_of_lt_of_le lt hiLow)).trans (keep l lt)
    rw [agreeHi d dlt,eval_congr_σ agreeHi ConLeche.ρ₀ (domains d A hit)]
    exact ps d A hit
  -- the calls are scoped below the fields
  have bodyBound := CloseLam.bodyFvb shape.equationBody (by
    have := family.minorMem i j
    intro h; rw [List.append_eq_nil_iff] at h; rw [h.1] at this; simp at this)
  have rowsBound : arrayFvb (pre ++ cl.fields) ≤ low := by
    apply arrayFvbLe
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact Nat.le_trans (memberFvbBound h) (Nat.le_max_right _ _)
    · exact Nat.le_trans (memberFvbBound h) (Nat.le_max_left _ _)
  have callBelow (c : Expr) (hc : c ∈ cl.calls) : (term ns id c).fvarsBelow low := by
    apply closedTermBelow
    have member := (appsFvbMember cl.calls (apps cl.minor cl.fields)).2 c hc
    have callsLe : (apps (apps cl.minor cl.fields) cl.calls).fvb ≤ low := Nat.le_trans bodyBound rowsBound
    exact Nat.le_trans member callsLe
  -- the hypotheses lie above the fields
  have hypsAbove (d : Nat) (A : Expr) (hit : Expr.fvar d A ∈ cl.hyps) : low ≤ d := by
    have := localsAfterDepth shape.orderedHyps hit
    simpa only [localDepth] using this
  let fieldValues := argumentValues τ cl.fields
  let callValues := cl.calls.map (fun c => eval M φ τ ConLeche.ρ₀ (term ns id c))
  have callCount : cl.calls.length = cl.hyps.length := by
    rw [← branch.calls,← branch.hypotheses]; simp
  let Q : Nat → Prop := fun k => ∀ c, cl.calls[k - cl.fields.length]? = some c → cl.fields.length ≤ k →
    WellDenoted M φ τ ConLeche.ρ₀ (term ns id c)
  have fieldOrd : OrderedBinders cl.fields := orderedOfLocals r.fieldOrder
  have spine := closedPiSpine ns τ Q shape.typeShape (τ cl.minorDepth) (fieldValues ++ callValues)
    (by simp [fieldValues,callValues,argumentValues,callCount] <;> omega) wf mem (by
      intro k d A υ hit reach typedA
      -- a slot keeps the values of the fields assigned before it
      have keepFields : ∀ l, (∀ (k' d' : Nat) (A' : Expr), cl.fields.length ≤ k' → k' < k →
          (cl.fields ++ cl.hyps)[k']? = some (.fvar d' A') → d' ≠ l) → υ l = τ l := by
        intro l offHyps
        apply reach.keeps l
        intro k' d' A' at' same
        have kLt : k' < k := by
          have := (List.getElem?_eq_some_iff.mp at').1; simp at this; omega
        rw [List.getElem?_take_of_lt kLt] at at'
        rw [List.getElem?_take_of_lt kLt]
        by_cases fk : k' < cl.fields.length
        · rw [List.getElem?_append_left fk] at at'
          rw [List.getElem?_append_left (by simp [fieldValues,argumentValues,fk])]
          simp only [fieldValues,argumentValues,List.getElem?_map,at',Option.map_some,localDepth]
          rw [same]
        · exact absurd same (offHyps _ _ _ (by omega) kLt at')
      by_cases fi : k < cl.fields.length
      · rw [List.getElem?_append_left fi] at hit
        have same : υ = τ := by
          funext l
          exact keepFields l (fun k' _ _ lo hi => absurd (Nat.lt_of_le_of_lt lo hi) (by omega))
        subst same
        have at' : (fieldValues ++ callValues).getD k empty = υ d := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by simpa [fieldValues,argumentValues] using fi)]
          simp [fieldValues,argumentValues,hit,localDepth]
        refine ⟨?_,fun c _ le => absurd le (by omega)⟩
        rw [at']
        exact fv d (term ns id A) (List.mem_map_of_mem (f := term ns id) (List.mem_of_getElem? hit))
      · rw [List.getElem?_append_right (by omega)] at hit
        let k' := k - cl.fields.length
        rw [← branch.hypotheses,List.getElem?_map] at hit
        obtain ⟨info,atInfo,hypEq⟩ := Option.map_eq_some_iff.mp hit
        simp only [MutualCallInfo.hypothesis,Expr.fvar.injEq] at hypEq
        obtain ⟨rfl,rfl⟩ := hypEq
        have callAt : cl.calls[k']? = some info.call := by
          rw [← branch.calls,List.getElem?_map,atInfo]; rfl
        have agree : ∀ l, l < low → υ l = τ l := by
          intro l lt
          apply keepFields l
          intro k'' d' A' lo _ at'
          rw [List.getElem?_append_right lo] at at'
          have := hypsAbove d' A' (List.mem_of_getElem? at')
          omega
        -- the call's target member
        have tlt : info.targetIndex < b.members.length := (List.getElem?_eq_some_iff.mp info.memberAt).1
        let t : Fin b.members.length := ⟨info.targetIndex,tlt⟩
        have targetEq : info.targetMember = b.members[t] :=
          ((List.getElem?_eq_some_iff.mp info.memberAt).2).symm
        have motiveEq : info.motive = (family.memberLayout t).motive :=
          Option.some.inj (info.motiveAt.symm.trans (family.motiveAt t))
        have count : info.indices.length = (family.memberLayout t).indices.length := by
          rw [IndApp.indexCountAt info.target info.result,targetEq]
          exact (family.memberAt t).former.indexCount.symm
        obtain ⟨wdCall,memCall⟩ := info.denoted ns υ typedA (by
          intro υ' agree' is x len sp pr
          rw [targetEq]
          rw [motiveEq] at sp pr ⊢
          simp only [MutualMemberLayout.motive,term,eval_fvar] at sp pr ⊢
          exact (family.memberAt t).recursor.recursorAtMotive (family.motiveMem t) n (rc t) (typed t) (leafType t)
            υ' (preAt υ' (fun l lt => (agree' l lt).trans (agree l lt))) is x (len.trans count) sp pr)
        have callIn : info.call ∈ cl.calls := List.mem_of_getElem? callAt
        have same := eval_congr_σ (M := M) (φ := φ) (fun l lt => (agree l lt).symm) ConLeche.ρ₀ (callBelow _ callIn)
        have at' : (fieldValues ++ callValues).getD k empty = eval M φ τ ConLeche.ρ₀ (term ns id info.call) := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by simp [fieldValues,argumentValues]; omega)]
          simp [fieldValues,argumentValues,callValues,callAt,k']
        refine ⟨by rw [at',same]; exact memCall,?_⟩
        intro c hc _
        rw [callAt] at hc
        cases hc
        exact (WD_congr_σ (M := M) (φ := φ) (fun l lt => (agree l lt).symm) ConLeche.ρ₀ (callBelow _ callIn)).mpr wdCall)
  obtain ⟨applies,sides,_⟩ := spine
  change WellDenoted M φ τ ConLeche.ρ₀ (term ns id (apps (apps cl.minor cl.fields) cl.calls))
  have headEq : term ns id cl.minor = .fvar cl.minorDepth (term ns id cl.minorType) :=
    congrArg (term ns id) minorEq
  rw [appsJoin,apps,RecursorProof.translateApps,headEq]
  apply WD_mkAppN_of_spineOk _ (by simp)
  · intro a ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    rcases List.mem_append.mp hy with h | h
    · rw [fieldOrd.locals y h]; simp [term]
    · obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp h
      have kLt : k < cl.calls.length := (List.getElem?_eq_some_iff.mp hk).1
      apply sides (cl.fields.length+k) (by simp [List.length_append]; omega) y
        (by simpa using hk) (Nat.le_add_right _ _)
  · simp only [eval_fvar]
    rw [List.map_append,List.map_append,argumentsEval ns τ ConLeche.ρ₀ _ fieldOrd,List.map_map]
    exact applies

/-- `equationDenoted` at every level valuation, from the type law of every
member recursor's record in the model. -/
theorem MutualBranchReadout.equationDenotedOfConstTy {roles ann Γ b L}
    {family : MutualFamily roles ann Γ b L} {n : Names}
    {i : Fin b.members.length} {j : Fin b.members[i].ctors.length}
    (branch : MutualBranchReadout family n i j)
    (rc : ∀ t : Fin b.members.length, Closed (b.numUniverses+b.large.toNat) b.members[t].recursor.type)
    (rhsClosed : Closed (b.numUniverses+b.large.toNat) b.members[i].ctors[j].rhs)
    {M : ConLeche.Name → List Nat → V}
    (ty : ∀ t : Fin b.members.length, ConstTy M (recursiveRecursorInfo b b.members[t] n))
    (φ : ConLeche.Name → Nat) :
    WellDenoted M φ ConLeche.σ₀ ConLeche.ρ₀ (blockRule b n b.members[i].ctors[j]).rhs := by
  let vals := b.recFormals.map φ
  let ψ := ConLeche.Level.assign b.recFormals vals
  have same : ∀ p ∈ b.recFormals, ψ p = φ p := ConLeche.Model.assign_map_self φ b.recFormals
  have law (t : Fin b.members.length) :
      WellDenotedTy M ψ ConLeche.σ₀ ConLeche.ρ₀ (b.members[t].recursor.translate n b.recFormals).type ∧
        M (b.members[t].recursor.translate n b.recFormals).name vals ∈ˢ
          eval M ψ ConLeche.σ₀ ConLeche.ρ₀ (b.members[t].recursor.translate n b.recFormals).type :=
    ty t vals (by simp [vals,recursiveRecursorInfo,ConLeche.ConstantInfo.toConstantVal,Constant.translate])
  have defined (t : Fin b.members.length) :
      (b.members[t].recursor.translate n b.recFormals).type.allLevelParamsDefined b.recFormals = true :=
    templateLevels n _ _ (b.recArity ▸ (rc t).2.2)
  apply branch.equationDenoted rc rhsClosed
  · intro t
    exact (WD_congr_φ same ConLeche.ρ₀ (defined t)).mp (law t).1.1
  · intro t
    change M (b.members[t].recursor.translate n b.recFormals).name vals ∈ˢ
      eval M φ ConLeche.σ₀ ConLeche.ρ₀ (b.members[t].recursor.translate n b.recFormals).type
    rw [← eval_congr_φ same ConLeche.ρ₀ (defined t)]
    exact (law t).2

end VLean.Core.Families
