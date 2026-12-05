import Proof.Families.RecursiveCallDenoted
import Proof.Families.RecursiveBranchData
import Proof.Families.RecursiveCallIndexFit
import Proof.Families.RecursiveRecursorRecord

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

private theorem appsAppend (h : Expr) (xs ys : List Expr) : apps (apps h xs) ys = apps h (xs ++ ys) := by
  simp [apps,List.foldl_append]

/-- The equation of a recursive constructor is well-denoted wherever the
recursor type is, once the recursor's value lies in that type. The
fields and the actual recursive calls are read from the checked minor and
its rows; the recursor's value enters only through its type. -/
theorem RecursiveBranchReadout.equationDenoted {roles ann Γ b member}
    {o : RecursiveFrame roles ann Γ b member} {n : Names} {j : Fin member.ctors.length}
    (branch : RecursiveBranchReadout o n j)
    (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (rhsClosed : Closed (b.numUniverses+b.large.toNat) member.ctors[j].rhs)
    {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat}
    (typed : WellDenoted M φ ConLeche.σ₀ ConLeche.ρ₀ (member.recursor.translate n b.recFormals).type)
    (leafType : M (n.constant member.recursor.index) (b.recFormals.map φ) ∈ˢ
      evalS M φ (member.recursor.translate n b.recFormals).type) :
    WellDenoted M φ ConLeche.σ₀ ConLeche.ρ₀ (blockRule b n member.ctors[j]).rhs := by
  let ns := declarationNames n b.recFormals
  let r := branch.readout
  let pre := o.prefixVars
  let hi := arrayFvb pre
  let low := r.minimumDepth
  have shape := r.minorShape
  have lowEq : low = max (arrayFvb r.fields) (arrayFvb pre) := r.minimumExact
  have hiLow : hi ≤ low := by rw [lowEq]; exact Nat.le_max_right _ _
  -- the opened recursor prefix
  have tf := translatedNoFvar ns rc.1
  have rf := translatedNoFvar ns rhsClosed.1
  have t0 := ConLeche.Expr.WScoped.of_not_hasFvar (d := 0) tf
  have r0 := ConLeche.Expr.WScoped.of_not_hasFvar (d := 0) rf
  have openR := reopenBinders (fun _ _ _ _ _ => id) o.recursor.typeShape ns id
  change OpensAs (((pre ++ o.indices) ++ [_]).map (term ns id)) _ _ at openR
  simp only [List.append_assoc,List.map_append] at openR
  obtain ⟨_,po⟩ := openR.first
  have ord : OrderedBinders pre := (orderedOfLocals o.recursor.localOrder).left.left
  have bound (x) (hx : x ∈ pre.map (term ns id)) : binderKey x < hi := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have size := memberFvbBound hy
    conv at size => lhs; arg 1; rw [ord.locals y hy]
    conv => lhs; arg 1; arg 3; rw [ord.locals y hy]
    exact size
  have below {e : ConLeche.Expr} (he : e.fvarsBelow 0) := ConLeche.Expr.fvarsBelow_mono (Nat.zero_le hi) he
  have domains := po.domainsBelow (below t0.fvarsBelow) bound
  -- the minor of this constructor
  have minorEq := shape.localExpr
  have inPre : Expr.fvar r.minorDepth r.minorType ∈ pre := by
    rw [← minorEq]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_of_getElem? branch.minorAt))
  have minorHit := List.mem_map_of_mem (f := term ns id) inPre
  have minB := domains r.minorDepth (term ns id r.minorType) minorHit
  -- the equation's lambdas
  have lam := openRuleBinders shape.equationBody ns
  rw [List.map_append] at lam
  obtain ⟨_,lp,lf⟩ := lam.splitAt
  have tailB := lp.scoped (below r0.fvarsBelow) bound
  change WellDenoted M φ ConLeche.σ₀ ConLeche.ρ₀ (term ns id member.ctors[j].rhs)
  apply lp.wellDenoted po (orderedFrom ord (fun _ _ => Nat.zero_le _) ns) r0.fvarsBelow t0.fvarsBelow _ _ typed
  intro σ _ ps
  have wt := (WD_fvar_irrel tf ConLeche.σ₀ σ ConLeche.ρ₀).mp typed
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
  change r.minorDepth < hi at depthLt
  have old := eval_congr_σ (M := M) (φ := φ) keep ConLeche.ρ₀ minB
  have mem : τ r.minorDepth ∈ˢ eval M φ τ ConLeche.ρ₀ (term ns id r.minorType) := by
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
  have bodyBound := CloseLam.bodyFvb shape.equationBody (by simp)
  have rowsBound : arrayFvb (pre ++ r.fields) ≤ low := by
    apply arrayFvbLe
    intro x hx
    rw [lowEq]
    rcases List.mem_append.mp hx with h | h
    · exact Nat.le_trans (memberFvbBound h) (Nat.le_max_right _ _)
    · exact Nat.le_trans (memberFvbBound h) (Nat.le_max_left _ _)
  have callBelow (c : Expr) (hc : c ∈ r.calls) : (term ns id c).fvarsBelow low := by
    apply closedTermBelow
    have member := (appsFvbMember r.calls (apps branch.minor r.fields)).2 c hc
    have callsLe : (apps (apps branch.minor r.fields) r.calls).fvb ≤ low := Nat.le_trans bodyBound rowsBound
    exact Nat.le_trans member callsLe
  -- the hypotheses lie above the fields
  have hypsAbove (d : Nat) (A : Expr) (hit : Expr.fvar d A ∈ r.hypotheses) : low ≤ d := by
    have := localsAfterDepth shape.orderedHyps hit
    simp only [localDepth] at this
    rw [lowEq]; exact this
  let fieldValues := argumentValues τ r.fields
  let callValues := r.calls.map (fun c => eval M φ τ ConLeche.ρ₀ (term ns id c))
  have callCount : r.calls.length = r.hypotheses.length := by
    rw [← branch.calls,← branch.hypotheses]; simp
  let Q : Nat → Prop := fun i => ∀ c, r.calls[i - r.fields.length]? = some c → r.fields.length ≤ i →
    WellDenoted M φ τ ConLeche.ρ₀ (term ns id c)
  have fieldOrd : OrderedBinders r.fields := orderedOfLocals r.fieldOrder
  have spine := closedPiSpine ns τ Q shape.typeShape (τ r.minorDepth) (fieldValues ++ callValues)
    (by simp [fieldValues,callValues,argumentValues,callCount]) wf mem (by
      intro i d A υ hit reach typedA
      -- a slot keeps the values of the fields assigned before it
      have keepFields : ∀ l, (∀ (k d' : Nat) (A' : Expr), r.fields.length ≤ k → k < i →
          (r.fields ++ r.hypotheses)[k]? = some (.fvar d' A') → d' ≠ l) → υ l = τ l := by
        intro l offHyps
        apply reach.keeps l
        intro k d' A' at' same
        have kLt : k < i := by
          have := (List.getElem?_eq_some_iff.mp at').1; simp at this; omega
        rw [List.getElem?_take_of_lt kLt] at at'
        rw [List.getElem?_take_of_lt kLt]
        by_cases fk : k < r.fields.length
        · rw [List.getElem?_append_left fk] at at'
          rw [List.getElem?_append_left (by simp [fieldValues,argumentValues,fk])]
          simp only [fieldValues,argumentValues,List.getElem?_map,at',Option.map_some,localDepth]
          rw [same]
        · exact absurd same (offHyps _ _ _ (by omega) kLt at')
      by_cases fi : i < r.fields.length
      · rw [List.getElem?_append_left fi] at hit
        have same : υ = τ := by
          funext l
          exact keepFields l (fun k _ _ lo hi => absurd (Nat.lt_of_le_of_lt lo hi) (by omega))
        subst same
        have at' : (fieldValues ++ callValues).getD i empty = υ d := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by simpa [fieldValues,argumentValues] using fi)]
          simp [fieldValues,argumentValues,hit,localDepth]
        refine ⟨?_,fun c _ le => absurd le (by omega)⟩
        rw [at']
        exact fv d (term ns id A) (List.mem_map_of_mem (f := term ns id) (List.mem_of_getElem? hit))
      · rw [List.getElem?_append_right (by omega)] at hit
        let k := i - r.fields.length
        rw [← branch.hypotheses,List.getElem?_map] at hit
        obtain ⟨info,atInfo,hypEq⟩ := Option.map_eq_some_iff.mp hit
        simp only [RecursiveCallInfo.hypothesis,Expr.fvar.injEq] at hypEq
        obtain ⟨rfl,rfl⟩ := hypEq
        have callAt : r.calls[k]? = some info.call := by
          rw [← branch.calls,List.getElem?_map,atInfo]; rfl
        have agree : ∀ l, l < low → υ l = τ l := by
          intro l lt
          apply keepFields l
          intro k' d' A' lo _ at'
          rw [List.getElem?_append_right lo] at at'
          have := hypsAbove d' A' (List.mem_of_getElem? at')
          omega
        have count : info.indices.length = o.indices.length :=
          (CallIndexFit.IndApp.indexCount info.target info.result).trans o.former.indexCount.symm
        obtain ⟨wdCall,memCall⟩ := info.denoted ns υ typedA (by
          intro υ' agree' is x len sp pr
          exact o.recursorAtMotive n rc typed leafType υ' (preAt υ' (fun l lt => (agree' l lt).trans (agree l lt)))
            is x (len.trans count) sp pr)
        have callIn : info.call ∈ r.calls := List.mem_of_getElem? callAt
        have same := eval_congr_σ (M := M) (φ := φ) (fun l lt => (agree l lt).symm) ConLeche.ρ₀ (callBelow _ callIn)
        have at' : (fieldValues ++ callValues).getD i empty = eval M φ τ ConLeche.ρ₀ (term ns id info.call) := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by simp [fieldValues,argumentValues]; omega)]
          simp [fieldValues,argumentValues,callValues,callAt,k]
        refine ⟨by rw [at',same]; exact memCall,?_⟩
        intro c hc _
        rw [callAt] at hc
        cases hc
        exact (WD_congr_σ (M := M) (φ := φ) (fun l lt => (agree l lt).symm) ConLeche.ρ₀ (callBelow _ callIn)).mpr wdCall)
  obtain ⟨applies,sides,_⟩ := spine
  change WellDenoted M φ τ ConLeche.ρ₀ (term ns id (apps (apps branch.minor r.fields) r.calls))
  have headEq : term ns id branch.minor = .fvar r.minorDepth (term ns id r.minorType) := by
    exact congrArg (term ns id) minorEq
  rw [appsAppend,apps,RecursorProof.translateApps,headEq]
  apply WD_mkAppN_of_spineOk _ (by simp)
  · intro a ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    rcases List.mem_append.mp hy with h | h
    · rw [fieldOrd.locals y h]; simp [term]
    · obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp h
      have kLt : k < r.calls.length := (List.getElem?_eq_some_iff.mp hk).1
      apply sides (r.fields.length+k) (by simp [List.length_append,← callCount]; omega) y
        (by simpa using hk) (Nat.le_add_right _ _)
  · simp only [eval_fvar]
    rw [List.map_append,List.map_append,argumentsEval ns τ ConLeche.ρ₀ _ fieldOrd,List.map_map]
    exact applies

/-- `equationDenoted` at every level valuation, from the type law of the
recursor's record in the model. -/
theorem RecursiveBranchReadout.equationDenotedOfConstTy {roles ann Γ b member}
    {o : RecursiveFrame roles ann Γ b member} {n : Names} {j : Fin member.ctors.length}
    (branch : RecursiveBranchReadout o n j)
    (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (rhsClosed : Closed (b.numUniverses+b.large.toNat) member.ctors[j].rhs)
    {M : ConLeche.Name → List Nat → V} (ty : ConstTy M (recursiveRecursorInfo b member n))
    (φ : ConLeche.Name → Nat) :
    WellDenoted M φ ConLeche.σ₀ ConLeche.ρ₀ (blockRule b n member.ctors[j]).rhs := by
  let cv := member.recursor.translate n b.recFormals
  let vals := b.recFormals.map φ
  let ψ := ConLeche.Level.assign b.recFormals vals
  have law := ty vals (by simp [vals,recursiveRecursorInfo,ConLeche.ConstantInfo.toConstantVal,Constant.translate])
  change WellDenotedTy M ψ ConLeche.σ₀ ConLeche.ρ₀ cv.type ∧
    M cv.name vals ∈ˢ eval M ψ ConLeche.σ₀ ConLeche.ρ₀ cv.type at law
  have same : ∀ p ∈ b.recFormals, ψ p = φ p := ConLeche.Model.assign_map_self φ b.recFormals
  have defined : cv.type.allLevelParamsDefined b.recFormals = true :=
    templateLevels n _ _ (b.recArity ▸ rc.2.2)
  apply branch.equationDenoted rc rhsClosed
  · exact (WD_congr_φ same ConLeche.ρ₀ defined).mp law.1.1
  · change M cv.name vals ∈ˢ eval M φ ConLeche.σ₀ ConLeche.ρ₀ cv.type
    rw [← eval_congr_φ same ConLeche.ρ₀ defined]
    exact law.2

end VLean.Core.Families
