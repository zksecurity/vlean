import Proof.Families.MutualPrefixRead
import Proof.Families.MutualNormalization
import Proof.Families.SharedPreparedParameters
import Proof.Families.RecursiveMotive

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- `OpensWith.sharedLocals` for an opening with a shared prefix: the shared
binders carry their facts from the opening that introduced them. -/
theorem OpensWith.sharedLocalsShared {ann : Nat → Option Nat} {Γ : Context} {raw : Bool} {shared : Nat}
    {t z : Expr} {xs ds : List Expr} (h : Opens ann Γ raw shared t xs ds z)
    {n : Names} {env : ConLeche.Env} (m : EnvModel V env)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n env) {φ : ConLeche.Name → Nat} {w : World} {σ : Nat → V}
    (formed : FormedAt m.M φ n w σ t) (params : SharedLocals m.M φ n w σ (xs.take shared)) :
    SharedLocals m.M φ n w σ xs := by
  induction h generalizing w σ with
  | nil => trivial
  | @pi t A X B body z d shared xs ds head strip cv typed fresh scope _ inst tail ih =>
    have pi := formed.reduce m ag (head.imp_right And.right)
    cases shared with
    | zero =>
      have x := pi.domain.stripped m ag (strip rfl) cv typed
      have push := pi.openBody m ag x cv fresh.2 scope.2.2.1 inst
      exact ⟨x,fun v hv => ih (push.2 v hv) trivial⟩
    | succ s =>
      obtain ⟨x,rest⟩ := params
      have push := pi.openBody m ag x cv fresh.2 scope.2.2.1 inst
      exact ⟨x,fun v hv => ih (push.2 v hv) (rest v hv)⟩

/-- Read every binder annotation of member `i`'s former at the recursor's
level assignment. Later members share the first former's parameters. -/
theorem MutualFamily.annotatedMembers {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (fixed : withColumns Γ b roles = Γ)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    {n : Names} {E : ConLeche.Env} (m : EnvModel V E) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    (i : Fin b.members.length)
    (φ : ConLeche.Name → Nat) (σ : Nat → V) (f : V)
    (former : f ∈ˢ evalS m.M φ (b.members[i].former.translate n (familyFormals b.numUniverses)).type)
    (spine : SpineOk f (argumentValues σ (L.params ++ (family.memberLayout i).indices)))
    (nonPoint : appList f (argumentValues σ (L.params ++ (family.memberLayout i).indices)) ≠ pt) :
    ∀ x ∈ L.params ++ (family.memberLayout i).indices, σ (localDepth x) ∈ˢ eval m.M φ σ ConLeche.ρ₀
      (term (declarationNames n b.recFormals) id (localDomain x)) := by
  let ns := declarationNames n b.recFormals
  let ml := family.memberLayout i
  let xs := L.params ++ ml.indices
  let vars := binderDomains ns emptyWorld xs
  let T := ConLeche.closeTelescope vars 0 (.sort (level ns ml.result))
  have check := (family.memberAt i).former
  have mem := List.getElem_mem i.isLt
  obtain ⟨opening,ending,_⟩ := family.replay fixed closed m ag owners scope fresh noRole i
  obtain ⟨context,locals⟩ := family.parameterEvidence fixed closed m ag owners scope fresh noRole
  have prior : BinderContext ns emptyWorld (xs.take (if i.val = 0 then 0 else L.params.length)) := by
    split
    · trivial
    · simpa only [xs,List.take_append_length] using context
  have previous (ψ) : SharedLocals m.M ψ ns emptyWorld ConLeche.σ₀
      (xs.take (if i.val = 0 then 0 else L.params.length)) := by
    split
    · trivial
    · simpa only [xs,List.take_append_length] using locals ψ
  have cs {e e' : Expr} {us : List Level} (h : LInst e us e') : e'.fvb = e.fvb ∧ e'.lbr = e.lbr := by
    induction h <;> simp_all [Expr.fvb,Expr.lbr]
  have bounds := cs check.shift
  have fc := closed _ mem
  let formedOpen := formedShift fc (family.formed _ mem) check.shift n m ag
  have g := agreementsAtFormals (Γ := Γ) ag b.recFormals
  obtain ⟨⟨doms,raw⟩,read⟩ := normalizedFormerShared opening ending ns m g
    ⟨bounds.1.trans fc.1,bounds.2.trans fc.2.1⟩ (fun ψ => (formedOpen ψ).type) prior previous
  have stored : evalS m.M φ (term ns id ml.shifted) = evalS m.M φ T := read φ
  rw [translatedShift b n id check.shift] at stored
  have strip : (T.stripPis xs.length).isSome = true := by
    rw [show T.stripPis _ = _ from raw]; rfl
  have inType : f ∈ˢ piTele (evalTele m.M φ ConLeche.σ₀ xs.length ConLeche.ρ₀ T)
      (fun vals => eval m.M φ ConLeche.σ₀ (pushList vals ConLeche.ρ₀) (piBody xs.length T)) := by
    rw [← eval_piTele _ _ strip]
    change f ∈ˢ evalS m.M φ T
    rw [← stored]
    exact former
  have fit := fitsS_of_spineOk inType spine nonPoint (by simp [argumentValues,xs]; rfl)
  have bound : CloseOk ConLeche.closeTelescope 0 vars (.sort (level ns ml.result)) := by
    apply closeOk_closeTelescope_of_scoped _ (ConLeche.ScB.sort _ _)
    intro j a hit
    have shape := opening.domainFramesShared m g emptyWorld (formedOpen φ).scope (formedOpen φ).frame prior j a hit
    exact ⟨shape.1,shape.2.1⟩
  have length : vars.length = xs.length := opening.binderCount _ _
  have edit : HEq (evalTele m.M φ ConLeche.σ₀ xs.length ConLeche.ρ₀ T)
      (evalTele m.M φ ConLeche.σ₀ vars.length ConLeche.ρ₀ T) := by rw [length]
  have sem := evalTele_closeTelescope (M := m.M) (φ := φ) (σ := ConLeche.σ₀) ConLeche.ρ₀ vars bound
  have first := (edit.trans (heq_of_eq sem.1)).trans
    (opening.sharedAtFormerShared (M := m.M) (φ := φ) (σ := ConLeche.σ₀) (n := ns) (w := emptyWorld)).symm
  have localFit : FitsS (parameterTele m.M φ ns emptyWorld ConLeche.σ₀ xs) (argumentValues σ xs) := by
    rw [← eq_of_heq first]; exact fit
  exact (opening.sharedLocalsShared m g (formedOpen φ) (previous φ)).members σ (by intro i h; exact h.elim) localFit

/-- The motive of target member `i`, read from any member recursor's fitting
common prefix, sends every major of member `i` to the motive universe. -/
theorem MutualFamily.motiveAtPrefix {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (fixed : withColumns Γ b roles = Γ)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    {n : Names} {E : ConLeche.Env} (m : EnvModel V E) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    (source target : Fin b.members.length)
    (recClosed : Closed (b.numUniverses+b.large.toNat) b.members[source].recursor.type)
    (φ : ConLeche.Name → Nat) (xs ys : List V) (ni : ys.length = (family.memberLayout target).indices.length)
    (fit : FitsS (teleS m.M φ L.prefixVars.length (b.members[source].recursor.translate n b.recFormals).type) xs) :
    let f := m.M (n.constant b.members[target].former.index) ((familyFormals b.numUniverses).map φ)
    let args := xs.take b.numParams ++ ys
    f ∈ˢ evalS m.M φ (b.members[target].former.translate n (familyFormals b.numUniverses)).type →
    SpineOk f args → appList f args ≠ pt →
    ∀ a, a ∈ˢ appList f args →
      appList (xs.getD (b.numParams + target.val) empty) (ys ++ [a]) ∈ˢ (univ (b.motiveUniverse n φ) : V) := by
  intro f args inType sp nonPt major hm
  let ns := declarationNames n b.recFormals
  let ml := family.memberLayout target
  have checked := (family.memberAt target).recursor
  have order : OrderedBinders (L.prefixVars ++ ml.indices) := (orderedOfLocals checked.localOrder).left
  have size : (xs ++ ys).length = (L.prefixVars ++ ml.indices).length := by
    simp [ni,fit.length_eq,ml]
  obtain ⟨σ,place⟩ := placeArguments order (xs ++ ys) size
  have place : argumentValues σ L.prefixVars ++ argumentValues σ ml.indices = xs ++ ys := by
    simpa only [argumentValues,List.map_append] using place
  have pLen : (argumentValues σ L.prefixVars).length = xs.length := by simp [argumentValues,fit.length_eq]
  have head : argumentValues σ L.prefixVars = xs := by
    have x := congrArg (List.take xs.length) place
    rw [List.take_left' pLen,List.take_append_length] at x
    exact x
  have tail : argumentValues σ ml.indices = ys := List.append_cancel_left (head ▸ place)
  have lps : (argumentValues σ L.params).length = b.numParams := by
    simp [argumentValues,family.paramsCount]
  have params : xs.take b.numParams = argumentValues σ L.params := by
    rw [← head,L.prefixVars_eq]
    simp only [argumentValues,List.map_append]
    exact List.take_left' lps
  have mot : xs.getD (b.numParams + target.val) empty = σ ml.motiveDepth :=
    family.motiveValues σ xs head target
  have spineValues : argumentValues σ (L.params ++ ml.indices) = args := by
    change argumentValues σ (L.params ++ ml.indices) = xs.take b.numParams ++ ys
    simp only [argumentValues,List.map_append] at params tail ⊢
    rw [← params,tail]
  have memberValues := family.annotatedMembers fixed closed m ag owners scope fresh noRole target φ σ f inType
    (spineValues.symm ▸ sp) (spineValues.symm ▸ nonPt)
  have motiveIn : ml.motive ∈ L.prefixVars := by
    rw [L.prefixVars_eq]
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_of_getElem? (family.motiveAt target)))
  have atM := family.readPrefix source n (M := m.M) φ σ xs head recClosed fit ml.motive motiveIn
  change σ ml.motiveDepth ∈ˢ eval m.M φ σ ConLeche.ρ₀ (term ns id ml.motiveType) at atM
  have motiveOpened := reopenBinders (fun _ _ _ _ _ => id) checked.motiveShape ns id
  have opened := motiveOpened.applyValues σ ConLeche.ρ₀ (σ ml.motiveDepth) atM (by
    intro d A hit
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp hit
    have realized := memberValues x (List.mem_append_right _ hx)
    have var := order.locals x (List.mem_append_right _ hx)
    rw [var] at eq
    simp only [term,id_eq,ConLeche.Expr.fvar.injEq] at eq
    exact eq.1 ▸ eq.2 ▸ realized)
  have majorType := readApplication (M := m.M) (φ := φ) b n σ b.members[target].former.index
    (L.params ++ ml.indices) (by
    intro a ha
    rcases List.mem_append.mp ha with hp | hi
    · exact order.locals a (List.mem_append_left _ (by rw [L.prefixVars_eq]; exact List.mem_append_left _ hp))
    · exact order.locals a (List.mem_append_right _ hi))
  change eval m.M φ σ ConLeche.ρ₀ (term ns id (apps (recursiveFamily b b.members[target]) (L.params ++ ml.indices))) =
    appList f _ at majorType
  change appList (σ ml.motiveDepth) ((ml.indices.map (term ns id)).map (eval m.M φ σ ConLeche.ρ₀)) ∈ˢ
    piV (eval m.M φ σ ConLeche.ρ₀ (term ns id (apps (recursiveFamily b b.members[target]) (L.params ++ ml.indices))))
      (fun _ => univ ((level ns (if b.large then .param 0 else .zero)).eval φ)) at opened
  have indexOrder : OrderedBinders ml.indices := by
    refine ⟨fun x hx => order.locals x (List.mem_append_right _ hx),?_⟩
    exact (List.pairwise_append.mp (by simpa only [List.map_append] using order.increasing)).2.1
  rw [argumentsEval ns σ _ _ indexOrder,tail,majorType,spineValues] at opened
  rw [mot,appList_append]
  have res := app_mem_piV opened hm
  cases flag : b.large <;> simpa [Block.motiveUniverse,flag,term,level,ConLeche.Level.eval] using res

end VLean.Core.Families
