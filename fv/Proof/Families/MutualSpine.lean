import Proof.Families.MutualMotive
import Proof.Families.RecursiveSpine

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower
variable {V : Type _} [ConLeche.SetTheory V]

/-- Fitting any member recursor's common prefix fits the parameters of
every constructor of every member. The constructor opening shares the
parameter binders introduced by the first former. -/
theorem MutualFamily.constructorParameterFit {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (fc : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    (source i : Fin b.members.length) (j : Fin b.members[i].ctors.length)
    (cc : Closed b.numUniverses b.members[i].ctors[j].type)
    (rc : Closed (b.numUniverses+b.large.toNat) b.members[source].recursor.type)
    (n : Names) {E : ConLeche.Env} (m : EnvModel V E)
    (old : Agreements Γ.1 Γ.2 n E)
    (formers : let G := withTypes Γ b roles b.formers; Agreements G.1 G.2 n E)
    (φ : ConLeche.Name → Nat) (xs : List V)
    (pre : FitsS (teleS m.M φ L.prefixVars.length (b.members[source].recursor.translate n b.recFormals).type) xs) :
    FitsS (teleS m.M φ b.numParams (b.members[i].ctors[j].translate n (familyFormals b.numUniverses)).type)
      (xs.take b.numParams) := by
  let G := withTypes Γ b roles b.formers
  have cert := family.constructorAt i j
  have opening := cert.opening
  have order : OrderedBinders L.prefixVars := (orderedOfLocals (family.memberAt source).recursor.localOrder).left.left
  obtain ⟨raw,placed⟩ := placeArguments order xs pre.length_eq
  have h := family.readPrefix source n φ raw xs placed rc pre
  have prefixList : xs = argumentValues raw L.params ++ argumentValues raw (L.motives ++ L.minors) := by
    simpa only [L.prefixVars_eq,argumentValues,List.map_append] using placed.symm
  have len : (argumentValues raw L.params).length = b.numParams := by simp [argumentValues,family.paramsCount]
  have args : xs.take b.numParams = argumentValues raw L.params := by rw [prefixList,List.take_left' len]
  let first : Fin b.members.length := ⟨0,by have := family.several; omega⟩
  have former := (family.memberAt first).former
  have opened : Opens ann G false 0 (family.memberLayout first).shifted
      (L.params ++ (family.memberLayout first).indices)
      ((family.memberLayout first).paramDomains ++ (family.memberLayout first).indexDomains)
      (family.memberLayout first).terminal := by simpa [first] using former.telescope
  have frm := formedShift cc cert.formed opening.shift n m formers φ
  have locs := (opened.sharedLocals m (agreementsAtFormals (Γ := G) formers b.recFormals)
    (formedShift (fc _ (List.getElem_mem first.isLt)) (family.formed _ (List.getElem_mem first.isLt))
      former.shift n m old φ)).take L.params.length
  rw [List.take_append_length] at locs
  have sem := sharedTele opening.telescope m (agreementsAtFormals (Γ := G) formers b.recFormals) frm locs
  rw [translatedShift b n emptyWorld.index opening.shift] at sem
  have works := locs.fitArguments raw (fun _ z => False.elim z) (fun x hx =>
    h x (by rw [L.prefixVars_eq]; exact List.mem_append_left _ hx))
  rw [args,← family.paramsCount]
  exact sem.fitsS_iff.mpr works

/-- The converse of the index split for member `i`. A fitting prefix of its
own recursor and an instance of its former place values in every index
binder of that recursor's type. -/
theorem MutualFamily.indexArguments {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (fixed : withColumns Γ b roles = Γ)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    {n : Names} {E : ConLeche.Env} (m : EnvModel V E) (ag : Agreements Γ.1 Γ.2 n E)
    (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    (i : Fin b.members.length)
    (φ : ConLeche.Name → Nat) (xs ys : List V) (ni : ys.length = (family.memberLayout i).indices.length)
    (recClosed : Closed (b.numUniverses+b.large.toNat) b.members[i].recursor.type)
    (fit : FitsS (teleS m.M φ L.prefixVars.length (b.members[i].recursor.translate n b.recFormals).type) xs) :
    let f := m.M (n.constant b.members[i].former.index) ((familyFormals b.numUniverses).map φ)
    let args := xs.take b.numParams ++ ys
    f ∈ˢ evalS m.M φ (b.members[i].former.translate n (familyFormals b.numUniverses)).type →
    SpineOk f args → appList f args ≠ pt →
    FitsS (teleS m.M φ (L.prefixVars.length + (family.memberLayout i).indices.length)
      (b.members[i].recursor.translate n b.recFormals).type) (xs ++ ys) := by
  intro f args inType sp nonPt
  let ns := declarationNames n b.recFormals
  let T := (b.members[i].recursor.translate n b.recFormals).type
  let ml := family.memberLayout i
  let major := Expr.fvar ml.majorDepth (apps (recursiveFamily b b.members[i]) (L.params ++ ml.indices))
  have checked := (family.memberAt i).recursor
  have order : OrderedBinders (L.prefixVars ++ ml.indices) := (orderedOfLocals checked.localOrder).left
  have size : (xs ++ ys).length = (L.prefixVars ++ ml.indices).length := by simp [ni,fit.length_eq,ml]
  obtain ⟨σ,place⟩ := placeArguments order (xs ++ ys) size
  have together : argumentValues σ L.prefixVars ++ argumentValues σ ml.indices = xs ++ ys := by
    simpa only [argumentValues,List.map_append] using place
  have pLen : (argumentValues σ L.prefixVars).length = xs.length := by simp [argumentValues,fit.length_eq]
  have head : argumentValues σ L.prefixVars = xs := by
    have x := congrArg (List.take xs.length) together
    rw [List.take_left' pLen,List.take_append_length] at x
    exact x
  have tail : argumentValues σ ml.indices = ys := List.append_cancel_left (head ▸ together)
  have lps : (argumentValues σ L.params).length = b.numParams := by simp [argumentValues,family.paramsCount]
  have params : xs.take b.numParams = argumentValues σ L.params := by
    rw [← head,L.prefixVars_eq]
    simp only [argumentValues,List.map_append]
    exact List.take_left' lps
  have values : argumentValues σ (L.params ++ ml.indices) = args := by
    change argumentValues σ (L.params ++ ml.indices) = xs.take b.numParams ++ ys
    simp only [argumentValues,List.map_append] at params tail ⊢
    rw [← params,tail]
  have members := family.annotatedMembers fixed closed m ag owners scope fresh noRole i φ σ f inType
    (values.symm ▸ sp) (values.symm ▸ nonPt)
  have prefixMembers := family.readPrefix i n (M := m.M) φ σ xs head recClosed fit
  have typeRead := reopenBinders (fun _ _ _ _ _ => id) checked.typeShape ns id
  change OpensAs (((L.prefixVars ++ ml.indices) ++ [major]).map (term ns id)) T _ at typeRead
  rw [List.map_append] at typeRead
  obtain ⟨_,both⟩ := typeRead.first
  have hf := both.fitsValues (M := m.M) (φ := φ) σ ConLeche.ρ₀ (by
    intro k A hit
    obtain ⟨a,mem,eq⟩ := List.mem_map.mp hit
    have av := order.locals a mem
    rw [av] at eq
    obtain ⟨rfl,rfl⟩ := ConLeche.Expr.fvar.inj eq
    exact (List.mem_append.mp mem).elim (prefixMembers a) (fun hi => members a (List.mem_append_right _ hi)))
  have noVar : T.hasFvar = false := translatedNoFvar ns recClosed.1
  rw [argumentsEval ns σ _ _ order,place,List.length_map,List.length_append,
    evalTele_fvar_irrel σ ConLeche.σ₀ _ _ noVar] at hf
  exact hf

end VLean.Core.Families
