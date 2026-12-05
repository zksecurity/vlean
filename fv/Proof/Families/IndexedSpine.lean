import Proof.Families.IndexedSplit

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

theorem SharedLocals.fitArguments {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat}
    {n : Names} {w : World} {σ : Nat → V} {xs : List Expr} (locals : SharedLocals M φ n w σ xs)
    (raw : Nat → V) (same : ∀ i, w.available i → σ (w.index i) = raw i)
    (values : ∀ x ∈ xs, raw (localDepth x) ∈ˢ eval M φ raw ConLeche.ρ₀ (term n id (localDomain x))) :
    FitsS (parameterTele M φ n w σ xs) (argumentValues raw xs) := by
  induction xs generalizing w σ with
  | nil => trivial
  | cons x xs ih =>
    cases x <;> try contradiction
    case fvar d A =>
      have atHead := values (.fvar d A) List.mem_cons_self
      have hv : raw d ∈ˢ eval M φ σ ConLeche.ρ₀ (term n w.index A) := by
        rw [readAtWorld w n raw σ same A locals.1.scope ConLeche.ρ₀]; exact atHead
      refine ⟨hv,ih (locals.2 _ hv) ?_ (fun x mem => values x (List.mem_cons_of_mem _ mem))⟩
      intro i hi
      rcases hi with ⟨old,lt⟩ | rfl
      · simp [World.bind,extend,Nat.ne_of_lt lt,setF,Nat.ne_of_lt (w.below i old),same i old]
      · simp [World.bind,extend,setF,localDepth]

/-- Fitting the recursor prefix fits the parameters of every constructor,
even if the remaining index telescope is empty. The raw constructor
opening shares the exact parameter binders carried by the recursor. -/
theorem IndexedFrame.constructorParameterFit {roles ann Γ b member} (o : IndexedFrame roles ann Γ b member)
    (family : IndexedMember roles ann Γ b member)
    (openFormer : Opens ann Γ false 0 o.shifted (o.params ++ o.indices) (o.paramDomains ++ o.indexDomains) o.terminal)
    (fc : Closed b.numUniverses member.former.type) (j : Fin member.ctors.length)
    (cc : Closed b.numUniverses member.ctors[j].type) (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (n : Names) {E : ConLeche.Env} (m : EnvModel V E)
    (old : Agreements Γ.1 Γ.2 n E)
    (formers : let G := withTypes Γ b roles b.formers; Agreements G.1 G.2 n E)
    (φ : ConLeche.Name → Nat) (xs : List V)
    (pre : FitsS (teleS m.M φ o.prefixVars.length (member.recursor.translate n b.recFormals).type) xs) :
    FitsS (teleS m.M φ b.numParams (member.ctors[j].translate n (familyFormals b.numUniverses)).type)
      (xs.take b.numParams) := by
  let ns := declarationNames n b.recFormals
  let G := withTypes Γ b roles b.formers
  obtain ⟨minor,flag,_,_,cert⟩ := o.constructors j
  obtain ⟨_,fields,_,_,_,_,_,_,opening,_,_,_⟩ := cert.shape
  have order : OrderedBinders o.prefixVars := (orderedOfLocals o.recursor.localOrder).left.left
  obtain ⟨raw,placed⟩ := placeArguments order xs pre.length_eq
  have h := o.readPrefix n φ raw xs placed rc pre
  have prefixList : xs = argumentValues raw o.params ++ argumentValues raw (o.motive :: o.minors) := by
    simpa only [IndexedFrame.prefixVars,argumentValues,List.map_append] using placed.symm
  have len : (argumentValues raw o.params).length = b.numParams := by simp [argumentValues,o.former.paramCount]
  have args : xs.take b.numParams = argumentValues raw o.params := by rw [prefixList,List.take_left' len]
  have frm := formedShift cc cert.formed opening.shift n m formers φ
  have locs := (openFormer.sharedLocals m (agreementsAtFormals (Γ := Γ) old b.recFormals)
    (formedShift fc family.formed o.former.shift n m old φ)).take o.params.length
  rw [List.take_append_length] at locs
  have sem := sharedTele opening.telescope m (agreementsAtFormals (Γ := G) formers b.recFormals) frm locs
  rw [translatedShift b n emptyWorld.index opening.shift] at sem
  have works := locs.fitArguments raw (fun _ z => False.elim z) (fun x hx =>
    h x (List.mem_append_left _ hx))
  rw [args,← o.former.paramCount]
  exact sem.fitsS_iff.mpr works

/-- The converse of the index split. A fitting prefix and an instance
of the former place values in every index binder of the recursor type. -/
theorem IndexedFrame.indexArguments {roles ann Γ b member} (o : IndexedFrame roles ann Γ b member)
    (family : IndexedMember roles ann Γ b member)
    (opening : Opens ann Γ false 0 o.shifted (o.params ++ o.indices) (o.paramDomains ++ o.indexDomains) o.terminal)
    (ending : Reduces Γ o.terminal (.sort o.result)) (closed : Closed b.numUniverses member.former.type)
    (n : Names) {E : ConLeche.Env} (m : EnvModel V E) (ag : Agreements Γ.1 Γ.2 n E)
    (φ : ConLeche.Name → Nat) (xs ys : List V) (ni : ys.length = o.indices.length)
    (recClosed : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (fit : FitsS (teleS m.M φ o.prefixVars.length (member.recursor.translate n b.recFormals).type) xs) :
    let f := m.M (n.constant member.former.index) ((familyFormals b.numUniverses).map φ)
    let args := xs.take b.numParams ++ ys
    f ∈ˢ evalS m.M φ (member.former.translate n (familyFormals b.numUniverses)).type →
    SpineOk f args → appList f args ≠ pt →
    FitsS (teleS m.M φ (o.prefixVars.length + o.indices.length) (member.recursor.translate n b.recFormals).type)
      (xs ++ ys) := by
  intro f args inType sp nonPt
  let ns := declarationNames n b.recFormals
  let T := (member.recursor.translate n b.recFormals).type
  have order : OrderedBinders (o.prefixVars ++ o.indices) := (orderedOfLocals o.recursor.localOrder).left
  have size : (xs ++ ys).length = (o.prefixVars ++ o.indices).length := by simp [ni,fit.length_eq]
  obtain ⟨σ,place⟩ := placeArguments order (xs ++ ys) size
  have together : argumentValues σ o.prefixVars ++ argumentValues σ o.indices = xs ++ ys := by
    simpa only [argumentValues,List.map_append] using place
  have pLen : (argumentValues σ o.prefixVars).length = xs.length := by simp [argumentValues,fit.length_eq]
  have head : argumentValues σ o.prefixVars = xs := by
    have x := congrArg (List.take xs.length) together
    rw [List.take_left' pLen,List.take_append_length] at x
    exact x
  have tail : argumentValues σ o.indices = ys := List.append_cancel_left (head ▸ together)
  have split : xs = argumentValues σ o.params ++ argumentValues σ (o.motive :: o.minors) := by
    simpa only [IndexedFrame.prefixVars,argumentValues,List.map_append] using head.symm
  have lps : (argumentValues σ o.params).length = b.numParams := by simp [argumentValues,o.former.paramCount]
  have params : xs.take b.numParams = argumentValues σ o.params := by rw [split,List.take_left' lps]
  have values : argumentValues σ (o.params ++ o.indices) = args := by
    change argumentValues σ (o.params ++ o.indices) = xs.take b.numParams ++ ys
    simp only [argumentValues,List.map_append] at params tail ⊢
    rw [← params,tail]
  have members := o.annotatedMembers family opening ending closed n m ag φ σ f inType
    (values.symm ▸ sp) (values.symm ▸ nonPt)
  have prefixMembers := o.readPrefix n φ σ xs head recClosed fit
  have typeRead := reopenBinders (fun _ _ _ _ _ => id) o.recursor.typeShape ns id
  change OpensAs (((o.prefixVars ++ o.indices) ++ [o.major]).map (term ns id)) T _ at typeRead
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
