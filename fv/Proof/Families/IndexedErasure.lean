import Proof.Families.IndexedBranch

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Model.Rules ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- At a fitting constructor spine, an argument with a Prop-valued raw
domain is the proof point. The carried annotation may differ from the
raw domain, and the shared parameters need not be propositions. -/
theorem OpensWith.rawArgumentIsProof {ann Γ p t z vars ds} (op : Opens ann Γ true p t vars ds z)
    {E : ConLeche.Env} (m : EnvModel V E) {n : Names} (ag : Agreements Γ.1 Γ.2 n E)
    {φ : ConLeche.Name → Nat} {w : World} {σ : Nat → V} (formed : FormedAt m.M φ n w σ t)
    (shared : SharedLocals m.M φ n w σ (vars.take p))
    {as : List V} (fit : FitsS (evalTele m.M φ σ vars.length ConLeche.ρ₀ (term n w.index t)) as)
    {k : Nat} {A : Expr} {l : Level} (domain : ds[k]? = some A) (sort : HasSort Γ A l)
    (zero : l.isZero = true) : as[k]? = some (pt : V) := by
  induction op generalizing w σ as k with
  | nil => simp at domain
  | @pi t a X B body z d p xs ds head strip cv typed fresh scope _ inst tail ih =>
    obtain rfl | ⟨bad,_⟩ := head
    · obtain ⟨v,vs,rfl⟩ : ∃ v vs, as = v :: vs := by
        cases as with
        | nil => cases fit.length_eq
        | cons v vs => exact ⟨v,vs,rfl⟩
      cases k with
      | zero =>
        have same := Option.some.inj domain
        subst A
        have fd := formed.domain
        have mem := (sort.denotation m ag ⟨w.available,w.index,w.depth,w.below,w.ordered⟩ φ σ fd.scope fd.frame fd.leaves).2
        rw [zeroLevel n φ l zero] at mem
        exact congrArg some (mem_univ_zero mem fit.1)
      | succ k =>
        have annotation : FormedAt m.M φ n w σ X := by
          cases p with
          | zero => exact formed.domain.stripped m ag (strip rfl) cv typed
          | succ _ => exact shared.1
        obtain ⟨eq,next⟩ := formed.openBody m ag annotation cv fresh.2 scope.2.2.1 inst
        have hv : v ∈ˢ eval m.M φ σ ConLeche.ρ₀ (term n w.index X) := eq ▸ fit.1
        have later : SharedLocals m.M φ n (w.bind d) (setF σ w.depth v) (xs.take (p-1)) := by
          cases p with
          | zero => trivial
          | succ _ => exact shared.2 _ hv
        have tel := teleOpened (M := m.M) (φ := φ) (σ := σ) inst formed.scope.2 annotation.scope
          (Nat.max_le.mp fresh.2).2 scope.2.2.1 v xs.length
          (Frame.binder (Or.inr rfl) formed.frame).2.1.fvarsBelow (tail.rawSpine n (w.bind d).index)
        simpa only [List.getElem?_cons_succ] using
          (ih (as := vs) (k := k) (next _ hv) later (tel.symm ▸ fit.2) domain)
    · contradiction

theorem IndexedFrame.propElimination {roles ann Γ b member} (o : IndexedFrame roles ann Γ b member)
    (n : Names) (φ : ConLeche.Name → Nat) (wide : b.motiveUniverse n φ ≠ 0)
    (prop : (preparedLevel b n o.result).eval φ = 0) :
    member.ctors.length ≤ 1 ∧ ∀ j : Fin member.ctors.length, o.erasure[j.val]? = some true := by
  let ns := declarationNames n b.recFormals
  let ψ := restrictLv (familyFormals b.numUniverses) φ
  have eq : (level ns o.blockLevel).eval ψ = 0 :=
    (o.former.sameLevel.eval ns ψ).symm.trans ((formalLevel_eval _ _ _).symm.trans prop)
  have nonpos : positive o.blockLevel = false := by
    cases hp : positive o.blockLevel with
    | false => rfl
    | true =>
      rw [readLevel] at eq
      have := positiveValue (fun i => ψ (ns.levelParam i)) o.blockLevel hp
      omega
  have large : b.large = true := by
    cases e : b.large <;> simp_all [Block.motiveUniverse]
  have flags := o.eliminates.large.symm.trans large
  rw [nonpos,Bool.false_or] at flags
  cases hc : member.ctors with
  | nil => simp
  | cons c cs =>
    simp only [hc,List.isEmpty_cons,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at flags
    obtain ⟨len,allProof⟩ := flags
    refine ⟨Nat.le_of_eq len,?_⟩
    intro j
    obtain ⟨_,flag,_,hit,_⟩ := o.constructors ⟨j.val, hc.symm ▸ j.isLt⟩
    have truth := List.all_eq_true.mp allProof flag (List.mem_of_getElem? hit)
    exact truth ▸ hit

theorem OpensWith.domainCount {ann Γ r p t xs ds z} (op : Opens ann Γ r p t xs ds z) :
    ds.length = xs.length := by
  induction op <;> simp_all

/-- Two fitting field lists of an erasable constructor coincide when their
result indices coincide. Each informative field is read from an index
position. Every other field is a proof. -/
theorem IndexedFrame.erasedFields {roles ann Γ b member} (o : IndexedFrame roles ann Γ b member)
    (family : IndexedMember roles ann Γ b member)
    (openFormer : Opens ann Γ false 0 o.shifted (o.params ++ o.indices) (o.paramDomains ++ o.indexDomains) o.terminal)
    (j : Fin member.ctors.length) (erased : o.erasure[j.val]? = some true)
    (fc : Closed b.numUniverses member.former.type) (cc : Closed b.numUniverses member.ctors[j].type)
    (n : Names) {E : ConLeche.Env} (m : EnvModel V E)
    (old : Agreements Γ.1 Γ.2 n E)
    (staged : let G := withTypes Γ b roles b.formers; Agreements G.1 G.2 n E)
    (φ : ConLeche.Name → Nat) (ps fs gs is : List V) (plen : ps.length = b.numParams)
    (fitF : FitsS (teleS m.M φ (b.numParams+member.ctors[j].numFields)
      (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type) (ps ++ fs))
    (fitG : FitsS (teleS m.M φ (b.numParams+member.ctors[j].numFields)
      (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type) (ps ++ gs))
    {ds rawIndices : List ConLeche.Expr}
    (stored : (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type.stripPis
      (b.numParams+member.ctors[j].numFields) = some (ds,
      ConLeche.Expr.mkAppN (.const (n.constant member.former.index) ((familyFormals b.numUniverses).map .param))
        (ConLeche.structPsAt member.ctors[j].numFields b.numParams ++ rawIndices)))
    (readF : ∀ σ, rawIndices.map (eval m.M φ σ (pushList (ps ++ fs) ConLeche.ρ₀)) = is)
    (readG : ∀ σ, rawIndices.map (eval m.M φ σ (pushList (ps ++ gs) ConLeche.ρ₀)) = is) :
    fs = gs := by
  let ns := declarationNames n b.recFormals
  let G := withTypes Γ b roles b.formers
  obtain ⟨minor,flag,_,atFlag,cert⟩ := o.constructors j
  have same := Option.some.inj (atFlag.symm.trans erased)
  subst flag
  obtain ⟨shifted,fields,pds,domains,indices,_,_,sorts,opening,sortCheck,_,_⟩ := cert.shape
  let vars := o.params ++ fields
  have nF := fitF.length_eq
  have nG := fitG.length_eq
  simp only [List.length_append,plen] at nF nG
  have fLen : fs.length = fields.length := by rw [opening.fieldCount]; exact Nat.add_left_cancel nF
  have gLen : gs.length = fields.length := by rw [opening.fieldCount]; exact Nat.add_left_cancel nG
  have preOrder : OrderedBinders o.prefixVars := (orderedOfLocals o.recursor.localOrder).left.left
  have sub : List.Sublist vars (o.prefixVars ++ fields) :=
    (List.sublist_append_left o.params (o.motive :: o.minors)).append (List.Sublist.refl fields)
  have joined := preOrder.join opening.fieldOrder
  have order : OrderedBinders vars := ⟨fun x hx => joined.locals x (sub.subset hx),
    List.Pairwise.sublist (sub.map localDepth) joined.increasing⟩
  obtain ⟨σF,placeF⟩ := placeArguments order (ps ++ fs) (by simp [vars,plen,o.former.paramCount,fLen])
  obtain ⟨σG,placeG⟩ := placeArguments order (ps ++ gs) (by simp [vars,plen,o.former.paramCount,gLen])
  have fromStored := cert.resultValues opening n order (φ := φ) (M := m.M)
  have eqF := fromStored σF (by simpa only [o.former.paramCount] using stored)
  have eqG := fromStored σG (by simpa only [o.former.paramCount] using stored)
  rw [placeF,readF σF] at eqF
  rw [placeG,readG σG] at eqG
  have fm := formedShift cc cert.formed opening.shift n m staged φ
  have locs := (openFormer.sharedLocals m (agreementsAtFormals (Γ := Γ) old b.recFormals)
    (formedShift fc family.formed o.former.shift n m old φ)).take o.params.length
  rw [List.take_append_length] at locs
  have localBinders := show SharedLocals m.M φ ns emptyWorld ConLeche.σ₀ (vars.take o.params.length) by
    simpa only [vars,List.take_append_length] using locs
  have propRead {as : List V} := opening.telescope.rawArgumentIsProof m (as := as)
    (agreementsAtFormals (Γ := G) staged b.recFormals) fm localBinders
  have T := translatedShift b n emptyWorld.index opening.shift
  have fittingF : FitsS (evalTele m.M φ ConLeche.σ₀ vars.length ConLeche.ρ₀
      (term ns emptyWorld.index shifted)) (ps ++ fs) := by
    rw [T,show vars.length = b.numParams+member.ctors[j].numFields by simp [vars,o.former.paramCount,opening.fieldCount]]
    exact fitF
  have fittingG : FitsS (evalTele m.M φ ConLeche.σ₀ vars.length ConLeche.ρ₀
      (term ns emptyWorld.index shifted)) (ps ++ gs) := by
    rw [T,show vars.length = b.numParams+member.ctors[j].numFields by simp [vars,o.former.paramCount,opening.fieldCount]]
    exact fitG
  have dlen : domains.length = fields.length := by
    have := opening.telescope.domainCount
    rw [List.length_append,List.length_append,opening.paramCount] at this
    exact Nat.add_left_cancel this
  apply List.ext_getElem (fLen.trans gLen.symm)
  intro k fk gk
  have kf : k < fields.length := fLen ▸ fk
  have kd : k < domains.length := dlen.symm ▸ kf
  have ks : k < sorts.length := sortCheck.count ▸ kd
  let x := fields[k]
  have xv := order.locals x (List.mem_append_right _ (List.getElem_mem kf))
  have s := sortCheck.visible.mp rfl k x sorts[k] (List.getElem?_eq_getElem kf) (List.getElem?_eq_getElem ks)
  rcases s with zero | present
  · have a := (sortCheck.formed k _ _ (List.getElem?_eq_getElem kd) (List.getElem?_eq_getElem ks)).1
    have rawDom : (pds ++ domains)[b.numParams+k]? = some domains[k] := by
      rw [List.getElem?_append_right (by rw [opening.paramCount,o.former.paramCount]; omega),
        opening.paramCount,o.former.paramCount,Nat.add_sub_cancel_left,List.getElem?_eq_getElem kd]
    have vf := propRead fittingF rawDom a zero
    have vg := propRead fittingG rawDom a zero
    rw [List.getElem?_append_right (by omega),plen,Nat.add_sub_cancel_left,List.getElem?_eq_getElem fk] at vf
    rw [List.getElem?_append_right (by omega),plen,Nat.add_sub_cancel_left,List.getElem?_eq_getElem gk] at vg
    exact Option.some.inj (vf.trans vg.symm)
  · obtain ⟨i,hi⟩ := List.getElem?_of_mem present
    have check := congrArg (fun as : List V => as[i]?) (eqF.trans eqG.symm)
    simp only [List.getElem?_map,hi,Option.map_some] at check
    have eq : σF (localDepth x) = σG (localDepth x) := by
      have h := Option.some.inj check
      rw [xv] at h
      exact h
    have readAt (σ : Nat → V) (ys : List V) (h : argumentValues σ vars = ps ++ ys) (ky : k < ys.length) :
        σ (localDepth x) = ys[k] := by
      have hv := congrArg (fun as : List V => as[b.numParams+k]?) h
      simp only [argumentValues,vars,List.getElem?_map,
        List.getElem?_append_right (show o.params.length ≤ b.numParams+k by rw [o.former.paramCount]; omega),
        o.former.paramCount,Nat.add_sub_cancel_left,List.getElem?_eq_getElem kf,Option.map_some,
        List.getElem?_append_right (show ps.length ≤ b.numParams+k by omega),plen,List.getElem?_eq_getElem ky] at hv
      exact Option.some.inj hv
    exact (readAt σF fs placeF fk).symm.trans (eq.trans (readAt σG gs placeG gk))

end VLean.Core.Families
