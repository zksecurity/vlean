import Proof.Families.StoredEquation

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

theorem Equation.arguments {ann Γ b member roles} {o : FormerOpening ann Γ b member}
    {r : RecursorOpening o} {j} (eq : Equation r roles j) (h : r.Checked roles) (family : PlainMember roles ann Γ b member)
    (fc : Closed b.numUniverses member.former.type) (cc : ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (n : Names) {E : ConLeche.Env} (m : EnvModel V E)
    (old : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    (staged : let G := withTypes Γ b roles b.formers; CoreSoundness.Agreements G.1 G.2 n E)
    (φ : ConLeche.Name → Nat) (xs fs : List V)
    (prefixFit : FitsS (teleS m.M φ r.pre.length (member.recursor.translate n b.recFormals).type) xs)
    (ctorFit : FitsS (teleS m.M φ (b.numParams+member.ctors[j].numFields)
      (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type) (xs.take b.numParams ++ fs)) :
    let ns := declarationNames n b.recFormals
    ∃ raw : Nat → V, argumentValues raw r.pre = xs ∧ argumentValues raw eq.fields = fs ∧
      xs.take b.numParams = argumentValues raw o.params ∧
      xs.getD b.numParams empty = raw r.motiveDepth ∧ xs.getD (b.numParams+1+j) empty = raw eq.depth ∧
      BinderMembers (M := m.M) (φ := φ) raw ConLeche.ρ₀ ((r.pre ++ eq.fields).map (term ns id)) := by
  intro ns
  let c := member.ctors[j]
  let T := (c.toConstant.translate n (familyFormals b.numUniverses)).type
  let ΓF := withTypes Γ b roles b.formers
  have order := (orderedOfLocals h.order).left
  have plen := prefixFit.length_eq
  have takeLen : (xs.take b.numParams).length = b.numParams := by
    rw [List.length_take,plen,← o.count]; simp [RecursorOpening.pre]
  have len := ctorFit.length_eq
  rw [List.length_append,takeLen] at len
  have flen : fs.length = eq.fields.length := by rw [eq.count]; exact Nat.add_left_cancel len
  obtain ⟨raw,both⟩ := placeArguments (order.join eq.order) (xs ++ fs) (by simp [plen,flen])
  simp only [argumentValues,List.map_append] at both
  change argumentValues raw r.pre ++ argumentValues raw eq.fields = _ at both
  have valP : argumentValues raw r.pre = xs := by
    have eq := congrArg (List.take xs.length) both
    simpa only [List.take_left' (show (argumentValues raw r.pre).length = xs.length by simp [argumentValues,plen]),
      List.take_left] using eq
  have valF : argumentValues raw eq.fields = fs := by rw [valP] at both; exact List.append_cancel_left both
  have prefixList : xs = argumentValues raw o.params ++ raw r.motiveDepth :: argumentValues raw r.minors := by
    simpa [argumentValues,RecursorOpening.pre,RecursorOpening.motive,localDepth] using valP.symm
  have psize : (argumentValues raw o.params).length = b.numParams := by simp [argumentValues,o.count]
  have pv : xs.take b.numParams = argumentValues raw o.params := by rw [prefixList,List.take_left' psize]
  have motiveVal : xs.getD b.numParams empty = raw r.motiveDepth := by simp [prefixList,List.getD_eq_getElem?_getD,psize]
  have minVal : xs.getD (b.numParams + 1 + j) empty = raw eq.depth := by
    rw [prefixList,List.getD_eq_getElem?_getD,List.getElem?_append_right (by rw [psize]; omega),psize,
      show b.numParams+1+j.val-b.numParams = j.val+1 by omega,List.getElem?_cons_succ]
    simp only [argumentValues,List.getElem?_map,eq.minor,Option.map_some,Option.getD_some,localDepth]
  have frm := formedShift (cc c (List.getElem_mem ..)) eq.formed eq.shift n m staged φ
  have locs := o.opened.sharedLocals m (agreementsAtFormals (Γ := Γ) old b.recFormals)
    (formedShift fc family.formed o.shift n m old φ)
  have size := eq.opening.rawMembers m (agreementsAtFormals (Γ := ΓF) staged b.recFormals)
    frm (by simpa using locs) raw (fun _ z => False.elim z)
  have args : argumentValues raw (o.params ++ eq.fields) = xs.take b.numParams ++ fs := by
    simp only [argumentValues,List.map_append]
    change argumentValues raw o.params ++ argumentValues raw eq.fields = _
    rw [pv,valF]
  have tv : term ns emptyWorld.index eq.shifted = T := translatedShift b n _ eq.shift
  have annotations := size (by
    change FitsS (evalTele _ _ _ _ _ (term ns emptyWorld.index eq.shifted)) (argumentValues raw _)
    rw [tv,List.length_append,o.count,eq.count,args]; exact ctorFit)

  refine ⟨raw,valP,valF,pv,motiveVal,minVal,?_⟩
  intro k B mem
  obtain ⟨x,hx,var⟩ := List.mem_map.mp mem
  have typ := (List.mem_append.mp hx).elim (h.readPrefix n raw xs valP rc prefixFit x)
    (fun hx => annotations x (List.mem_append_right _ hx))
  rw [(order.join eq.order).locals _ hx] at var
  change ConLeche.Expr.fvar (localDepth x) _ = .fvar k B at var
  obtain ⟨rfl,rfl⟩ := ConLeche.Expr.fvar.inj var
  exact typ

/-- At fitting recursor and constructor arguments, the minor at the
constructor's ordinal returns the motive applied to that constructor. -/
theorem RecursorOpening.Checked.branch {ann Γ b member roles} {o : FormerOpening ann Γ b member}
    {r : RecursorOpening o} (h : r.Checked roles) (family : PlainMember roles ann Γ b member)
    (fc : Closed b.numUniverses member.former.type) (cc : ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (n : Names) {E : ConLeche.Env} (m : EnvModel V E)
    (old : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    (staged : let G := withTypes Γ b roles b.formers; CoreSoundness.Agreements G.1 G.2 n E)
    (φ : ConLeche.Name → Nat) (xs fs : List V) (j : Fin member.ctors.length)
    (prefixFit : FitsS (teleS m.M φ r.pre.length (member.recursor.translate n b.recFormals).type) xs)
    (ctorFit : FitsS (teleS m.M φ (b.numParams+member.ctors[j].numFields)
      (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type) (xs.take b.numParams ++ fs)) :
    appList (xs.getD (b.numParams + 1 + j) empty) fs ∈ˢ app (xs.getD b.numParams empty)
      (appList (m.M (n.constant member.ctors[j].index) ((familyFormals b.numUniverses).map φ))
        (xs.take b.numParams ++ fs)) := by
  let ns := declarationNames n b.recFormals
  obtain ⟨eq⟩ := h.equation j
  obtain ⟨raw,vp,vf,pv,mot,mn,types⟩ := eq.arguments h family fc cc rc n m old staged φ xs fs prefixFit ctorFit
  have hit := List.mem_map_of_mem (f := term ns id) (List.mem_append_left eq.fields eq.inPrefix)
  have mr := types eq.depth (term ns id eq.minorType) hit
  have piRead := reopenBinders (fun _ _ _ _ _ => id) eq.minorClose ns id
  have taken := piRead.applyValues raw ConLeche.ρ₀ (raw eq.depth) mr (fun d A mem =>
    types d A (List.map_append ▸ List.mem_append_right _ mem))
  have fields := orderedOfLocals eq.order
  rw [argumentsEval ns raw _ _ fields,vf] at taken
  have target := readApplication (M := m.M) (φ := φ) b n raw member.ctors[j].index (o.params ++ eq.fields) (by
    intro x hx; rcases List.mem_append.mp hx with hp | hf
    · exact (orderedOfLocals h.order).left.locals x (List.mem_append_left _ hp)
    · exact fields.locals x hf)
  change appList (raw eq.depth) fs ∈ˢ app (raw r.motiveDepth) (eval _ _ _ _ (term ns id _)) at taken
  rw [target] at taken
  rw [mn,mot,pv]
  simpa only [← vf,argumentValues,List.map_append] using taken

end VLean.Core.Families
