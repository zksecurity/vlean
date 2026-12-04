import Proof.Families.RuleBinders

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.AdmissionSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

structure Equation {ann Γ b member} {o : FormerOpening ann Γ b member} (r : RecursorOpening o)
    (roles : Roles) (j : Fin member.ctors.length) where
  fields : List Expr
  domains : List Expr
  shifted : Expr
  depth : Nat
  minorType : Expr
  formed : ∃ u, HasSort (withTypes Γ b roles b.formers) member.ctors[j].type u
  shift : LInst member.ctors[j].type (universes b.numUniverses b.large.toNat) shifted
  opening : Opens ann (withTypes Γ b roles b.formers) true o.params.length shifted (o.params ++ fields) domains
    (apps (.const member.former.index (universes b.numUniverses b.large.toNat)) o.params)
  count : fields.length = member.ctors[j].numFields
  order : LocalsAfter fields (arrayFvb r.pre)
  minor : r.minors[j.val]? = some (.fvar depth minorType)
  minorClose : ClosePi Abs (.app r.motive (apps (.const member.ctors[j].index
    (universes b.numUniverses b.large.toNat)) (o.params ++ fields))) fields minorType
  rhsClose : CloseLam Abs (apps (.fvar depth minorType) fields) (r.pre ++ fields) member.ctors[j].rhs

theorem RecursorOpening.Checked.equation {ann Γ b member roles} {o : FormerOpening ann Γ b member}
    {r : RecursorOpening o} (h : r.Checked roles) (j : Fin member.ctors.length) : Nonempty (Equation r roles j) := by
  have jm : j.val < r.minors.length := by rw [h.count]; exact j.isLt
  have je : j.val < r.erasure.length := by rw [h.flags]; exact j.isLt
  have row := h.rows j _ _ _ (List.getElem?_eq_getElem j.isLt) (List.getElem?_eq_getElem jm)
    (List.getElem?_eq_getElem je)
  obtain ⟨ct,fs,pds,ds,d,A,_,shift,op,_,nf,ord,_,_,_,_,minor,mc,rc,_⟩ := row.shape
  rw [minor] at rc
  exact ⟨⟨fs,_,ct,d,A,row.formed,shift,op,nf,ord,(List.getElem?_eq_getElem jm).trans (congrArg some minor),mc,rc⟩⟩

theorem Equation.inPrefix {ann Γ b member roles} {o : FormerOpening ann Γ b member}
    {r : RecursorOpening o} {j} (eq : Equation r roles j) : .fvar eq.depth eq.minorType ∈ r.pre :=
  List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_of_getElem? eq.minor))

theorem OpensAs.spineOfMember {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V}
    {φ : ConLeche.Name → Nat} {xs t u} (h : OpensAs xs t u) (σ ρ : Nat → V) (v : V)
    (wt : WellDenoted M φ σ ρ t) (mem : v ∈ˢ eval M φ σ ρ t) (values : BinderMembers (M := M) (φ := φ) σ ρ xs) :
    SpineOk v (xs.map (eval M φ σ ρ)) := by
  induction h generalizing v with
  | nil => trivial
  | @cons xs B u A d _ ih =>
    obtain ⟨_,isTy,body,_⟩ := (WD_forallE M φ σ ρ A B).mp wt
    have inDom := values d A List.mem_cons_self
    refine ⟨appliesTo_of_mem_piV mem isTy inDom,ih _ ?_ ?_ (fun i X h => values i X (List.mem_cons_of_mem _ h))⟩
    · exact (WD_inst0 (M := M) (φ := φ) (σ := σ) (v := .fvar d A) rfl B trivial).mpr (body _ inDom)
    · rw [eval_inst0 (v := .fvar d A) rfl]; exact app_mem_piV mem inDom

theorem translatedNoFvar (n : Names) {e : Expr} (closed : e.fvb = 0) : (term n id e).hasFvar = false := by
  induction e <;> simp_all [term,Expr.fvb,ConLeche.Expr.hasFvar]

/-- Every stored RHS is a well-denoted lambda, at every fitting prefix of
its own binders. This also covers a minor with an empty field domain. -/
theorem Equation.denoted {ann Γ b member roles} {o : FormerOpening ann Γ b member}
    {r : RecursorOpening o} {j} (eq : Equation r roles j) (h : r.Checked roles)
    (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (body : Closed (b.numUniverses+b.large.toNat) member.ctors[j].rhs) (n : Names)
    {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V} (φ : ConLeche.Name → Nat)
    (typed : WellDenoted M φ ConLeche.σ₀ ConLeche.ρ₀ (member.recursor.translate n b.recFormals).type) :
    WellDenoted M φ ConLeche.σ₀ ConLeche.ρ₀ (term (declarationNames n b.recFormals) id member.ctors[j].rhs) := by
  let ns := declarationNames n b.recFormals
  let T := term ns id member.recursor.type
  let pre := r.pre.map (term ns id)
  let fields := eq.fields.map (term ns id)
  let hi := arrayFvb r.pre
  have tf := translatedNoFvar ns rc.1
  have rf := translatedNoFvar ns body.1
  have t0 := ConLeche.Expr.WScoped.of_not_hasFvar (d := 0) tf
  have r0 := ConLeche.Expr.WScoped.of_not_hasFvar (d := 0) rf
  have cl := reopenBinders (fun _ _ _ _ _ => id) h.close ns id
  rw [List.map_append] at cl
  obtain ⟨_,po⟩ := cl.first
  have lm := openRuleBinders eq.rhsClose ns
  rw [List.map_append] at lm
  obtain ⟨_,lp,lf⟩ := lm.splitAt
  have ord : OrderedBinders r.pre := (orderedOfLocals h.order).left
  have bound (x) (hx : x ∈ pre) : binderKey x < hi := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have key := ord.locals y hy
    have size := memberFvbBound hy
    conv at size => lhs; arg 1; rw [key]
    conv => lhs; arg 1; arg 3; rw [key]
    exact size
  have below {e : ConLeche.Expr} (he : e.fvarsBelow 0) := ConLeche.Expr.fvarsBelow_mono (Nat.zero_le hi) he
  have tailB := lp.scoped (below r0.fvarsBelow) bound
  have minB := po.domainsBelow (below t0.fvarsBelow) bound eq.depth (term ns id eq.minorType)
    (List.mem_map_of_mem (f := term ns id) eq.inPrefix)
  apply lp.wellDenoted po (orderedFrom ord (fun _ _ => Nat.zero_le _) ns) r0.fvarsBelow t0.fvarsBelow _ _ typed
  intro σ _ ps
  have wt := (WD_fvar_irrel tf ConLeche.σ₀ σ ConLeche.ρ₀).mp typed
  have wtSlots := po.typedBinders wt (fun f mem => by
    have non := ConLeche.Expr.fvarLeaves_eq_nil_of_not_hasFvar tf
    rw [non] at mem; contradiction) ps
  have hit : ConLeche.Expr.fvar eq.depth (term ns id eq.minorType) ∈ pre :=
    List.mem_map_of_mem (f := term ns id) eq.inPrefix
  have formed := (wtSlots _ _ hit).1.1
  have value := ps _ _ hit
  have mf := reopenBinders (fun _ _ _ _ _ => id) eq.minorClose ns id
  apply lf.wellDenoted mf (orderedFrom (orderedOfLocals eq.order) (fun _ => localsAfterDepth eq.order) ns)
    tailB minB σ _ formed
  intro τ keep fv
  have depthLt := bound _ hit
  change eq.depth < hi at depthLt
  have old := eval_congr_σ (M := M) (φ := φ) keep ConLeche.ρ₀ minB
  have mem : τ eq.depth ∈ˢ eval M φ τ ConLeche.ρ₀ (term ns id eq.minorType) := by rw [keep _ depthLt,old]; exact value
  have wf := (WD_congr_σ (M := M) (φ := φ) keep ConLeche.ρ₀ minB).mpr formed
  have spine := OpensAs.spineOfMember mf τ ConLeche.ρ₀ _ wf mem fv
  change WellDenoted M φ τ ConLeche.ρ₀ (term ns id (eq.fields.foldl .app (.fvar eq.depth eq.minorType)))
  rw [RecursorProof.translateApps]
  refine WD_mkAppN_of_spineOk _ ?_ ?_ spine
  · trivial
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  rw [(orderedOfLocals eq.order).locals _ hx]; trivial

end VLean.Core.Families
