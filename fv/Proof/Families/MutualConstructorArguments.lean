import Proof.Families.MutualPrefixRead
import Proof.Families.MutualPrepared

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- Read the common recursor prefix and a constructor's actual fields
in one valuation, with every member's motive at its declared position. -/
theorem MutualFamily.constructorArguments {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (source : Fin b.members.length) {own : Nat} {member : Member} {ctor : Constructor}
    {motive : Expr} {cl : MutualConstructorLayout} {n : Names}
    (r : MutualConstructorReadout ann (withTypes Γ b roles b.formers) (withTypes Γ b roles b.entries)
      b L own member motive ctor cl n)
    (formed : ∃ u, HasSort (withTypes Γ b roles b.formers) ctor.type u)
    (fc : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    (cc : Closed b.numUniverses ctor.type)
    (rc : Closed (b.numUniverses+b.large.toNat) b.members[source].recursor.type)
    {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    (old : Agreements Γ.1 Γ.2 n E)
    (staged : let G := withTypes Γ b roles b.formers; Agreements G.1 G.2 n E)
    (φ : ConLeche.Name → Nat) (xs fs : List V)
    (prefixFit : FitsS (teleS m.M φ L.prefixVars.length (b.members[source].recursor.translate n b.recFormals).type) xs)
    (ctorFit : FitsS (teleS m.M φ (b.numParams+ctor.numFields)
      (ctor.toConstant.translate n (familyFormals b.numUniverses)).type) (xs.take b.numParams ++ fs)) :
    let ns := declarationNames n b.recFormals
    ∃ raw : Nat → V, argumentValues raw L.prefixVars = xs ∧ argumentValues raw cl.fields = fs ∧
      xs.take b.numParams = argumentValues raw L.params ∧
      (∀ i : Fin b.members.length, xs.getD (b.numParams+i.val) empty = raw (family.memberLayout i).motiveDepth) ∧
      BinderMembers (M := m.M) (φ := φ) raw ConLeche.ρ₀ ((L.prefixVars ++ cl.fields).map (term ns id)) := by
  intro ns
  let T := (ctor.toConstant.translate n (familyFormals b.numUniverses)).type
  let ΓF := withTypes Γ b roles b.formers
  have order : OrderedBinders L.prefixVars := (orderedOfLocals (family.memberAt source).recursor.localOrder).left.left
  have plen := prefixFit.length_eq
  have takeLen : (xs.take b.numParams).length = b.numParams := by
    rw [List.length_take,plen,← family.paramsCount,L.prefixVars_eq,List.length_append]
    omega
  have len := ctorFit.length_eq
  rw [List.length_append,takeLen] at len
  have flen : fs.length = cl.fields.length := by rw [r.fieldCount]; exact Nat.add_left_cancel len
  obtain ⟨raw,both⟩ := placeArguments (order.join r.fieldOrder) (xs ++ fs) (by simp [plen,flen])
  have both : argumentValues raw L.prefixVars ++ argumentValues raw cl.fields = xs ++ fs := by
    simpa only [argumentValues,List.map_append] using both
  have valP : argumentValues raw L.prefixVars = xs := by
    have eq := congrArg (List.take xs.length) both
    simpa only [List.take_left' (show (argumentValues raw L.prefixVars).length = xs.length by simp [argumentValues,plen]),
      List.take_left] using eq
  have valF : argumentValues raw cl.fields = fs := by rw [valP] at both; exact List.append_cancel_left both
  have prefixList : xs = argumentValues raw L.params ++ argumentValues raw (L.motives ++ L.minors) := by
    simpa only [L.prefixVars_eq,argumentValues,List.map_append] using valP.symm
  have psize : (argumentValues raw L.params).length = b.numParams := by simp [argumentValues,family.paramsCount]
  have pv : xs.take b.numParams = argumentValues raw L.params := by rw [prefixList,List.take_left' psize]
  let first : Fin b.members.length := ⟨0,by have := family.several; omega⟩
  have former := (family.memberAt first).former
  have opened : Opens ann ΓF false 0 (family.memberLayout first).shifted
      (L.params ++ (family.memberLayout first).indices)
      ((family.memberLayout first).paramDomains ++ (family.memberLayout first).indexDomains)
      (family.memberLayout first).terminal := by simpa [first] using former.telescope
  have frm := formedShift cc formed r.shift n m staged φ
  have locs := (opened.sharedLocals m (agreementsAtFormals (Γ := ΓF) staged b.recFormals)
    (formedShift (fc _ (List.getElem_mem first.isLt)) (family.formed _ (List.getElem_mem first.isLt))
      former.shift n m old φ)).take L.params.length
  rw [List.take_append_length] at locs
  have size := r.rawTelescope.rawMembers m (agreementsAtFormals (Γ := ΓF) staged b.recFormals)
    frm (by simpa only [List.take_append_length] using locs) raw (fun _ z => False.elim z)
  have args : argumentValues raw (L.params ++ cl.fields) = xs.take b.numParams ++ fs := by
    simp only [argumentValues,List.map_append]
    change argumentValues raw L.params ++ argumentValues raw cl.fields = _
    rw [pv,valF]
  have tv : term ns emptyWorld.index cl.shifted = T := translatedShift b n _ r.shift
  have annotations := size (by
    change FitsS (evalTele _ _ _ _ _ (term ns emptyWorld.index cl.shifted)) (argumentValues raw _)
    rw [tv,List.length_append,family.paramsCount,r.fieldCount,args]; exact ctorFit)
  refine ⟨raw,valP,valF,pv,family.motiveValues raw xs valP,?_⟩
  intro k B mem
  obtain ⟨x,hx,var⟩ := List.mem_map.mp mem
  have typ := (List.mem_append.mp hx).elim (family.readPrefix source n φ raw xs valP rc prefixFit x)
    (fun hx => annotations x (List.mem_append_right _ hx))
  rw [(order.join r.fieldOrder).locals _ hx] at var
  change ConLeche.Expr.fvar (localDepth x) _ = .fvar k B at var
  obtain ⟨rfl,rfl⟩ := ConLeche.Expr.fvar.inj var
  exact typ

end VLean.Core.Families
