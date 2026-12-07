import Proof.Families.SharedPublicRead
import Proof.Families.SharedPublicFieldTransfer
import Proof.Families.RecursivePublicMinors
import Proof.Families.RecursiveRecursorRecord
import Proof.TermAdmission.PublicFamilyModel

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model

/-- The recursive family's public equations use the checked minor and the
same opened indices as the constructor's model equation. -/
theorem RecursiveFrame.familyIotaReads {V : Type _} [ConLeche.SetTheory V]
    {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member)
    (family : RecursiveMember roles ann Γ b member)
    (fc : Closed b.numUniverses member.former.type)
    (closed : ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (n : Names) (inj : Function.Injective n.constant) {E : ConLeche.Env} (m : EnvModel V E)
    (old : Agreements Γ.1 Γ.2 n E)
    (staged : let G := withTypes Γ b roles b.formers; Agreements G.1 G.2 n E)
    (recursor : E.find? (n.constant member.recursor.index) = some (recursiveRecursorInfo b member n))
    (constructor : ∀ j : Fin member.ctors.length, E.find? (n.constant member.ctors[j].index) =
      some (.ctorInfo (member.ctors[j].translate n (familyFormals b.numUniverses))
        b.numParams member.ctors[j].numFields (n.constant member.former.index))) :
    FamilyIotaReads m n b := by
  intro member' present cv k pre major rules found i rule active
  rw [family.single,List.mem_singleton] at present
  subst member'
  have same := Option.some.inj (recursor.symm.trans found)
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := ConLeche.ConstantInfo.recInfo.inj same
  have within : i < member.ctors.length := by
    simpa only [List.length_map] using (List.getElem?_eq_some_iff.mp active).1
  let j : Fin member.ctors.length := ⟨i,within⟩
  have ruleAt : rule = blockRule b n member.ctors[j] := by
    simpa only [j,Fin.getElem_fin,List.getElem?_map,List.getElem?_eq_getElem within,Option.map_some,Option.some.injEq] using active.symm
  subst rule
  let F := o.sharedFrame family.single
  let ns := declarationNames n b.recFormals
  let Q := sharedLocals o.prefixVars o.indices o.majorDepth o.majorType
  let q := b.numParams + 1 + j.val
  have cc := closed _ (List.getElem_mem j.isLt)
  obtain ⟨minor,flag,hit,_,rec,_,cert⟩ := o.constructors j
  have ordered := F.locals_ordered.left.left
  obtain ⟨r⟩ := cert.openingReadout ordered n inj cc
  have haveQ : (ConLeche.minorsOf ((closeDoms ns Q).take b.recPrefix) b.numParams)[j.val]? = some q := by
    change (ConLeche.minorsOf ((closeDoms ns _).take b.recPrefix) b.numParams)[j.val]? = _
    rw [o.minorsOf_eq family.single]
    simp [q]
  have lt : q < b.recPrefix := by
    have := (List.getElem?_eq_some_iff.mp (o.minorSlot hit)).1
    rw [F.preLength] at this
    exact this
  have avoid := publicIndicesAvoidHyps (m := member) n r.shift r.rawTelescope cc
    (fun x hx => List.mem_of_mem_take (o.paramsTake.symm ▸ hx)) r.minorShape.orderedHyps
  have bounded := SharedPublicIndices.bounded (m := member) n r.shift r.rawTelescope (orderedOfLocals r.order) cc
  have motiveIn : o.motive ∈ o.prefixVars := List.mem_of_getElem? F.motiveSlot
  have stored := r.stored
  rw [o.former.paramCount] at stored
  have count : r.resultExprs.length = member.numIndices := by
    have eq := SharedPublicIndices.raw_eq (m := member) n r.shift r.rawTelescope
      o.former.paramCount r.fieldCount (orderedOfLocals r.order) stored
    simpa only [List.length_map,r.storedIndexCount] using congrArg List.length eq
  have read := F.iotaPartsOf_recursiveMinor n (blockRule b n member.ctors[j])
    r.minorShape r.fieldOrder motiveIn (o.minorAt hit) (by omega) haveQ
    (show member.ctors[j].numFields = r.fields.length from r.fieldCount.symm) count bounded avoid
  obtain ⟨p,atCtor,idx,us,params⟩ := sharedParts_readAt (m := member) (q := q)
    (more := o.indices ++ [.fvar o.majorDepth o.majorType]) n r.shift r.rawTelescope r.fieldCount
    (ordered.join r.fieldOrder) F.preLength o.paramsTake.symm (by dsimp [q]; omega) lt cc stored r.storedIndexCount
  let p' := sharedParts ns b b.recPrefix q ((Q.map localDepth).take q) r.fields r.resultExprs
  have idx' : p'.idx = p.idx := by simpa only [p',Q,sharedLocals,List.append_assoc] using idx
  have us' : p'.us = p.us := us
  have params' : p'.params = p.params := params
  refine ⟨p',p,_,_,_,_,read,constructor j,atCtor,idx',us',params',?_⟩
  apply F.publicFieldTransfer rfl rc n m (Nat.le_of_lt lt) (o.minorAt hit)
    r.minorShape.localExpr r.minorShape.typeShape
    (r.minorShape.closingOrder r.fieldOrder rfl motiveIn).1 r.fieldOrder r.fieldCount cc
    (by rw [stored]; rfl) rfl atCtor
  intro φ raw values
  rw [o.paramsTake] at values ⊢
  let G := withTypes Γ b roles b.formers
  have locs := (o.former.telescope.sharedLocals m (agreementsAtFormals (Γ := G) staged b.recFormals)
    (formedShift fc family.formed o.former.shift n m old φ)).take o.params.length
  rw [List.take_append_length] at locs
  exact Opens.ctorRawFit r.rawTelescope o.former.paramCount r.shift cc cert.formed n m staged φ locs raw values

end VLean.Core.Families
