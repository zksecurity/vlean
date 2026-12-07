import Proof.Families.SharedPublicRead
import Proof.Families.SharedPublicFieldTransfer
import Proof.Families.MutualOpening
import Proof.Families.MutualFinishTables
import Proof.Families.RecursiveRecursorRecord
import Proof.TermAdmission.PublicFamilyModel

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model

/-- Each member's public rules read its own contiguous segment of the common
minor prefix, with the constructor parameters and indices from admission. -/
theorem MutualFamily.familyIotaReads {V : Type _} [ConLeche.SetTheory V]
    {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (fc : ∀ i : Fin b.members.length, Closed b.numUniverses (tableMember b i).former.type)
    (closed : ∀ (i : Fin b.members.length) (j : Fin (tableMember b i).ctors.length),
      Closed b.numUniverses (tableCtor b i j).type)
    (rc : ∀ i : Fin b.members.length, Closed (b.numUniverses+b.large.toNat) (tableMember b i).recursor.type)
    (n : Names) (inj : Function.Injective n.constant) {E : ConLeche.Env} (m : EnvModel V E)
    (old : Agreements Γ.1 Γ.2 n E)
    (staged : let G := withTypes Γ b roles b.formers; Agreements G.1 G.2 n E)
    (recursor : ∀ i : Fin b.members.length, E.find? (n.constant (tableMember b i).recursor.index) =
      some (recursiveRecursorInfo b (tableMember b i) n))
    (constructor : ∀ (i : Fin b.members.length) (j : Fin (tableMember b i).ctors.length),
      E.find? (n.constant (tableCtor b i j).index) =
      some (.ctorInfo ((tableCtor b i j).translate n (familyFormals b.numUniverses))
        b.numParams (tableCtor b i j).numFields (n.constant (tableMember b i).former.index))) :
    FamilyIotaReads m n b := by
  intro member present cv k pre major rules found t rule active
  obtain ⟨index,hIndex⟩ := List.getElem?_of_mem present
  obtain ⟨iBound,iEq⟩ := List.getElem?_eq_some_iff.mp hIndex
  let i : Fin b.members.length := ⟨index,iBound⟩
  have iSame : tableMember b i = member := iEq
  subst member
  have same := Option.some.inj ((recursor i).symm.trans found)
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := ConLeche.ConstantInfo.recInfo.inj same
  have within : t < (tableMember b i).ctors.length := by
    simpa only [List.length_map] using (List.getElem?_eq_some_iff.mp active).1
  let j : Fin (tableMember b i).ctors.length := ⟨t,within⟩
  have ruleAt : rule = blockRule b n (tableCtor b i j) := by
    rw [List.getElem?_map, List.getElem?_eq_getElem within] at active
    exact (Option.some.inj active).symm
  subst rule
  let F := family.sharedFrame i
  let ns := declarationNames n b.recFormals
  let cl := family.constructorLayout i j
  let cert := family.constructorAt i j
  let Q := family.locals i
  let q := b.numParams + b.members.length + ((b.members.take i).map (fun a => a.ctors.length)).sum + j.val
  have qlt : q < b.recPrefix := by
    have := (List.getElem?_eq_some_iff.mp (family.minorAt i j)).1
    rw [family.prefixLength] at this
    exact this
  have qge : b.numParams ≤ q := by dsimp [q]; omega
  have hpre : L.prefixVars <+: Q := (List.prefix_append _ _).trans (List.prefix_append _ _)
  have atQ : Q[q]? = some cl.minor := getElem?_of_prefix hpre (family.minorAt i j)
  have pTake : L.prefixVars.take b.numParams = L.params := by
    rw [L.prefixVars_eq,← family.paramsCount]
    exact List.take_left' rfl
  have ordered := F.locals_ordered.left.left
  have cc := closed i j
  obtain ⟨r⟩ := cert.openingReadout i.val (List.getElem?_eq_getElem i.isLt) ordered n inj cc
  have avoid := publicIndicesAvoidHyps (m := tableMember b i) n r.shift r.rawTelescope cc
    (fun x hx => List.mem_of_mem_take (pTake.symm ▸ hx)) r.minorShape.orderedHyps
  have bounded := SharedPublicIndices.bounded (m := tableMember b i) n
    r.shift r.rawTelescope (orderedOfLocals r.order) cc
  have read := family.iotaPartsOf_eq n i j (blockRule b n (tableCtor b i j)) rfl bounded avoid
  have stored := r.stored
  rw [family.paramsCount] at stored
  obtain ⟨p,atCtor,idx,us,params⟩ := sharedParts_readAt (m := tableMember b i) (q := q)
    (more := (family.memberLayout i).indices ++
      [.fvar (family.memberLayout i).majorDepth
        (apps (recursiveFamily b (tableMember b i)) (L.params ++ (family.memberLayout i).indices))])
    n r.shift r.rawTelescope r.fieldCount (ordered.join r.fieldOrder) F.preLength pTake.symm
      qge qlt cc stored r.storedIndexCount
  let p' := sharedParts ns b b.recPrefix q ((Q.map localDepth).take q) cl.fields cl.resultIndices
  have idx' : p'.idx = p.idx := by
    simpa only [p',Q,MutualFamily.locals,sharedLocals,List.append_assoc] using idx
  have us' : p'.us = p.us := us
  have params' : p'.params = p.params := params
  refine ⟨p',p,_,_,_,_,read,constructor i j,atCtor,idx',us',params',?_⟩
  have motiveIn : (family.memberLayout i).motive ∈ L.prefixVars :=
    List.mem_of_getElem? (family.prefixMotiveAt i)
  apply F.publicFieldTransfer rfl (rc i) n m (Nat.le_of_lt qlt) atQ
    r.minorShape.localExpr r.minorShape.typeShape
    (r.minorShape.closingOrder r.fieldOrder rfl motiveIn).1 r.fieldOrder r.fieldCount cc
    (by rw [stored]; rfl) rfl atCtor
  intro φ raw values
  rw [pTake] at values ⊢
  let G := withTypes Γ b roles b.formers
  let first : Fin b.members.length := ⟨0,by have := family.several; omega⟩
  let former := (family.memberAt first).former
  have opened : Opens ann G false 0 (family.memberLayout first).shifted
      (L.params ++ (family.memberLayout first).indices)
      ((family.memberLayout first).paramDomains ++ (family.memberLayout first).indexDomains)
      (family.memberLayout first).terminal := by simpa [first] using former.telescope
  have locs := (opened.sharedLocals m (agreementsAtFormals (Γ := G) staged b.recFormals)
    (formedShift (fc first) (family.formed _ (List.getElem_mem first.isLt)) former.shift n m old φ)).take L.params.length
  rw [List.take_append_length] at locs
  exact Opens.ctorRawFit r.rawTelescope family.paramsCount r.shift cc cert.formed n m staged φ locs raw values

end VLean.Core.Families
