import Proof.AdmissionSoundness.Telescope
import ConLeche.Verify.Inductives.BlockShapeInv

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open ConLeche

-- Assemble one member in reader order. The parameter count, level parameters,
-- parent and generated recursor name are shared by construction.
def oneMemberRecords (former : ConstantVal) (np : Nat) (ctors : List (Name × ConLeche.Expr × Nat))
    (recParams : List Name) (recType : ConLeche.Expr) (major rulePrefix : Nat) (isK : Bool)
    (rules : List RecRule) : List ConstantInfo :=
  .indInfo former {} :: ctors.map (fun (n,t,nf) =>
    .ctorInfo ⟨n,former.levelParams,t⟩ np nf former.name) ++
    [.recInfo ⟨former.name.str "rec",recParams,recType⟩ major rulePrefix isK rules]

private theorem splitConstructors (former : ConstantVal) (np : Nat) (ctors : List (Name × ConLeche.Expr × Nat))
    (r : ConstantVal) (major rulePrefix : Nat) (isK : Bool) (rules : List RecRule) :
    blockSplitCtors ((ctors.map fun (n,t,nf) =>
      ConstantInfo.ctorInfo ⟨n,former.levelParams,t⟩ np nf former.name) ++ [.recInfo r major rulePrefix isK rules]) =
      some (ctors.map (fun (n,t,nf) => ((⟨n,former.levelParams,t⟩ : ConstantVal),np,nf)),
        [(r,major,rulePrefix,isK,rules)]) := by
  induction ctors with
  | nil => rfl
  | cons c cs ih => obtain ⟨n,t,nf⟩ := c; simp [blockSplitCtors,ih]

private theorem splitOne (former : ConstantVal) (np : Nat) (ctors : List (Name × ConLeche.Expr × Nat))
    (ps : List Name) (ty : ConLeche.Expr) (major rulePrefix : Nat) (isK : Bool) (rules : List RecRule) :
    blockSplit (oneMemberRecords former np ctors ps ty major rulePrefix isK rules) = some ([former],
      ctors.map (fun (n,t,nf) => ((⟨n,former.levelParams,t⟩ : ConstantVal),np,nf)),
      [(⟨former.name.str "rec",ps,ty⟩,major,rulePrefix,isK,rules)]) := by
  cases ctors with
  | nil => rfl
  | cons c cs =>
    obtain ⟨n,t,nf⟩ := c
    simp [oneMemberRecords,blockSplit,blockSplitCtors,splitConstructors]

private theorem readOneFromCounts (former : ConstantVal) (np : Nat) (ctors : List (Name × ConLeche.Expr × Nat))
    (ps : List Name) (ty : ConLeche.Expr) (major rulePrefix : Nat) (isK : Bool) (rules : List RecRule)
    (indices : Nat)
    (counts : blockCounts np 1 ctors.length 1 former
      (if recTargetOf [former.name] major ty = 0 then some (former.name.str "rec",major,rulePrefix) else none) =
      .ok (np,indices)) :
    ∃ p, readBlock np (oneMemberRecords former np ctors ps ty major rulePrefix isK rules) = .ok p ∧
      p.nP = np ∧ p.members = [⟨former,former,indices,
        ctors.map fun (n,t,nf) => (⟨n,former.levelParams,t⟩,nf)⟩] ∧
      p.recs = [⟨⟨former.name.str "rec",ps,ty⟩,rulePrefix,major,recTargetOf [former.name] major ty,rules,isK⟩] := by
  let cs := ctors.map (fun (n,t,nf) => ((⟨n,former.levelParams,t⟩ : ConstantVal),np,nf))
  have paramOk : cs.find? (fun c => c.2.1 != np) = none := by
    apply List.find?_eq_none.mpr
    intro c hc
    obtain ⟨⟨_,_,_⟩,_,rfl⟩ := List.mem_map.mp hc
    simp
  have levelOk : cs.find? (fun c => c.1.levelParams != former.levelParams) = none := by
    apply List.find?_eq_none.mpr
    intro c hc
    obtain ⟨⟨_,_,_⟩,_,rfl⟩ := List.mem_map.mp hc
    simp
  unfold readBlock
  rw [splitOne]
  dsimp only
  have head : blockMemberCounts np 1 cs.length [former.name]
      [(⟨former.name.str "rec",ps,ty⟩,major,rulePrefix,isK,rules)] 0 [former] = .ok [indices] := by
    unfold blockMemberCounts
    by_cases h : recTargetOf [former.name] major ty = 0 <;>
      simp [h,cs] at counts ⊢ <;> rw [counts] <;> rfl
  simp only [cs,List.length_map] at head
  simp only [List.map_nil,List.map_cons,List.length_nil,List.length_cons,List.length_map,head,
    List.find?_cons,bne,beq_self_eq_true,Bool.not_true,List.find?_nil]
  simp only [bne,cs] at paramOk levelOk
  rw [paramOk,levelOk]
  simp [blockGroups,List.map_map,Function.comp_def]
  split <;> exact ⟨_,rfl,rfl,rfl,rfl⟩


-- Count the indices directly from a syntactic former telescope.
theorem readOneFamily (former : ConstantVal) (np : Nat) (ctors : List (Name × ConLeche.Expr × Nat))
    (ps : List Name) (ty : ConLeche.Expr) (major rulePrefix : Nat) (isK : Bool) (rules : List RecRule)
    {ds : List ConLeche.Expr} {u : ConLeche.Level} (tele : former.type.piBinders = (ds,.sort u))
    (params : np ≤ ds.length) :
    ∃ p, readBlock np (oneMemberRecords former np ctors ps ty major rulePrefix isK rules) = .ok p ∧
      p.nP = np ∧ p.members = [⟨former,former,ds.length-np,
        ctors.map fun (n,t,nf) => (⟨n,former.levelParams,t⟩,nf)⟩] ∧
      p.recs = [⟨⟨former.name.str "rec",ps,ty⟩,rulePrefix,major,recTargetOf [former.name] major ty,rules,isK⟩] := by
  apply readOneFromCounts
  simp [blockCounts,tele,params]

-- At a reduction-headed former, readBlock uses the sealed arities and
-- the syntactic head of the recursor's major. A syntactic sort ending
-- instead requires its telescope length to agree with those counts.
theorem readOneFromMajor (former : ConstantVal) (np ni : Nat) (ctors : List (Name × ConLeche.Expr × Nat))
    (ps : List Name) (ty : ConLeche.Expr) (rp : Nat) (isK : Bool) (rules : List RecRule)
    (major : recTargetOf [former.name] (rp+ni) ty = 0)
    (size : rp = np+1+ctors.length)
    (syntaxCount : ∀ ds u, former.type.piBinders = (ds,.sort u) → ds.length = np+ni) :
    ∃ p, readBlock np (oneMemberRecords former np ctors ps ty (rp+ni) rp isK rules) = .ok p ∧
      p.nP = np ∧ p.members = [⟨former,former,ni,
        ctors.map fun (n,t,nf) => (⟨n,former.levelParams,t⟩,nf)⟩] ∧
      p.recs = [⟨⟨former.name.str "rec",ps,ty⟩,rp,rp+ni,0,rules,isK⟩] := by
  rw [← major]
  apply readOneFromCounts
  rw [ite_eq_left major,blockCounts]
  cases h : former.type.piBinders with
  | mk ds e =>
    have fits : ¬ rp < ctors.length + 1 := by omega
    have counts : rp - (ctors.length + 1) = np := by omega
    cases e <;> first | simp [fits,counts] | skip
    case sort u => simp [syntaxCount _ _ h]

end VLean.AdmissionSoundness
