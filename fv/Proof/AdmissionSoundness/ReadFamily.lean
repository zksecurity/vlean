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

-- Covers indexed and index-free syntactic telescopes. No typechecking result
-- or recognizer success is needed as input. Members with a definition-headed
-- former need reduceMember, which uses a separate recognition path.
theorem readOneFamily (former : ConstantVal) (np : Nat) (ctors : List (Name × ConLeche.Expr × Nat))
    (ps : List Name) (ty : ConLeche.Expr) (major rulePrefix : Nat) (isK : Bool) (rules : List RecRule)
    {ds : List ConLeche.Expr} {u : ConLeche.Level} (tele : former.type.piBinders = (ds,.sort u))
    (params : np ≤ ds.length) :
    ∃ p, readBlock np (oneMemberRecords former np ctors ps ty major rulePrefix isK rules) = .ok p ∧
      p.nP = np ∧ p.members = [⟨former,former,ds.length-np,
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
  simp only [blockMemberCounts,blockCounts,tele,ite_eq_left params,Except.map, List.find?_cons,
    bne,beq_self_eq_true,Bool.not_true,List.find?_nil]
  simp only [bne,cs] at paramOk levelOk
  rw [paramOk,levelOk]
  simp [blockGroups,List.map_map,Function.comp_def]
  split <;> exact ⟨_,rfl,rfl,rfl,rfl⟩

end VLean.AdmissionSoundness
