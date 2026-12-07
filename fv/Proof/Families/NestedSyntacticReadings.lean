import Proof.Families.NestedCheckedInstall
import Spec.Rules.Families.NestedAgreement

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedSyntacticReadings
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested VLean.CoreSoundness
open ConLeche (BlockShape ConstantVal)
open NestedPublicBridge (records)
open NestedCheckedInstall (ParsedNested)

/-- Unlike `Occurs`, this syntax walk also counts a projection's owner,
matching the public reader's computation of its recursive flag. -/
def mentions (slots : List Nat) : Expr → Bool
  | .const c _ => slots.contains c
  | .fvar _ t => mentions slots t
  | .app a b | .lam a b | .pi a b => mentions slots a || mentions slots b
  | .letE t v b => mentions slots t || mentions slots v || mentions slots b
  | .proj c _ t => slots.contains c || mentions slots t
  | _ => false

def piDomainsMention (slots : List Nat) : Expr → Bool
  | .pi a b => mentions slots a || piDomainsMention slots b
  | _ => false

def recursiveFlag (b : Block) : Bool :=
  b.members.any fun m => m.ctors.any fun c =>
    piDomainsMention (b.members.map (·.former.index)) c.type

/-- A candidate positive syntax certificate for the recogniser metadata.
It is not a premise of either admission relation. -/
structure Readings (p : PublicBlock) : Prop where
  formers : ∀ m ∈ p.original.members, ∃ ds u,
    fieldPiSpine m.former.type = (ds,.sort u) ∧
    ds.length = p.original.numParams + m.numIndices
  recursive : p.original.recursive = recursiveFlag p.original

private theorem contains_map (n : Names) (inj : Function.Injective n.constant) (slots : List Nat) (i : Nat) :
    (slots.map n.constant).contains (n.constant i) = slots.contains i := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨j,mem,eq⟩
    exact inj eq ▸ mem
  · intro mem
    exact ⟨i,mem,rfl⟩

theorem mentions_term (n : Names) (inj : Function.Injective n.constant) (slots : List Nat) (e : Expr) :
    (term n id e).mentionsAnyConst (slots.map n.constant) = mentions slots e := by
  induction e <;> simp only [term,mentions,ConLeche.Expr.mentionsAnyConst,id_eq,contains_map, *]

theorem piDomainsMention_term (n : Names) (inj : Function.Injective n.constant) (slots : List Nat)
    (e : Expr) :
    (term n id e).piDomsMentionAny (slots.map n.constant) = piDomainsMention slots e := by
  induction e <;> simp_all [term,piDomainsMention,ConLeche.Expr.piDomsMentionAny,mentions_term]

theorem parsed_recursive {p : PublicBlock} {n : Names} {shape : BlockShape}
    (read : ConLeche.readBlock p.original.numParams (records p n) = .ok shape)
    (parsed : ParsedNested p n shape) (inj : Function.Injective n.constant)
    (h : Readings p) : ConLeche.blockIsRec shape = p.original.recursive := by
  have names := (NestedCheckedInstall.aligned read parsed).names
  rw [h.recursive]
  unfold ConLeche.blockIsRec recursiveFlag
  have mapAny : shape.members.any (fun ms => ms.ctors.any
      (fun c => c.1.type.piDomsMentionAny shape.memberNames)) =
      (shape.members.map (·.ctors)).any
        (fun cs => cs.any (fun c => c.1.type.piDomsMentionAny shape.memberNames)) := by
    simp only [List.any_map,Function.comp_def]
  rw [mapAny,parsed.groups,names]
  simp only [List.any_map,Constant.translate]
  have sameNames : p.original.members.map (fun x => n.constant x.former.index) =
      (p.original.members.map (·.former.index)).map n.constant := by simp
  rw [sameNames]
  apply List.any_congr rfl
  intro m
  simp only [Function.comp_def,List.any_map]
  apply List.any_congr rfl
  intro c
  simpa only [Function.comp_def,declarationNames] using
    piDomainsMention_term (declarationNames n (familyFormals p.original.numUniverses)) inj _ c.type

theorem piBinders_term {e : Expr} {ds : List Expr} {tail : Expr}
    (read : fieldPiSpine e = (ds,tail)) (n : Names) :
    (term n id e).piBinders = (ds.map (term n id),term n id tail) := by
  induction e generalizing ds tail with
  | pi A B ihA ihB =>
    simp only [fieldPiSpine] at read
    generalize h : fieldPiSpine B = q at read
    obtain ⟨bs,body⟩ := q
    simp only at read
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj read
    simp [term,ConLeche.Expr.piBinders,ihB h]
  | _ => cases read; rfl

theorem memberCounts {p : PublicBlock} (h : Readings p) (n : Names) (k nC i : Nat)
    (names : List ConLeche.Name)
    (rs : List (ConstantVal × Nat × Nat × Bool × List ConLeche.RecRule))
    (ms : List Member) (sub : ∀ m ∈ ms, m ∈ p.original.members) :
    ConLeche.blockMemberCounts p.original.numParams k nC names rs i
      (ms.map (fun m => m.former.translate n (familyFormals p.original.numUniverses))) =
      .ok (ms.map (·.numIndices)) := by
  induction ms generalizing i with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨ds,u,spine,count⟩ := h.formers m (sub m (.head _))
    have bound : p.original.numParams ≤ ds.length := by omega
    have width : ds.length - p.original.numParams = m.numIndices := by omega
    have typed := piBinders_term spine (declarationNames n (familyFormals p.original.numUniverses))
    simp only [term] at typed
    have counts : ConLeche.blockCounts p.original.numParams k nC rs.length
        (m.former.translate n (familyFormals p.original.numUniverses))
        ((rs.find? fun q => ConLeche.recTargetOf names q.2.1 q.1.type == i).map
          fun q => (q.1.name,q.2.1,q.2.2.1)) = .ok (p.original.numParams,m.numIndices) := by
      simp [ConLeche.blockCounts,Constant.translate,typed,bound,width]
    simp [ConLeche.blockMemberCounts,counts,ih (i+1) (fun m mem => sub m (.tail _ mem)),Except.map]

theorem parsed_nIdx {p : PublicBlock} {n : Names} {shape : BlockShape}
    (read : ConLeche.readBlock p.original.numParams (records p n) = .ok shape)
    (h : Readings p) :
    shape.members.map (·.nIdx) = p.original.members.map (·.numIndices) := by
  obtain ⟨_,_,_,_,_,_,_,cvTs,cs,rs,nIdxs,split,hk,_,hnI,counts,_,members,_⟩ :=
    ConLeche.readBlock_inv read
  rw [NestedCheckedInstall.split_records] at split
  have cvEq := congrArg Prod.fst (Option.some.inj split)
  dsimp only [Prod.fst] at cvEq
  have recognized := memberCounts h n shape.k cs.length 0 shape.memberNames rs
    p.original.members (fun _ mem => mem)
  rw [← cvEq] at counts
  have indices := Except.ok.inj (counts.symm.trans recognized)
  have hlen : (ConLeche.blockGroups shape.memberNames shape.lps shape.nP shape.k
      (cs.map fun c => (c.1,c.2.2))).length = cvTs.length := by
    rw [ConLeche.blockGroups_length]
    exact hk.symm
  have result := (ConLeche.blockMembers_proj (hnI.trans hk.symm) hlen).2.1
  rw [← members] at result
  exact result.trans indices

end VLean.FamilySoundness.NestedSyntacticReadings
