import Proof.Families.MutualWalkData
import Proof.Families.MutualSeparation
import Proof.Families.RecursiveCallReadout

set_option autoImplicit false
namespace VLean.Core.Families

/-- One actual recursive-field row of a mutual constructor. It retains the
targeted member, its motive among the shared motives, the checked argument
view and the hypothesis and call closed from that same view. -/
structure MutualCallInfo (ann : Nat → Option Nat) (Γ : Context) (b : Block)
    (params prefixVars motives : List Expr) (depth : Nat) where
  position : Nat
  field : Expr
  domain : Expr
  terminal : Expr
  cursor : Expr
  arguments : List Expr
  argumentDomains : List Expr
  indices : List Expr
  hypothesisType : Expr
  call : Expr
  hypothesisDepth : Nat
  targetIndex : Nat
  targetMember : Member
  motive : Expr
  view : MutualFieldView ann Γ b params depth domain terminal arguments argumentDomains cursor
  memberAt : b.members[targetIndex]? = some targetMember
  motiveAt : motives[targetIndex]? = some motive
  target : terminal = apps (recursiveFamily b targetMember) (params ++ indices)
  result : IndApp terminal (blockHeads b) targetIndex (universes b.numUniverses b.large.toNat) params
    targetMember.numIndices
  hypothesisShape : ClosePi Abs (.app (apps motive indices) (apps field arguments)) arguments hypothesisType
  callShape : CloseLam Abs (.app (apps (apps (recursorHead b targetMember) prefixVars) indices)
    (apps field arguments)) arguments call

def MutualCallInfo.hypothesis {ann Γ b params prefixVars motives depth}
    (info : MutualCallInfo ann Γ b params prefixVars motives depth) : Expr :=
  .fvar info.hypothesisDepth info.hypothesisType

def MutualCallsAligned {ann Γ b params prefixVars motives depth}
    (fields domains walked : List Expr)
    (infos : List (MutualCallInfo ann Γ b params prefixVars motives depth)) : Prop :=
  ∀ info ∈ infos, fields[info.position]? = some info.field ∧ domains[info.position]? = some info.domain ∧
    walked[info.position]? = some (closeArguments info.arguments info.argumentDomains info.terminal)

theorem MutualCallsAligned.extend {ann Γ b params prefixVars motives depth fields domains walked infos}
    (aligned : @MutualCallsAligned ann Γ b params prefixVars motives depth fields domains walked infos)
    (x D W : Expr) : MutualCallsAligned (fields ++ [x]) (domains ++ [D]) (walked ++ [W]) infos := by
  intro info mem
  obtain ⟨fieldAt,domainAt,walkedAt⟩ := aligned info mem
  refine ⟨?_,?_,?_⟩
  · rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp fieldAt).1]
  · rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp domainAt).1]
  · rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp walkedAt).1]

/-- Reify the recursive rows of a mutual constructor in field order. The
lists of hypotheses and calls are exactly those read by the minor and
equation; each row keeps its own target member. -/
theorem MutualFieldsWith.callReadout {ann Γ b params prefixVars motives depth fields domains hyps calls walked recursiveFields bit}
    (fold : MutualFields ann Γ b params prefixVars motives depth fields domains hyps calls walked recursiveFields bit) :
    ∃ infos : List (MutualCallInfo ann Γ b params prefixVars motives depth),
      infos.map MutualCallInfo.hypothesis = hyps ∧ infos.map MutualCallInfo.call = calls ∧
      infos.map MutualCallInfo.field = recursiveFields ∧ MutualCallsAligned fields domains walked infos := by
  induction fold with
  | nil => exact ⟨[],rfl,rfl,rfl,by simp [MutualCallsAligned]⟩
  | plain =>
    rename_i ih
    obtain ⟨infos,hyps,calls,fields,aligned⟩ := ih
    exact ⟨infos,hyps,calls,fields,aligned.extend _ _ _⟩
  | erased =>
    rename_i ih
    obtain ⟨infos,hyps,calls,fields,aligned⟩ := ih
    exact ⟨infos,hyps,calls,fields,aligned.extend _ _ _⟩
  | recursive fs ds hs cs ws rs args argumentDomains indices x domain terminal cursor hypType call hypDepth
      bit t target motive prev view member motiveAt shape result hyp recur ih =>
    obtain ⟨infos,hyps,calls,fields,aligned⟩ := ih
    let info : MutualCallInfo ann Γ b params prefixVars motives depth :=
      ⟨fs.length,x,domain,terminal,cursor,args,argumentDomains,indices,hypType,call,hypDepth,t,target,motive,
        view,member,motiveAt,shape,result,hyp,recur⟩
    refine ⟨infos ++ [info],?_,?_,?_,?_⟩
    · simp [List.map_append,hyps,MutualCallInfo.hypothesis,info]
    · simp [List.map_append,calls,info]
    · simp [List.map_append,fields,info]
    · intro entry mem
      rcases List.mem_append.mp mem with old | last
      · exact aligned.extend _ _ _ entry old
      · obtain rfl := List.mem_singleton.mp last
        exact ⟨by simp [info],by simp [info,prev.domainLength],by simp [info,prev.walkedLength.1]⟩

end VLean.Core.Families
