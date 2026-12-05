import Proof.Families.RecursiveWalkData

set_option autoImplicit false
namespace VLean.Core.Families

/-- One actual recursive-field row, retaining its checked argument view
and the hypothesis and call closed from that same view. -/
structure RecursiveCallInfo (ann : Nat → Option Nat) (Γ : Context) (b : Block) (member : Member)
    (params : List Expr) (depth : Nat) (motive recApplied : Expr) where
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
  view : RecursiveFieldView ann Γ b member params depth domain terminal arguments argumentDomains cursor
  target : terminal = apps (recursiveFamily b member) (params ++ indices)
  result : IndApp terminal [recursiveFamily b member] 0 (universes b.numUniverses b.large.toNat) params member.numIndices
  hypothesisShape : ClosePi Abs (.app (apps motive indices) (apps field arguments)) arguments hypothesisType
  callShape : CloseLam Abs (.app (apps recApplied indices) (apps field arguments)) arguments call

def RecursiveCallInfo.hypothesis {ann Γ b member params depth motive recApplied}
    (info : RecursiveCallInfo ann Γ b member params depth motive recApplied) : Expr :=
  .fvar info.hypothesisDepth info.hypothesisType

def RecursiveCallsAligned {ann Γ b member params depth motive recApplied}
    (fields domains walked : List Expr)
    (infos : List (RecursiveCallInfo ann Γ b member params depth motive recApplied)) : Prop :=
  ∀ info ∈ infos, fields[info.position]? = some info.field ∧ domains[info.position]? = some info.domain ∧
    walked[info.position]? = some (closeArguments info.arguments info.argumentDomains info.terminal)

theorem RecursiveCallsAligned.extend {ann Γ b member params depth motive recApplied fields domains walked infos}
    (aligned : @RecursiveCallsAligned ann Γ b member params depth motive recApplied fields domains walked infos)
    (x D W : Expr) : RecursiveCallsAligned (fields ++ [x]) (domains ++ [D]) (walked ++ [W]) infos := by
  intro info mem
  obtain ⟨fieldAt,domainAt,walkedAt⟩ := aligned info mem
  refine ⟨?_,?_,?_⟩
  · rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp fieldAt).1]
  · rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp domainAt).1]
  · rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp walkedAt).1]

/-- Reify the recursive rows in constructor order. The lists of
hypotheses and calls are exactly those read by the minor and equation. -/
theorem RecursiveFields.callReadout {ann Γ b member params depth motive recApplied fields domains hyps calls walked recursiveFields bit}
    (fold : RecursiveFields ann Γ b member params depth motive recApplied fields domains hyps calls walked recursiveFields bit) :
    ∃ infos : List (RecursiveCallInfo ann Γ b member params depth motive recApplied),
      infos.map RecursiveCallInfo.hypothesis = hyps ∧ infos.map RecursiveCallInfo.call = calls ∧
      infos.map RecursiveCallInfo.field = recursiveFields ∧ RecursiveCallsAligned fields domains walked infos := by
  induction fold with
  | nil => exact ⟨[],rfl,rfl,rfl,by simp [RecursiveCallsAligned]⟩
  | plain =>
    rename_i fs ds hs cs ws rs x domain bit prev absent ih
    obtain ⟨infos,hyps,calls,fields,aligned⟩ := ih
    exact ⟨infos,hyps,calls,fields,aligned.extend _ _ _⟩
  | erased =>
    rename_i fs ds hs cs ws rs args argumentDomains x domain terminal cursor bit prev view absent ih
    obtain ⟨infos,hyps,calls,fields,aligned⟩ := ih
    exact ⟨infos,hyps,calls,fields,aligned.extend _ _ _⟩
  | recursive =>
    rename_i fs ds hs cs ws rs args argumentDomains indices x domain terminal cursor hypType call hypDepth bit prev view target result hyp recur ih
    obtain ⟨infos,hyps,calls,fields,aligned⟩ := ih
    let info : RecursiveCallInfo ann Γ b member params depth motive recApplied :=
      ⟨fs.length,x,domain,terminal,cursor,args,argumentDomains,indices,hypType,call,hypDepth,view,target,result,hyp,recur⟩
    refine ⟨infos ++ [info],?_,?_,?_,?_⟩
    · simp [List.map_append,hyps,RecursiveCallInfo.hypothesis,info]
    · simp [List.map_append,calls,info]
    · simp [List.map_append,fields,info]
    · intro entry mem
      rcases List.mem_append.mp mem with old | last
      · exact aligned.extend _ _ _ entry old
      · obtain rfl := List.mem_singleton.mp last
        exact ⟨by simp [info],by simp [info,prev.domainLength],by simp [info,prev.walkedLength.1]⟩

end VLean.Core.Families
