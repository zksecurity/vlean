import Proof.Families.NestedRoseRawWitness
import Proof.Families.NestedRawChains
import Proof.CoreSoundness.RecursorConversion
import Proof.CoreSoundness.IotaWitness

/- The public Rose history starts with the actual UserList family and
adds only its public records, using the full raw certificate. -/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRose.RawAdmission
open Core Core.Admission Core.Families Core.Families.Nested CoreSoundness

def after : Context := block.published userBefore actualRoles

theorem newNames : NewNames history (.nested block) := by
  intro c hc d hd prev hp
  obtain rfl := List.mem_singleton.mp hd
  change c ∈ [_,_,_,_] at hc
  change prev ∈ [_,_,_,_] at hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hc hp
  rcases hc with rfl | rfl | rfl | rfl <;> rcases hp with rfl | rfl | rfl | rfl <;> decide

theorem reaches : Admits (.nested block :: history) after :=
  .nested TermAdmission.UserListElimination.reachesFamily newNames
    NestedRawChain.rose_unprotected rose_certificate_extension

def nilRhsOne : Expr :=
  ([Expr.pi rose (.sort one), Expr.pi children (.sort one)] ++ prefixDomains.drop 2).foldr Expr.lam (.bvar 1)

private theorem nilInstantiation : LInstS nilRhs [one] nilRhsOne := by
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .linstas_nil _
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_param

private def auxNilRow : RecursorRows.Row :=
  ⟨7,1,0,0,[one],[.zero],nilArguments,[],[],nilValue,nilValue,[rose],[],nilRhs,nilRhsOne⟩

private theorem auxRecData : after.1.recData 7 5 0 0 :=
  .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩

theorem auxNilItem : after.2.recItem 7 0 0 1 nilRhs :=
  .inr ⟨_,.tail _ (.head _),_,rfl,rfl,rfl,rfl,rfl⟩

private theorem auxConstType : after.1.constType 7 1 auxType 0 :=
  .inr ⟨rfl,_,.head _,rfl,rfl,rfl⟩

theorem auxNilFires : Red after.1 after.2 auxCall (apps nilRhsOne nilArguments) := by
  apply Recursive.deriveFull
  apply Recursive.FullRow.iota
  apply Recursive.IotaStep.red_iota _ _ auxNilRow
  · exact ⟨rfl,rfl,CoreSoundness.IotaWitness.spine 7 [one] (nilArguments ++ [nilValue]),auxRecData⟩
  · exact .inl rfl
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · intro h; cases h
  · exact CoreSoundness.IotaWitness.spine 1 [.zero] [rose]
  · exact ⟨rfl,rfl,by decide,auxNilItem,nilInstantiation,rfl⟩
  · left
    refine ⟨0,0,0,1,0,1,auxType,.app (.bvar 4) (.bvar 0),
      Example.ListFamily.formerType,.succ (.param 0),?_,?_,auxConstType,?_,?_,?_,.lp_succ _⟩
    · exact .inl (.inr ⟨_,.head _,_,rfl,rfl,rfl⟩)
    · exact .inl (.inr ⟨_,.head _,_,.head _,rfl,rfl,rfl⟩)
    · repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _
    · exact .inl (.inl VLean.TermAdmission.UserListElimination.typedFormer)
    · exact .pi_tail_step _ _ _ _ (.pi_tail_nil _)
  · exact ⟨rfl,rfl⟩

theorem auxNilReduces : Red after.1 after.2 auxCall nilBranch :=
  Recursive.baseFull (.red_trans _ _ _ auxNilFires
    (Recursive.betaChainRow (k := 4) rfl rfl) ⟨rfl,rfl⟩)


end VLean.FamilySoundness.NestedRose.RawAdmission
