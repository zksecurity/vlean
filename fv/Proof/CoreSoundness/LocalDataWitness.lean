import Proof.CoreSoundness.ErasedRows
import Proof.CoreSoundness.LocalPinWitness
import Proof.CoreSoundness.LocalData
import Proof.CoreSoundness.RuleObservations

set_option autoImplicit false
namespace VLean.CoreSoundness.Locality
open VLean.Core
open Examples (recEnv rowDeclarations typeSort propSort identity)

private def rowEnv : Environment := { recEnv with
  kind := fun c => if c = 9 then .ctorSlot else recEnv.kind c }

private def twoSources : Environment := { rowEnv with
  kind := fun c => if c = 13 then .recursorSlot else if c = 11 then .ctorSlot else rowEnv.kind c
  constType := fun c n t p => rowEnv.constType c n t p ∨
    (c = 8 ∧ n = 0 ∧ t = .pi typeSort (.pi typeSort typeSort) ∧ p = 2) ∨
    (c = 10 ∧ n = 0 ∧ t = typeSort ∧ p = 2)
  recData := fun c n i p => rowEnv.recData c n i p ∨ (c = 13 ∧ n = 1 ∧ i = 0 ∧ p = 3) }

private def twoTables : RecursorRows.Declarations := { rowDeclarations with
  ctorOf := fun k c j => rowDeclarations.ctorOf k c j ∨ (k = 11 ∧ c = 12 ∧ j = 0)
  ctorData := fun k np nf q => rowDeclarations.ctorData k np nf q ∨ (k = 11 ∧ np = 0 ∧ nf = 1 ∧ q = 3)
  indData := fun c np ni nc rf => rowDeclarations.indData c np ni nc rf ∨ (c = 12 ∧ np = 0 ∧ ni = 0 ∧ nc = 1 ∧ rf = 0)
  isInd := fun c => rowDeclarations.isInd c || c == 12
  recItem := fun r j nf k rhs => rowDeclarations.recItem r j nf k rhs ∨
    (r = 13 ∧ j = 0 ∧ nf = 1 ∧ k = 11 ∧ rhs = identity) }

private theorem blockClosed : Closed twoSources twoTables (· < 11) := by
  constructor
  · constructor
    · rintro _ _ _ _ _ ((⟨_,_,rfl,_⟩ | ⟨_,_,rfl,_⟩) | ⟨_,_,rfl,_⟩ | ⟨_,_,rfl,_⟩) <;> trivial
    · rintro _ _ _ _ ⟨_,rfl,_⟩; trivial
    · intro c n t p pin _
      simp [ImplicitPin,twoSources,rowEnv,Examples.recEnv,Examples.env] at pin
  · rintro _ _ _ (⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩) <;> decide
  · rintro _ _ _ _ _ _ (⟨_,_,_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩) <;> exact ⟨trivial,trivial⟩

theorem twoBlocks :
    ∃ (s : Environment) (ds : RecursorRows.Declarations),
      let keep := fun c : Nat => c < 11
      let major := Expr.app (.const 9 []) Examples.propSort
      let call := Expr.app (.app (.const 8 []) Examples.typeSort) major
      let out := Expr.app (.app Examples.identity Examples.typeSort) Examples.propSort
      Locality.Closed s ds keep ∧
      ds.ctorOf 9 10 0 ∧ ds.recItem 8 0 1 9 Examples.identity ∧
      ds.ctorOf 11 12 0 ∧ ds.recItem 13 0 1 11 Examples.identity ∧
      ¬(Locality.tables ds keep).ctorOf 11 12 0 ∧
      ¬(Locality.tables ds keep).recItem 13 0 1 11 Examples.identity ∧
      Recursive.UsesIota s ds .ordinary call out ∧
      Core.Red (Locality.source s keep) (Locality.tables ds keep) call out := by
  let major := Expr.app (.const 9 []) propSort
  let call := Expr.app (.app (.const 8 []) typeSort) major
  let out := Expr.app (.app identity typeSort) propSort
  let w : RecursorRows.Row := ⟨8,9,2,0,[],[],[typeSort],[],[],major,major,[],[propSort],identity,identity⟩
  have item : twoTables.recItem 8 0 1 9 identity := .inl ⟨rfl,rfl,rfl,rfl,rfl⟩
  have row : Recursive.IotaStep twoSources twoTables (fun _ => False) .ordinary call out := by
    apply Recursive.IotaStep.red_iota _ _ w _ (.inl rfl) ⟨rfl,rfl,rfl,rfl⟩ (by change 0 = 15 → _; intro h; contradiction)
      (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h))) _ ?_ ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl,.spine_app _ _ _ [typeSort] (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h))),
        .inl ⟨rfl,rfl,rfl,rfl⟩⟩
    · exact ⟨rfl,rfl,by decide,item,.linsts_skip _ _ rfl rfl,rfl⟩
    · apply Or.inl
      have recType : twoSources.constType 8 0 (.pi typeSort (.pi typeSort typeSort)) 2 :=
        .inr (.inl ⟨rfl,rfl,rfl,rfl⟩)
      have formerType : twoSources.constType 10 0 typeSort 2 :=
        .inr (.inr ⟨rfl,rfl,rfl,rfl⟩)
      exact ⟨10,0,2,0,2,0,_,_,_,.succ .zero,.inl ⟨rfl,rfl,rfl⟩,
        .inl ⟨rfl,rfl,rfl,rfl⟩,recType,by repeat constructor,formerType,by constructor,Pos.lp_succ _⟩
  have der : Core.Red twoSources twoTables call out := .step _ (.iota row) (fun _ h => h.elim)
  refine ⟨twoSources,twoTables,blockClosed,.inl ⟨rfl,rfl,rfl⟩,item,.inr ⟨rfl,rfl,rfl⟩,
    .inr ⟨rfl,rfl,rfl,rfl,rfl⟩,fun h => (by decide : ¬11 < 11) h.1,fun h => (by decide : ¬13 < 11) h.1,
    ⟨fun _ => False,row,fun _ h => h.elim⟩,(replayChecked blockClosed (fun _ h => h) der ?_).2⟩
  exact ⟨⟨(by decide : 8 < 11),trivial⟩,(by decide : 9 < 11),trivial⟩

end VLean.CoreSoundness.Locality
