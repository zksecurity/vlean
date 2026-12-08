import Proof.CoreSoundness.LocalDataWitness
import Proof.CoreSoundness.LocalWitness
import Proof.CoreSoundness.RuleObservations

set_option autoImplicit false
namespace VLean.CoreSoundness
open VLean.Core

theorem baseLocality (s : Environment) (keep available : Nat → Prop)
    (closed : Locality.ClosedBase s keep) (included : ∀ i, keep i → available i)
    (f : Core.Recursive.Fact) (subjects : Locality.Subjects keep f) :
    (Recursive.Base s f → Locality.Output keep f ∧ Recursive.Base (Locality.source s available) f) := by
  intro h
  obtain ⟨out,sliced⟩ := Locality.replayBaseTree s keep available true closed included
    (h.mapRows Recursive.schemaBaseRow) subjects
  exact ⟨out,sliced.mapRows Recursive.concreteBaseRow⟩

theorem localityWitness :
    ∃ (s : Environment) (keep : Nat → Prop),
      s.kind 0 = .axiomSlot ∧ s.kind 1 = .axiomSlot ∧ s.kind 2 = .definition ∧
      s.constType 0 0 (.sort .zero) 1 ∧ s.constType 1 0 (.sort .zero) 2 ∧
      s.constType 2 0 (.sort .zero) 3 ∧ s.constValue 2 (.const 0 []) 3 ∧
      keep 0 ∧ ¬keep 1 ∧ keep 2 ∧ Locality.Closed s RecursorRows.emptyDeclarations keep ∧
      (∀ n t p, ¬(Locality.source s keep).constType 1 n t p) ∧
      Core.Red s RecursorRows.emptyDeclarations (.const 2 []) (.const 0 []) ∧
      Core.Red (Locality.source s keep) (Locality.tables RecursorRows.emptyDeclarations keep)
        (.const 2 []) (.const 0 []) := by
  exact Locality.twoAxioms

theorem literalLocalityCounterexample :
    let s := Examples.natConstructorEnv
    let ds := RecursorRows.emptyDeclarations
    let e := Expr.natLit 0
    let t := Expr.const 0 []
    let keep := fun c : Nat => c ≠ 1
    Locality.Kept keep e ∧ Locality.Kept keep t ∧
      s.natCtorAddress 1 = some false ∧ s.constType 1 0 t 1 ∧
      Core.Check s ds e t ∧ ¬Core.Check (Locality.source s keep) (Locality.tables ds keep) e t := by
  obtain ⟨a,b,c,d,e,f,_,_⟩ := Locality.literalRead
  exact ⟨a,b,c,d,e,f⟩

theorem coreLocality (s : Environment) (ds : RecursorRows.Declarations) (keep available : Nat → Prop)
    (closed : Locality.Closed s ds keep) (included : ∀ i, keep i → available i)
    (f : Core.Recursive.Fact) (subjects : Locality.Subjects keep f) :
    (Recursive.Full s ds f → Locality.Output keep f ∧
      Recursive.Full (Locality.source s available) (Locality.tables ds available) f) := by
  exact fun h => Locality.replayChecked closed included h subjects

theorem pinLocality (s : Environment) (ds : RecursorRows.Declarations) (eligible : Nat → Bool)
    (keep available : Nat → Prop) (closed : Locality.Closed (Locality.pinSource s eligible) ds keep) (included : ∀ i, keep i → available i)
    (f : Core.Recursive.Fact) (subjects : Locality.Subjects keep f) :
    (Locality.PinTree s ds eligible f → Locality.Output keep f ∧
      Locality.PinTree (Locality.source s available) (Locality.tables ds available) eligible f ∧
      Recursive.Full (Locality.source s available) (Locality.tables ds available) f) := by
  exact fun h => Locality.replayPins closed included h subjects

theorem pinLocalityWitness :
    ∃ (s : Environment) (keep : Nat → Prop) (eligible : Nat → Bool),
      Locality.Closed (Locality.pinSource s eligible) RecursorRows.emptyDeclarations keep ∧
      (∀ c, eligible c = true → keep c) ∧
      s.stringAddress 3 = some .stringType ∧ s.constType 3 0 (.sort (.succ .zero)) 2 ∧
      ¬keep 3 ∧ ¬Locality.ClosedBase s keep ∧
      ¬Locality.PinTree s RecursorRows.emptyDeclarations eligible (.check (.strLit "") (.const 3 [])) ∧
      Locality.PinTree s RecursorRows.emptyDeclarations eligible (.check (.natLit 0) (.const 0 [])) ∧
      Core.Check (Locality.source s keep) (Locality.tables RecursorRows.emptyDeclarations keep)
        (.natLit 0) (.const 0 []) ∧
      Locality.PinTree s RecursorRows.emptyDeclarations (fun c => c == 1)
        (.red (.app (.const 2 []) (.natLit 1)) (.natLit 2)) := by
  exact Locality.unusedPin

theorem implicitPinsKept (s : Environment) (eligible : Nat → Bool) (keep : Nat → Prop)
    (included : ∀ c, eligible c = true → keep c) (c n : Nat)
    (pin : Locality.ImplicitPin (Locality.pinSource s eligible) c n) : keep c := by
  exact included c (Locality.pinTest.mp pin).1

theorem recursorLocalityWitness :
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
  exact Locality.twoBlocks

end VLean.CoreSoundness
