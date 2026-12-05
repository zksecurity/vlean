/-
A closed set of constants supports replay of term derivations in any larger
slice. The pin variant filters only implicitly selected reserved reads.
These rules speak about term support and supplied eligibility, not about
batch imports, digest comparisons, or whether circuit axiom sets satisfy
the closure hypotheses. The witnesses exercise replay and the pin boundary.
There is no independent Rust correspondence claim. These are the term rules
mirrored in Spec/Rules by inspection of Rust PR #62 at e26f0ca3. verify.py
checks the statements with comparator.
-/
import Spec.CoreLocality.Slices
import Spec.CoreExamples.StandaloneExamples
import Spec.CoreExamples.Examples

set_option autoImplicit false
namespace VLean.CoreSoundness
open VLean.Core

-- The slice may retain more than the dependency-closed set.
theorem coreLocality (s : Environment) (ds : RecursorRows.Declarations) (keep available : Nat → Prop)
    (closed : Locality.Closed s ds keep) (included : ∀ i, keep i → available i)
    (f : Core.Recursive.Fact) (subjects : Locality.Subjects keep f) :
    (Recursive.Full s ds f → Locality.Output keep f ∧
      Recursive.Full (Locality.source s available) (Locality.tables ds available) f) := by
  sorry

-- Any slice containing the kept constants can replay the base derivation at its
-- original providers. Reduction and typing also certify the constants of their output.
theorem baseLocality (s : Environment) (keep available : Nat → Prop)
    (closed : Locality.ClosedBase s keep) (included : ∀ i, keep i → available i)
    (f : Core.Recursive.Fact) (subjects : Locality.Subjects keep f) :
    (Recursive.Base s f → Locality.Output keep f ∧ Recursive.Base (Locality.source s available) f) := by
  sorry

-- A producer can instead establish eligibility at each address-selected read.
-- A pin which never fires places no obligation on keep.
theorem pinLocality (s : Environment) (ds : RecursorRows.Declarations) (eligible : Nat → Bool)
    (keep available : Nat → Prop) (closed : Locality.Closed (Locality.pinSource s eligible) ds keep) (included : ∀ i, keep i → available i)
    (f : Core.Recursive.Fact) (subjects : Locality.Subjects keep f) :
    (Locality.PinTree s ds eligible f → Locality.Output keep f ∧
      Locality.PinTree (Locality.source s available) (Locality.tables ds available) eligible f ∧
      Recursive.Full (Locality.source s available) (Locality.tables ds available) f) := by
  sorry

-- Empty-set eligibility suffices for the pin clause of the masked source.
theorem implicitPinsKept (s : Environment) (eligible : Nat → Bool) (keep : Nat → Prop)
    (included : ∀ c, eligible c = true → keep c) (c n : Nat)
    (pin : Locality.ImplicitPin (Locality.pinSource s eligible) c n) : keep c := by
  sorry

-- Two separate axiom providers and a definition whose body is the first axiom.
-- The definition still unfolds after the second axiom provider is removed.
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
  sorry

-- The zero literal has empty syntactic support. Even keeping its reported type
-- cannot replay Check if the zero constructor provider is dropped.
theorem literalLocalityCounterexample :
    let s := Examples.natConstructorEnv
    let ds := RecursorRows.emptyDeclarations
    let e := Expr.natLit 0
    let t := Expr.const 0 []
    let keep := fun c : Nat => c ≠ 1
    Locality.Kept keep e ∧ Locality.Kept keep t ∧
      s.natCtorAddress 1 = some false ∧ s.constType 1 0 t 1 ∧
      Core.Check s ds e t ∧ ¬Core.Check (Locality.source s keep) (Locality.tables ds keep) e t := by
  sorry

-- The Nat package can type a literal while an ineligible String pin is outside
-- the slice. The same source fails the sufficient source-wide pin condition.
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
  sorry

-- Two declaration blocks have distinct constructor and recursor publications.
-- The first recursor still fires after the second block is removed.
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
  sorry

end VLean.CoreSoundness
