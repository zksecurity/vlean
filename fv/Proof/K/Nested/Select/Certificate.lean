import Proof.K.Nested.ConstructorNames
import Proof.Families.NestedPublicWalkedGeneratorBridge
import Proof.Families.NestedWalkedGenRec
import Proof.K.Nested.Select.Premises
import Proof.K.Nested.Typing.Bundle

/-! The generator facts `Generator` of a relaxed certificate, at the header
and the constructor-row bundle which the certificate fixes. -/

set_option autoImplicit false
namespace VLean.K.Nested.Select
open Core.Families Core.Families.Nested
open Core.Families.Nested.PublicCheck
open Infer (Bundle)
open Apart (Header)

/-- The header of a public block with its witness. -/
def certificateHeader (p : PublicBlock) (w : RelaxedWitness) : Header :=
  ⟨shape p w.sort, (shape p w.sort).formers.map (·.type), w.params, w.classes⟩

/-- The inference family's record of the constructor-row bundle. -/
abbrev rowBundle {before : Context} {groups : List SourceGroup} (roles : Roles)
    (src : Sources before groups) (p : PublicBlock) : Bundle :=
  Typing.inferenceBundle before.1 p.original.large (ctorRowBundle roles src p)

variable {before after : Context} {groups : List SourceGroup} {roles : Roles}
  {annotations : Nat → Option Nat} {src : Sources before groups} {p : PublicBlock} {w : RelaxedWitness}

private theorem stripped (agree : w.classes.map stripM = w.gen.cls.map stripM)
    (i : Nat) : (w.classes.getD i default).ctors = (w.gen.cls.getD i default).ctors := by
  have h := congrArg (·[i]?) agree
  simp only [List.getElem?_map] at h
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  match left : w.classes[i]?, right : w.gen.cls[i]? with
  | none, none => rfl
  | none, some _ => rw [left, right] at h; cases h
  | some _, none => rw [left, right] at h; cases h
  | some M, some N =>
    rw [left, right] at h
    have same : stripM M = stripM N := Option.some.inj h
    change (stripM M).ctors = (stripM N).ctors
    rw [same]

/-- The walked constructors have the names of the class constructors. -/
theorem names_of_generation {fe : ConLeche.FEnv}
    (generated : pubGenWithData fe (shape p w.sort) w.params w.read w.data = some w.gen)
    (agree : w.classes.map stripM = w.gen.cls.map stripM)
    (i : Nat) : (w.gen.ctors.getD i []).map (·.cv.name) =
      (w.classes.getD i default).ctors.map (·.1.name) := by
  rw [pubGenWithData_eq] at generated
  obtain ⟨_, _, _, _, _, ctors, _, _⟩ :=
    FamilySoundness.NestedWalkedGenRec.pubGenWithData_spec generated
  obtain ⟨length, each⟩ := FamilySoundness.NestedWalkedGenRec.pubCtorsWith_spec ctors
  rw [stripped agree]
  rcases Nat.lt_or_ge i w.gen.cls.length with inside | beyond
  · rw [(each i inside).1, List.map_map]
    rfl
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none beyond,
      List.getElem?_eq_none (by rw [length]; exact beyond)]
    rfl

theorem names_of_certificate (cert : RelaxedCertificate roles annotations groups before p src w after)
    (i : Nat) : (w.gen.ctors.getD i []).map (·.cv.name) =
      (w.classes.getD i default).ctors.map (·.1.name) :=
  names_of_generation cert.generated cert.agree i

/-- Constructor selection only needs the original indices, literal readings of
the classes, and facts about generation. It can therefore be used in the walks
before constructing a certificate or checking any of its recursor rules. -/
theorem generator_of_classes
    (distinct : (p.constants.map (·.index)).Nodup) (classes : ClassLiterals src p w)
    (generated : pubGenWithData (ConLeche.mkFEnv src.environment) (shape p w.sort)
      w.params w.read w.data = some w.gen)
    (agree : w.classes.map stripM = w.gen.cls.map stripM)
    (kinds : ∀ i, ∀ x ∈ w.gen.ctors.getD i [], x.kinds.length = x.nF) :
    Generator (certificateHeader p w) w.gen where
  agree := agree
  ctors := names_of_generation generated agree
  distinct i := by
    rw [names_of_generation generated agree, List.getD_eq_getElem?_getD]
    cases hit : w.classes[i]? with
    | none => exact List.nodup_nil
    | some M => exact classes.distinct distinct hit
  kinds := kinds

theorem generator_of_certificate
    (cert : RelaxedCertificate roles annotations groups before p src w after) :
    Generator (certificateHeader p w) w.gen :=
  generator_of_classes cert.fresh.1 (ClassLiterals.of_tables cert.classCount cert.classes)
    cert.generated cert.agree cert.kinds

end VLean.K.Nested.Select
