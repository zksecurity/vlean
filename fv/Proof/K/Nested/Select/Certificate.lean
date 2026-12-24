import Proof.Families.NestedPublicWalkedGeneratorBridge
import Proof.Families.NestedWalkedGenRec
import Proof.K.Nested.Select.Premises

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

/-- The typing bundle of the constructor rows. -/
def rowBundle {before : Context} {groups : List SourceGroup} (roles : Roles)
    (src : Sources before groups) (p : PublicBlock) (large : Bool) : Bundle :=
  { source := before.1, stage := (ctorRowBundle roles src p).stage,
    params := (ctorRowBundle roles src p).formals, view := (ctorRowBundle roles src p).view, large }

variable {before after : Context} {groups : List SourceGroup} {roles : Roles}
  {annotations : Nat → Option Nat} {src : Sources before groups} {p : PublicBlock} {w : RelaxedWitness}

private theorem stripped (cert : RelaxedCertificate roles annotations groups before p src w after)
    (i : Nat) : (w.classes.getD i default).ctors = (w.gen.cls.getD i default).ctors := by
  have h := congrArg (·[i]?) cert.agree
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
theorem names_of_certificate (cert : RelaxedCertificate roles annotations groups before p src w after)
    (i : Nat) : (w.gen.ctors.getD i []).map (·.cv.name) =
      (w.classes.getD i default).ctors.map (·.1.name) := by
  have generated := cert.generated
  rw [pubGenWithData_eq] at generated
  obtain ⟨_, _, _, _, _, ctors, _, _⟩ :=
    FamilySoundness.NestedWalkedGenRec.pubGenWithData_spec generated
  obtain ⟨length, each⟩ := FamilySoundness.NestedWalkedGenRec.pubCtorsWith_spec ctors
  rw [stripped cert]
  rcases Nat.lt_or_ge i w.gen.cls.length with inside | beyond
  · rw [(each i inside).1, List.map_map]
    rfl
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none beyond,
      List.getElem?_eq_none (by rw [length]; exact beyond)]
    rfl

/-- The constructors of a class with a recursor record have distinct names. -/
theorem distinct_of_record (cert : RelaxedCertificate roles annotations groups before p src w after)
    {i : Nat} (record : i ∈ w.read.recCls) : ((w.classes.getD i default).ctors.map (·.1.name)).Nodup := by
  obtain ⟨r, small, at'⟩ := List.getElem_of_mem record
  have inside : r < (shape p w.sort).recs.length := cert.records ▸ small
  have shapes := cert.ruleShapes r _ i (List.getElem?_eq_getElem inside)
    (at' ▸ List.getElem?_eq_getElem small)
  have names := congrArg (List.map Prod.fst) shapes
  simp only [List.map_map, Function.comp_def] at names
  rw [← names]
  obtain ⟨⟨x, j⟩, mem, same⟩ := List.mem_map.mp (List.getElem_mem inside)
  have among : x ∈ p.recursors := (List.mem_zipIdx' mem).2 ▸ List.getElem_mem _
  rw [← same]
  simp only [List.map_map, Function.comp_def]
  have keys := (cert.ruleKeys x among).map (f := indexNames.constant)
    (fun _ _ h => (ConLeche.Name.num.inj h).2)
  simpa only [List.map_map, Function.comp_def] using keys

/-- The certificate gives the facts which the row rules use about the
generator input, once every class has a recursor record. -/
theorem generator_of_certificate
    (cert : RelaxedCertificate roles annotations groups before p src w after)
    (covered : ∀ i < w.classes.length, i ∈ w.read.recCls) :
    Generator (certificateHeader p w) w.gen where
  agree := cert.agree
  ctors := names_of_certificate cert
  distinct i := by
    rw [names_of_certificate cert]
    rcases Nat.lt_or_ge i w.classes.length with inside | beyond
    · exact distinct_of_record cert (covered i inside)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none beyond]
      exact List.nodup_nil
  kinds := cert.kinds

end VLean.K.Nested.Select
