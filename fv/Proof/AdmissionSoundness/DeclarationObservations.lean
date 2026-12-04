import Spec.Rules.DeclarationValues

set_option autoImplicit false
namespace VLean.AdmissionSoundness.QuotientPackage
open VLean.AdmissionRules

private def fields : Value → Option (RecordTag × List Cell × List Value)
  | .start t ss => some (t,ss,[])
  | .snoc entries entry => (fields entries).map fun (t,ss,xs) => (t,ss,xs ++ [entry])
  | _ => none

private theorem fieldsFold (xs : List Value) {v : Value} {t ss entries}
    (h : fields v = some (t,ss,entries)) :
    fields (xs.foldl .snoc v) = some (t,ss,entries ++ xs) := by
  induction xs generalizing v entries with
  | nil => simpa using h
  | cons x xs ih =>
    simpa using ih (v := v.snoc x) (entries := entries ++ [x]) (by simp [fields,h])

private theorem recordParts {t u : RecordTag} {a b : List Cell} {xs ys : List Value}
    (h : Value.record t a xs = Value.record u b ys) : t = u ∧ a = b ∧ xs = ys := by
  have opened (tag : RecordTag) (scalars : List Cell) (values : List Value) :
      fields (Value.record tag scalars values) = some (tag,scalars,values) := by
    simpa [Value.record] using fieldsFold values (v := .start tag scalars) (entries := []) rfl
  have eq := congrArg fields h
  simpa only [opened,Option.some.injEq,Prod.mk.injEq] using eq

theorem quotientAddressKind (d : Declaration) (k : Part) (h : d.address = memberAddress k) :
    d.kind = kind k := by
  cases d
  case quotient p =>
    have indexes := (recordParts h).2.1
    cases p <;> cases k <;> first | rfl | contradiction
  all_goals exact nomatch (recordParts h).1

private theorem firstEq (b : FamilyBlock) (h : b.value = eqBlock.value) :
    ((b.members[0]?).map FamilySpec.name).getD .anonymous = eqName := by
  have members := (recordParts h).2.2
  change b.members.map FamilySpec.value = [_] at members
  cases e : b.members with
  | nil => rw [e] at members; cases members
  | cons f fs =>
    have first := (List.cons.inj (e ▸ members)).1
    have parts := (recordParts first).2.2
    exact Value.name.inj (List.cons.inj parts).1

theorem eqAddressHeader (d : Declaration) (h : d.address = eqAddress) :
    d.name = eqName ∧ d.isPrivate = false := by
  cases d
  case member b interface role i j n u =>
    obtain ⟨_,coords,root⟩ := recordParts h
    obtain ⟨hr,rest⟩ := List.cons.inj coords
    obtain ⟨rfl,_⟩ := List.cons.inj rest
    cases role <;> try contradiction
    have equalRoot := (List.cons.inj root).1
    cases interface with
    | none => exact nomatch (recordParts equalRoot).1
    | some iface =>
      have block := (List.cons.inj (recordParts equalRoot).2.2).1
      exact ⟨firstEq b block,rfl⟩
  all_goals exact nomatch (recordParts h).1

end VLean.AdmissionSoundness.QuotientPackage
