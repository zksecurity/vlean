import Proof.AdmissionSoundness.DeclarationObservations
import Spec.Rules.InductiveFamily
import Spec.Rules.AdmissionStore

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.AdmissionRules

private theorem namesAndTypes (xs ys : List (ConLeche.Name × Value))
    (h : xs.flatMap (fun (n,t) => [Value.name n,t]) = ys.flatMap (fun (n,t) => [Value.name n,t])) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨n,t⟩ := x
      obtain ⟨m,u⟩ := y
      simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.cons.injEq,Value.name.injEq] at h
      rw [h.1,h.2.1,ih _ h.2.2]

private theorem familySpecUnique : Function.Injective FamilySpec.value := by
  rintro ⟨n,t,xs⟩ ⟨m,u,ys⟩ h
  have fields := (QuotientPackage.recordParts h).2.2
  obtain ⟨nm,ty,cs⟩ := List.cons.inj fields |>.imp_right List.cons.inj
  cases Value.name.inj nm
  cases ty
  cases namesAndTypes xs ys cs
  rfl

-- Equality of the member root determines the whole ordered block. Reading
-- even an absent coordinate gives the same name on both copies of a block.
private theorem blockUnique : Function.Injective FamilyBlock.value := by
  rintro ⟨u,n,fs⟩ ⟨v,m,gs⟩ h
  obtain ⟨_,counts,rows⟩ := QuotientPackage.recordParts h
  obtain ⟨rfl,rest⟩ := List.cons.inj counts
  obtain ⟨rfl,_⟩ := List.cons.inj rest
  have eq : fs = gs := (List.map_inj_right (fun _ _ h => familySpecUnique h)).mp rows
  cases eq
  rfl

private theorem sameRoot (a b : FamilyBlock) (x y : Option Value)
    (h : (match x with | none => a.value | some e => Value.record .blockInterface [] [a.value,e]) =
      (match y with | none => b.value | some e => Value.record .blockInterface [] [b.value,e])) :
    a = b := by
  cases x <;> cases y
  · exact blockUnique h
  · exact nomatch (QuotientPackage.recordParts h).1
  · exact nomatch (QuotientPackage.recordParts h).1
  · exact blockUnique (List.cons.inj (QuotientPackage.recordParts h).2.2).1

private theorem formerNameAt {x y : Declaration} {i : Cell} {root : Value}
    (a : x.address = Value.record .addrMember [0,i,0] [root])
    (b : y.address = Value.record .addrMember [0,i,0] [root]) : x.name = y.name := by
  cases x
  case member f fx fr fi fj fnm fu =>
    cases y
    case member g gx gr gi gj gnm gu =>
      obtain ⟨_,cx,ht⟩ := QuotientPackage.recordParts a
      obtain ⟨_,cy,hu⟩ := QuotientPackage.recordParts b
      have hh := (List.cons.inj ht).1.trans (List.cons.inj hu).1.symm
      cases sameRoot f g fx gx hh
      obtain ⟨xf,xt⟩ := List.cons.inj cx
      obtain ⟨yf,yt⟩ := List.cons.inj cy
      cases (List.cons.inj xt).1.trans (List.cons.inj yt).1.symm
      cases fr <;> cases gr <;> first | rfl | contradiction
    all_goals exact nomatch (QuotientPackage.recordParts b).1
  all_goals exact nomatch (QuotientPackage.recordParts a).1

private theorem parentCoordinates {s : Store} {j : Inputs s} {k c q : Cell} {xs : List Publication}
    (row : InductiveFamily s j xs) (out : (⟨1,.free,.ctorOf k c q⟩ : Publication) ∈ xs) :
    s.stored .slot c ∧ s.stored .slot k ∧ ∃ i root,
      (s.slot c).address = Value.record .addrMember [0,i,0] [root] ∧
      (s.slot k).address = Value.record .addrMember [1,i,q] [root] := by
  cases row <;> simp [MemberPublication.outputs] at out
  case ctor_parent =>
    expose_names
    obtain ⟨rfl,rfl,rfl⟩ := out
    exact ⟨‹j.read (.address c _)›.2.1,‹j.read (.address k _)›.2.1,_,_,
      ‹j.read (.address c _)›.2.2.symm.trans (by assumption),
      ‹j.read (.address k _)›.2.2.symm.trans (by assumption)⟩

-- All CtorOf observations at a public constructor agree on the parent and
-- ordinal, including observations produced independently of the family row.
theorem uniquePublicParent {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    {k c c' q q' : Cell} {xs ys : List Publication}
    (first : InductiveFamily s j xs) (atFirst : (⟨1,.free,.ctorOf k c q⟩ : Publication) ∈ xs)
    (other : InductiveFamily s j ys) (atOther : (⟨1,.free,.ctorOf k c' q'⟩ : Publication) ∈ ys)
    (pub : s.privateSlot c = false) (pub' : s.privateSlot c' = false) :
    c = c' ∧ q = q' := by
  obtain ⟨sc,_,i,root,former,ctor⟩ := parentCoordinates first atFirst
  obtain ⟨sc',_,i',root',former',ctor'⟩ := parentCoordinates other atOther
  obtain ⟨_,ids,roots⟩ := QuotientPackage.recordParts (ctor.symm.trans ctor')
  obtain ⟨rfl,_⟩ := List.cons.inj roots
  obtain ⟨rfl,tail⟩ := List.cons.inj (List.cons.inj ids).2
  exact ⟨v.publicNamesUnique c c' sc sc' pub pub' (formerNameAt former former'),(List.cons.inj tail).1⟩

end VLean.AdmissionSoundness
