import Proof.CoreSoundness.LocalQuotient

set_option autoImplicit false
namespace VLean.CoreSoundness.Locality
open VLean.Core VLean.Core.RecursorRows
open VLean.Core.Recursive (Fact)
variable {s : Environment} {ds : Declarations} {K A : Nat → Prop} {P : Fact → Prop}

private theorem major {w m maj : Expr} {r : Nat} (sub : ∀ i, K i → A i) (prod : Produces K P) (kw : Kept K w)
    (h : Major s (Core.Recursive.buses ds P) w m maj r) : K r ∧ Kept K maj ∧ Kept K m ∧
    Major (source s A) (Core.Recursive.buses (tables ds A) (Filter K P)) w m maj r := by
  obtain ⟨lb,us,args,ps,is,ts,p,sp,kind,privateSlot,rd,split,step⟩ := h
  obtain ⟨kr,all⟩ := spineKept sp kw
  rw [split] at all
  have km := all maj (by simp)
  exact ⟨kr,km,optionalOut prod step km,lb,us,args,ps,is,ts,p,sp,kind,privateSlot,⟨sub _ kr,rd⟩,split,opt step km⟩

private theorem family {maj f : Expr} {c np ni nc rf : Nat} (sub : ∀ i, K i → A i) (prod : Produces K P)
    (km : Kept K maj) (h : Family s ds (Core.Recursive.buses ds P) maj f c np ni nc rf) :
    K c ∧ Kept K f ∧ Family (source s A) (tables ds A) (Core.Recursive.buses (tables ds A) (Filter K P)) maj f c np ni nc rf := by
  obtain ⟨t,us,args,it,step,sp,ind,pub,decl⟩ := h
  have kt := inferOut prod it km
  have kf := optionalOut prod step kt
  have ki := (spineKept sp kf).1
  exact ⟨ki,kf,t,us,args,⟨it,km⟩,opt step kt,sp,ind,pub,sub _ ki,decl⟩

theorem guards (cl : Closed s ds K) (sub : ∀ i, K i → A i) (prod : Produces K P)
    {w : Expr} {b : Bool} (kw : Kept K w) (row : Guard s ds (Core.Recursive.buses ds P) w b) :
    Guard (source s A) (tables ds A) (Core.Recursive.buses (tables ds A) (Filter K P)) w b := by
  obtain ⟨kind,h⟩ := row
  refine ⟨kind,?_⟩
  cases h with
  | stuck_rec w m maj f r ind np ni nc rf pre stuck ty many =>
    obtain ⟨_,km,kn,pr⟩ := major sub prod kw pre
    exact .stuck_rec _ _ _ _ _ _ _ _ _ _ pr ⟨stuck,kn⟩ (family sub prod km ty).2.2 many
  | stuck_rec_one w m maj f sort sortL r ind np ni k nf q rf pre stuck ty ord pub cd fields it unused step prop =>
    obtain ⟨_,km,kn,pr⟩ := major sub prod kw pre
    obtain ⟨ki,kf,fam⟩ := family sub prod km ty
    have kk := (cl.family _ _ _ ord).mpr ki
    refine .stuck_rec_one _ _ _ _ _ _ _ _ _ _ _ _ _ _ pr ⟨stuck,kn⟩ fam ⟨sub _ kk,sub _ ki,ord⟩ pub
      ⟨sub _ kk,cd⟩ fields (fun enabled => ⟨it enabled,kf⟩) unused ?_ prop
    apply optIfRead step
    intro ne
    by_cases active : ni = 0 ∧ rf = 0
    · exact inferOut prod (it active) kf
    · exact (ne (unused active)).elim
  | stuck_rec_opaque w m maj head r np p args k thm pre stuck isK isThm sp th =>
    obtain ⟨kr,_,kn,pr⟩ := major sub prod kw pre
    exact .stuck_rec_opaque _ _ _ _ _ _ _ _ _ _ pr (fun on => ⟨stuck on,kn⟩)
      (fun on => ⟨sub _ kr,isK on⟩) isThm sp th

end VLean.CoreSoundness.Locality
