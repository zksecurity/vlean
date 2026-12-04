import Proof.CoreSoundness.LocalIota

set_option autoImplicit false
namespace VLean.CoreSoundness.Locality
open VLean.Core VLean.Core.QuotientRows
open VLean.Core.Recursive (Fact)
variable {s : Environment} {ds : RecursorRows.Declarations} {K A : Nat → Prop} {P : Fact → Prop}

private theorem parameters {w : Row} (ps : All K w.prefix) (cs : All K w.ctorArgs)
    (h : Parameters (Core.Recursive.DefEq P) w) : Parameters (Core.Recursive.DefEq (Filter K P)) w := by
  obtain ⟨a,b,r,r',ha,hb,ab,hr,hr',rr⟩ := h
  exact ⟨a,b,r,r',ha,hb,fun diff => ⟨ab diff,getKept ps ha,getKept cs hb⟩,hr,hr',
    fun diff => ⟨rr diff,getKept ps hr,getKept cs hr'⟩⟩

private structure QuotCall (K : Nat → Prop) (w : Row) : Prop where
  elim : K w.elim
  ctor : K w.ctor
  args : All K w.prefix
  ctorArgs : All K w.ctorArgs
  x : Kept K w.x

private theorem fire {e out : Expr} {w : Row} {us : List Level} {n : Nat}
    (prod : Produces K P) (ke : Kept K e) (h : Fire (Core.Recursive.Red P) w us n e out) :
    QuotCall K w ∧ Kept K out ∧ Fire (Core.Recursive.Red (Filter K P)) w us n e out := by
  obtain ⟨sp,len,args,fn,step,ctor,nc,x,output⟩ := h
  obtain ⟨kr,all⟩ := spineKept sp ke
  rw [args] at all
  obtain ⟨left,kt⟩ := allAppend.mp all
  obtain ⟨ps,major⟩ := allAppend.mp left
  have km := major w.major (by simp)
  obtain ⟨kc,cs⟩ := spineKept ctor (optionalOut prod step km)
  have kx := getKept cs x
  exact ⟨⟨kr,kc,ps,cs,kx⟩,output ▸ (foldKept _ _).mpr ⟨⟨getKept ps fn,kx⟩,kt⟩,
    sp,len,args,fn,opt step km,ctor,nc,x,output⟩

private theorem head {c p : Nat} {m : QuotPin} (hc : A c) (h : Head s c p m) : Head (source s A) c p m :=
  ⟨h.1,h.2.1,hc,h.2.2⟩

theorem quotient (checked : Bool) (sub : ∀ i, K i → A i) (prod : Produces K P)
    {kind : QuotPin} {e out : Expr} (ke : Kept K e)
    (row : ReductionWith (policy checked s ds P).representative s (Core.Recursive.Red P) (Core.Recursive.DefEq P) kind e out) :
    Kept K out ∧ ReductionWith (policy checked (source s A) (tables ds A) (Filter K P)).representative
      (source s A) (Core.Recursive.Red (Filter K P)) (Core.Recursive.DefEq (Filter K P)) kind e out := by
  cases row with
  | red_quot_ind w e out rh ch ar lv ps f closed =>
    obtain ⟨call,ko,f'⟩ := fire prod ke f
    exact ⟨ko,.red_quot_ind _ _ _ (head (sub _ call.elim) rh) (head (sub _ call.ctor) ch) ar lv
      (parameters call.args call.ctorArgs ps) f' closed⟩
  | red_quot_lift w u v e out rh ch ar lv ps f rep closed =>
    obtain ⟨call,ko,f'⟩ := fire prod ke f
    refine ⟨ko,.red_quot_lift _ _ _ _ _ (head (sub _ call.elim) rh) (head (sub _ call.ctor) ch)
      ar lv (parameters call.args call.ctorArgs ps) f' ?_ closed⟩
    cases checked
    · trivial
    · rcases rep with pos | ⟨a,t,get,check,eq⟩
      · exact .inl pos
      · exact .inr ⟨a,t,get,⟨check,call.x⟩,fun diff => by
          obtain ⟨m,cmp⟩ := eq diff
          exact ⟨m,cmp,checkOut prod check call.x,getKept call.args get⟩⟩

end VLean.CoreSoundness.Locality
