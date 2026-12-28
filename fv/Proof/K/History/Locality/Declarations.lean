import Proof.CoreSoundness.LocalFull
import Proof.K.History.Locality.Agreement

/- Projection, structure, iota, quotient and guard rows over an agreeing target. -/
set_option autoImplicit false
namespace VLean.K.History.Locality
open VLean.Core
open VLean.Core.Recursive (Fact)
open VLean.CoreSoundness.Locality

variable {s t : Environment} {ds dt : RecursorRows.Declarations} {K : Nat → Prop} {P : Fact → Prop}

theorem Retained.optional (kept : Retained K P) {a b : Expr} (h : a = b ∨ P (.red a b))
    (k : Kept K a) : Kept K b := by
  rcases h with rfl | h
  · exact k
  · exact (kept _ h).2

theorem Agreement.typeRow (ag : Agreement s ds t dt K) {typing infer red : Expr → Expr → Prop}
    {c i : Nat} {x out : Expr}
    (h : ProjectionRows.TypeRow (source s K) (tables ds K).toDeclarations typing infer red c i x out) :
    ProjectionRows.TypeRow t dt.toDeclarations typing infer red c i x out := by
  obtain ⟨ty,f,kt,shift,k,nf,q,rf,us,ps,is,fs,arity,ix,⟨kk,kc,ord⟩,sp,len,lu,xt,step,ind,cd,kty,res,
    nil,ft,p,count,u,fty,guard⟩ := h
  exact ⟨ty,f,kt,shift,k,nf,q,rf,us,ps,is,fs,arity.trans (ag.universeCount c kc).symm,ix,
    ag.ctorOf _ _ _ kk kc ord,sp,len,lu,xt,step,ag.indData _ _ _ _ _ kc ind.2,ag.ctorData _ _ _ _ kk cd.2,
    ag.constType _ _ _ _ kk kty.2,res,nil,ft,p,count,u,ag.constType _ _ _ _ kc fty.2,guard⟩

theorem Agreement.fieldRow (ag : Agreement s ds t dt K) {c i : Nat} {e out : Expr}
    (h : ProjectionRows.FieldRow (tables ds K).toDeclarations c i e out) :
    ProjectionRows.FieldRow dt.toDeclarations c i e out := by
  obtain ⟨k,np,nf,j,q,us,args,cd,bound,⟨kk,kc,ord⟩,sp,get,j0,⟨rf,idata⟩,sat,arity⟩ := h
  exact ⟨k,np,nf,j,q,us,args,ag.ctorData _ _ _ _ kk cd.2,bound,ag.ctorOf _ _ _ kk kc ord,sp,get,
    j0,⟨rf,ag.indData _ _ _ _ _ kc idata.2⟩,sat,arity.trans (ag.universeCount c kc).symm⟩

theorem Agreement.projection (ag : Agreement s ds t dt K) {red : Expr → Expr → Prop}
    {expand : String → Expr → Prop} {kind : ProjectionRows.ReductionKind} {e out : Expr}
    (h : ProjectionRows.Reduction (tables ds K).toDeclarations red expand kind e out) :
    ProjectionRows.Reduction dt.toDeclarations red expand kind e out := by
  cases h with
  | red_proj _ _ _ _ _ step row closed => exact .red_proj _ _ _ _ _ step (ag.fieldRow row) closed
  | red_proj_string _ _ _ _ _ _ _ lit exp step row closed =>
    exact .red_proj_string _ _ _ _ _ _ _ lit exp step (ag.fieldRow row) closed

theorem Agreement.constructor (ag : Agreement s ds t dt K) {b : Expr} {ind k : Nat} {us : List Level}
    {ps fs : List Expr} (h : StructureRows.Constructor (tables ds K).toDeclarations b ind k us ps fs) :
    StructureRows.Constructor dt.toDeclarations b ind k us ps fs := by
  obtain ⟨sp,⟨kk,kc,ord⟩,data,q,count⟩ := h
  exact ⟨sp,ag.ctorOf _ _ _ kk kc ord,ag.indData _ _ _ _ _ kc data.2,q,ag.ctorData _ _ _ _ kk count.2⟩

theorem Agreement.etaExpansion (ag : Agreement s ds t dt K) {eq : Expr → Expr → Bool → Prop}
    {infer red : Expr → Expr → Prop} {a b : Expr}
    (h : StructureRows.EtaExpansion (tables ds K).toDeclarations eq infer red a b) :
    StructureRows.EtaExpansion dt.toDeclarations eq infer red a b := by
  cases h with
  | eta_major ty f ind k us ps fs ctor head type step projs data arity =>
    exact .eta_major _ _ _ _ _ _ _ _ _ (ag.constructor ctor) head type step projs data
      (arity.trans (ag.universeCount ind ctor.2.1.2.1).symm)

theorem Agreement.deltaFree (ag : Agreement s ds t dt K) {e : Expr} (k : Kept K e)
    (h : StructureRows.DeltaFree (source s K) e) : StructureRows.DeltaFree t e := by
  obtain ⟨head,args,sp,free⟩ := h
  exact ⟨head,args,sp,ag.deltaFreeHead (spineKept sp k).1 free⟩

theorem Agreement.structureEq (ag : Agreement s ds t dt K) {kind : StructureRows.EqualityKind}
    {a b : Expr} {mode : Bool} (ka : Kept K a) (kb : Kept K b)
    (h : Core.Recursive.StructureStep (source s K) (tables ds K).toDeclarations P kind a b mode) :
    Core.Recursive.StructureStep t dt.toDeclarations P kind a b mode := by
  cases h with
  | defeq_struct _ _ ta tb ind k us ps fs strict mode head ctor lt rt eq fields ln rn cond output =>
    obtain ⟨f,vs,qs,step,sp,arity,levels,values⟩ := cond
    exact .defeq_struct _ _ _ _ _ _ _ _ _ _ _ (ag.deltaFree ka head) (ag.constructor ctor) lt rt eq
      fields ln rn ⟨f,vs,qs,step,sp,arity.trans (ag.universeCount ind ctor.2.1.2.1).symm,levels,values⟩ output
  | defeq_unit _ _ ty f other ind k q us ps strict mode lh rh ar hd ord it step decl data ir eq ln rn cond output =>
    obtain ⟨kk,kc,ord⟩ := ord
    exact .defeq_unit _ _ _ _ _ _ _ _ _ _ _ _ (ag.deltaFree ka lh) (ag.deltaFree kb rh)
      ((ag.universeCount ind kc).trans ar) hd (ag.ctorOf _ _ _ kk kc ord) it step
      (ag.indData _ _ _ _ _ kc decl.2) (ag.ctorData _ _ _ _ kk data.2) ir eq ln rn cond output

section Iota
open RecursorRows

private theorem prefixRow (ag : Agreement s ds t dt K) {e : Expr} {w : Row}
    (h : Prefix (source s K) (tables ds K) e w) : Prefix t dt e w := by
  obtain ⟨kind,levels,sp,kr,data⟩ := h
  exact ⟨(ag.kind _ kr).trans kind,levels.trans (ag.universeCount _ kr).symm,sp,ag.recData _ _ _ _ kr data⟩

private theorem publicRow (ag : Agreement s ds t dt K) (cl : Closed s ds K) {w : Row} {out : Expr}
    (h : Public (source s K) (tables ds K) w) (fire : Fire (tables ds K) w out) : Public t dt w := by
  obtain ⟨_,_,_,⟨kr,kk,item⟩,_⟩ := fire
  exact ⟨(ag.kind _ kk).trans h.1,(ag.slotPrivate _ kr).trans h.2.1,(ag.slotPrivate _ kk).trans h.2.2.1,
    (ag.exprPrivate _ (cl.rhs _ _ _ _ _ kr item)).trans h.2.2.2⟩

private theorem fireRow (ag : Agreement s ds t dt K) {w : Row} {out : Expr}
    (h : Fire (tables ds K) w out) : Fire dt w out := by
  obtain ⟨lb,fb,lp,⟨kr,kk,item⟩,lu,eq⟩ := h
  exact ⟨lb,fb,(ag.universeCount _ kr).symm ▸ lp,ag.recItem _ _ _ _ _ kr kk item,lu,eq⟩

private theorem firing (ag : Agreement s ds t dt K) {w : Row}
    (h : Core.Recursive.FiringCase (source s K) (tables ds K) P w) : Core.Recursive.FiringCase t dt P w := by
  rcases h with h | h
  · obtain ⟨c,j,q,ar,p,n,rt,rest,ft,u,⟨kk,kc,ord⟩,data,recTy,rtele,fTy,tele,pos⟩ := h
    exact .inl ⟨c,j,q,ar,p,n,rt,rest,ft,u,ag.ctorOf _ _ _ kk kc ord,ag.ctorData _ _ _ _ kk data.2,
      ag.constType _ _ _ _ recTy.1 recTy.2,rtele,ag.constType _ _ _ _ kc fTy.2,tele,pos⟩
  · obtain ⟨c,j,q,rt,rtail,rinst,dom,body,ct,ci,res,vs,ps,is,rp,ri,head,⟨kk,kc,ord⟩,cd,rty,tele,lu,walk,
      sp,count,lv,params,cty,rest⟩ := h
    exact .inr ⟨c,j,q,rt,rtail,rinst,dom,body,ct,ci,res,vs,ps,is,rp,ri,head,ag.ctorOf _ _ _ kk kc ord,
      ag.ctorData _ _ _ _ kk cd.2,ag.constType _ _ _ _ rty.1 rty.2,tele,lu,walk,sp,count,lv,params,
      ag.constType _ _ _ _ kk cty.2,rest⟩

theorem Agreement.iota (ag : Agreement s ds t dt K) (cl : Closed s ds K) {kind : IotaKind} {e out : Expr}
    (h : Core.Recursive.IotaStep (source s K) (tables ds K) P kind e out) :
    Core.Recursive.IotaStep t dt P kind e out := by
  cases h with
  | red_iota _ _ w pre step pub succ ctor fire data closed =>
    exact .red_iota _ _ w (prefixRow ag pre) step (publicRow ag cl pub fire)
      (fun h => succ ((ag.natOpClass _ fire.2.2.2.1.2.1).symm.trans h)) ctor (fireRow ag fire) (firing ag data) closed
  | red_iota_succ _ _ safe w pre step pub succ safety ctor fire data closed =>
    exact .red_iota_succ _ _ safe w (prefixRow ag pre) step (publicRow ag cl pub fire)
      ((ag.natOpClass _ fire.2.2.2.1.2.1).trans succ) safety ctor (fireRow ag fire) (firing ag data) closed
  | red_iota_string _ _ ex str w pre lit exp step pub ctor fire data closed =>
    exact .red_iota_string _ _ ex str w (prefixRow ag pre) lit exp step (publicRow ag cl pub fire) ctor
      (fireRow ag fire) (firing ag data) closed
  | red_iota_eta _ _ eta w pre step exp stuck pub ctor fire data closed =>
    exact .red_iota_eta _ _ eta w (prefixRow ag pre) step (ag.etaExpansion exp) stuck
      (publicRow ag cl pub fire) ctor (fireRow ag fire) (firing ag data) closed
  | red_iota_k _ _ w pre pub ctor rk first ty f c is it step eq ind ord head ni nf fire ck closed =>
    obtain ⟨kk,kc,ord⟩ := ord
    obtain ⟨q,cd,rt,rest,rty,sort⟩ := ck
    exact .red_iota_k _ _ w (prefixRow ag pre) (publicRow ag cl pub fire) ctor (ag.recK _ _ _ rk.1 rk.2) first
      ty f c is it step eq ((ag.isInd c kc).trans ind) (ag.ctorOf _ _ _ kk kc ord) head ni nf (fireRow ag fire)
      ⟨q,ag.ctorData _ _ _ _ kk cd.2,rt,rest,ag.constType _ _ _ _ rty.1 rty.2,sort⟩ closed

end Iota

theorem Agreement.quotientHead (ag : Agreement s ds t dt K) {c p : Nat} {m : QuotPin}
    (h : QuotientRows.Head (source s K) c p m) : QuotientRows.Head t c p m := by
  obtain ⟨kind,address,kc,decl⟩ := h
  exact ⟨(ag.kind c kc).trans kind,(ag.quotAddress c kc).trans address,
    (ag.slotType c kc).symm ▸ ag.constType _ _ _ _ kc decl⟩

theorem Agreement.lift (ag : Agreement s ds t dt K) {e out : Expr}
    (h : Core.Recursive.LiftStep (source s K) P e out) : Core.Recursive.LiftStep t P e out := by
  cases h with
  | red_quot_lift w u v _ _ rh ch ar lv ps f rep closed =>
    exact .red_quot_lift w u v _ _ (ag.quotientHead rh) (ag.quotientHead ch) ar lv ps f rep closed

theorem Agreement.induction (ag : Agreement s ds t dt K) {red : Expr → Expr → Prop}
    {eq : Expr → Expr → Bool → Prop} {e out : Expr}
    (h : QuotientRows.Induction (source s K) red eq e out) : QuotientRows.Induction t red eq e out := by
  cases h with
  | red_quot_ind w _ _ rh ch ar lv ps f closed =>
    exact .red_quot_ind w _ _ (ag.quotientHead rh) (ag.quotientHead ch) ar lv ps f closed

section Guards
open RecursorRows

private theorem major (ag : Agreement s ds t dt K) {j : Buses} {w m maj : Expr} {r : Nat}
    (h : Major (source s K) j w m maj r) : Major t j w m maj r := by
  obtain ⟨lb,us,args,ps,is,ts,p,sp,kind,priv,⟨kr,data⟩,rest⟩ := h
  exact ⟨lb,us,args,ps,is,ts,p,sp,(ag.kind r kr).trans kind,(ag.slotPrivate r kr).trans priv,
    ag.recData _ _ _ _ kr data,rest⟩

private theorem family (ag : Agreement s ds t dt K) {j : Buses} {maj f : Expr} {c np ni nc rf : Nat}
    (h : Family (source s K) (tables ds K) j maj f c np ni nc rf) : Family t dt j maj f c np ni nc rf := by
  obtain ⟨ty,us,args,it,step,sp,ind,priv,kc,decl⟩ := h
  exact ⟨ty,us,args,it,step,sp,(ag.isInd c kc).trans ind,(ag.slotPrivate c kc).trans priv,
    ag.indData _ _ _ _ _ kc decl⟩

theorem Agreement.guard (ag : Agreement s ds t dt K) (kept : Retained K P) {w : Expr} {b : Bool}
    (kw : Kept K w) (h : Guard (source s K) (tables ds K) (Core.Recursive.buses P) w b) :
    Guard t dt (Core.Recursive.buses P) w b := by
  obtain ⟨kind,h⟩ := h
  refine ⟨kind,?_⟩
  cases h with
  | stuck_rec _ m maj f r ind np ni nc rf pre stuck ty many =>
    exact .stuck_rec _ _ _ _ _ _ _ _ _ _ (major ag pre) stuck (family ag ty) many
  | stuck_rec_one _ m maj f sort sortL r ind np ni k nf q rf pre stuck ty ord pub cd fields it unused step prop =>
    obtain ⟨kk,kc,ord⟩ := ord
    exact .stuck_rec_one _ _ _ _ _ _ _ _ _ _ _ _ _ _ (major ag pre) stuck (family ag ty)
      (ag.ctorOf _ _ _ kk kc ord) ((ag.slotPrivate k kk).trans pub) (ag.ctorData _ _ _ _ kk cd.2)
      fields it unused step prop
  | stuck_rec_opaque _ m maj head r np p args k thm pre stuck isK isThm sp th =>
    have km : Kept K m := by
      obtain ⟨_,_,_,_,_,_,_,wsp,_,_,_,split,step⟩ := pre
      exact kept.optional step ((spineKept wsp kw).2 maj (by rw [split]; simp))
    refine .stuck_rec_opaque _ _ _ _ _ _ _ _ _ _ (major ag pre) stuck
      (fun on => ag.recK _ _ _ (isK on).1 (isK on).2) isThm sp (fun on => ?_)
    obtain ⟨c,us,rfl,kind⟩ := th on
    exact ⟨c,us,rfl,(ag.kind c (spineKept sp km).1).trans kind⟩

end Guards
end VLean.K.History.Locality
