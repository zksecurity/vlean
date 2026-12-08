import Proof.CoreSoundness.ErasedRows
import Proof.CoreSoundness.LocalStructure

set_option autoImplicit false
namespace VLean.CoreSoundness.Locality
open VLean.Core
open VLean.Core.Recursive (IotaData)
open VLean.Core.Recursive (Fact)
open VLean.Core.RecursorRows
variable {s : Environment} {ds : Declarations} {K A : Nat → Prop} {P : Fact → Prop}

theorem allAppend {xs ys : List Expr} : All K (xs ++ ys) ↔ All K xs ∧ All K ys := by
  constructor
  · intro h; exact ⟨fun _ hx => h _ (List.mem_append_left _ hx),fun _ hy => h _ (List.mem_append_right _ hy)⟩
  · rintro ⟨l,r⟩ x hx; exact (List.mem_append.mp hx).elim (l x) (r x)

theorem buildSpine {e h : Expr} {xs : List Expr} (sp : Spine e h xs) (kh : Kept K h) (kx : All K xs) : Kept K e := by
  induction sp with
  | spine_head => exact kh
  | spine_app _ _ _ _ _ ih => exact ⟨ih kh (allAppend.mp kx).1,kx _ (by simp)⟩

private structure Call (K : Nat → Prop) (d : Row) : Prop where
  recursor : K d.recSlot
  args : All K d.prefix
  indices : All K d.indices
  major : Kept K d.major
  tail : All K d.tail

private theorem prefixView {d : Row} {e : Expr} (h : Prefix s ds e d) (ke : Kept K e)
    (sub : ∀ i, K i → A i) : Call K d ∧ Prefix (source s A) (tables ds A) e d := by
  obtain ⟨kr,all⟩ := spineKept h.2.2.1 ke
  obtain ⟨left,tail⟩ := allAppend.mp all
  obtain ⟨first,maj⟩ := allAppend.mp left
  obtain ⟨args,indices⟩ := allAppend.mp first
  exact ⟨⟨kr,args,indices,maj _ (by simp),tail⟩,h.1,h.2.1,h.2.2.1,sub _ kr,h.2.2.2⟩

private theorem fireView {d : Row} {out : Expr} (cl : Closed s ds K) (sub : ∀ i, K i → A i)
    (call : Call K d) (ctor : CtorSpine d) (kd : Kept K d.reduced) (fire : Fire ds d out) :
    Kept K out ∧ Fire (tables ds A) d out := by
  obtain ⟨kk,args⟩ := spineKept ctor kd
  obtain ⟨lb,fb,lp,item,lu,rfl⟩ := fire
  have body := levelsKept lu (cl.rhs _ _ _ _ _ call.recursor item)
  exact ⟨foldKept _ _ |>.mpr ⟨(foldKept _ _).mpr ⟨(foldKept _ _).mpr ⟨body,call.args⟩,(allAppend.mp args).2⟩,call.tail⟩,
    lb,fb,lp,⟨sub _ call.recursor,sub _ kk,item⟩,lu,rfl⟩

private theorem fastCase {d : Row} (cl : Closed s ds K) (sub : ∀ i, K i → A i)
    (kr : K d.recSlot) (kk : K d.ctorSlot) (h : IotaData s ds d) : IotaData (source s A) (tables ds A) d := by
  obtain ⟨c,j,q,ar,p,n,rt,rest,ft,u,ord,data,recTy,rtele,fTy,tele,pos⟩ := h
  have kc := (cl.family _ _ _ ord).mp kk
  exact ⟨c,j,q,ar,p,n,rt,rest,ft,u,⟨sub _ kk,sub _ kc,ord⟩,⟨sub _ kk,data⟩,
    ⟨sub _ kr,recTy⟩,rtele,⟨sub _ kc,fTy⟩,tele,pos⟩

private theorem peel {cert cert' : Expr → Expr → Prop} {t out : Expr} {xs : List Expr}
    (h : Recursive.PeelArgs cert t xs out) (kt : Kept K t) (args : All K xs)
    (carry : ∀ x a, cert x a → Kept K x → Kept K a → cert' x a) :
    Kept K out ∧ Recursive.PeelArgs cert' t xs out := by
  induction h with
  | nil => exact ⟨kt,.nil _⟩
  | step a b next x out xs arg opening _ ih =>
    have kx := args x (.head _)
    obtain ⟨ko,tail⟩ := ih (openKept opening kt.2 kx) (fun _ hx => args _ (.tail _ hx))
    exact ⟨ko,.step _ _ _ _ _ _ (carry x a arg kx kt.1) opening tail⟩

private theorem certificate {d : Row} (cl : Closed s ds K) (sub : ∀ i, K i → A i)
    (prod : Produces K P) (call : Call K d) (kk : K d.ctorSlot) (cargs : All K (d.ctorPrefix ++ d.fields))
    (h : Recursive.IotaCertificate s ds P d) : Recursive.IotaCertificate (source s A) (tables ds A) (Filter K P) d := by
  obtain ⟨c,j,q,rt,rtail,rinst,dom,body,ct,ci,res,vs,ps,is,rp,ri,head,ord,cd,rty,tele,lu,walk,sp,count,
    lv,params,cty,lc,cwalk,idx⟩ := h
  have kr := call.recursor
  have kc := (cl.family _ _ _ ord).mp kk
  have rK := plainKept lu (cl.type _ _ _ _ kr rty)
  have kt := (peel (cert' := fun _ _ => True) walk rK (allAppend.mpr ⟨call.args,call.indices⟩)
    (fun _ _ _ _ _ => trivial)).1
  have pK := (allAppend.mp (spineKept sp kt.1).2).1
  have ctK := plainKept lc (cl.type _ _ _ _ kk cty)
  refine ⟨c,j,q,rt,rtail,rinst,dom,body,ct,ci,res,vs,ps,is,rp,ri,head,
    ⟨sub _ kk,sub _ kc,ord⟩,⟨sub _ kk,cd⟩,⟨sub _ kr,rty⟩,tele,lu,walk,sp,count,lv,
    pairs params (allAppend.mp cargs).1 pK,⟨sub _ kk,cty⟩,lc,?_,?_⟩
  · apply (peel cwalk ctK cargs _).2
    rintro x a ⟨t,check,eq⟩ kx ka
    refine ⟨t,⟨check,kx⟩,fun diff => ?_⟩
    obtain ⟨m,cmp⟩ := eq diff
    exact ⟨m,cmp,checkOut prod check kx,ka⟩
  · intro nonempty
    obtain ⟨rsp,len,ix⟩ := idx nonempty
    have kres := (peel cwalk ctK cargs (fun _ _ h _ _ => h)).1
    exact ⟨rsp,len,pairs ix (allAppend.mp (spineKept rsp kres).2).2 call.indices⟩

def policy (checked : Bool) (s : Environment) (ds : Declarations) (P : Fact → Prop) : Core.Recursive.FullConditions :=
  if checked then Recursive.fullPremises s ds P else Core.Recursive.transcribedFull

private theorem firing {d : Row} (checked : Bool) (cl : Closed s ds K) (sub : ∀ i, K i → A i)
    (prod : Produces K P) (call : Call K d) (ctor : CtorSpine d) (kd : Kept K d.reduced)
    (h : (policy checked s ds P).firing d) :
    (policy checked (source s A) (tables ds A) (Filter K P)).firing d := by
  cases checked
  · trivial
  · obtain ⟨kk,cargs⟩ := spineKept ctor kd
    exact h.elim (fun f => Or.inl (fastCase cl sub call.recursor kk f))
      (fun f => Or.inr (certificate cl sub prod call kk cargs f))

private theorem kCheck {d : Row} {ty : Expr} (checked : Bool) (sub : ∀ i, K i → A i) (prod : Produces K P)
    (kr : K d.recSlot) (kk : K d.ctorSlot) (kt : Kept K ty) (h : (policy checked s ds P).kCheck d ty) :
    (policy checked (source s A) (tables ds A) (Filter K P)).kCheck d ty := by
  cases checked
  · trivial
  · obtain ⟨q,cd,rt,rest,rty,tele,sort,it,l,step,z⟩ := h
    exact ⟨q,⟨sub _ kk,cd⟩,rt,rest,⟨sub _ kr,rty⟩,tele,sort,⟨it,kt⟩,l,opt step (inferOut prod it kt),z⟩

theorem iota (checked : Bool) (cl : Closed s ds K) (sub : ∀ i, K i → A i) (prod : Produces K P)
    {kind : IotaKind} {e out : Expr} (ke : Kept K e)
    (row : ReductionWith (policy checked s ds P).firing (policy checked s ds P).kCheck s ds
      (Core.Recursive.iotaBuses ds P (policy checked s ds P).etaArity) kind e out) :
    Kept K out ∧ ReductionWith (policy checked (source s A) (tables ds A) (Filter K P)).firing
      (policy checked (source s A) (tables ds A) (Filter K P)).kCheck (source s A) (tables ds A)
      (Core.Recursive.iotaBuses (tables ds A) (Filter K P) (policy checked (source s A) (tables ds A) (Filter K P)).etaArity)
      kind e out := by
  cases row with
  | red_iota e out d pre step pub succ ctor fire data closed =>
    obtain ⟨call,pr⟩ := prefixView pre ke sub
    have kd := optionalOut prod step call.major
    obtain ⟨ko,fr⟩ := fireView cl sub call ctor kd fire
    exact ⟨ko,.red_iota _ _ _ pr (opt step call.major) pub succ ctor fr (firing checked cl sub prod call ctor kd data) closed⟩
  | red_iota_succ e out safe d pre step pub succ safety ctor fire data closed =>
    obtain ⟨call,pr⟩ := prefixView pre ke sub
    have kd := optionalOut prod step call.major
    obtain ⟨ko,fr⟩ := fireView cl sub call ctor kd fire
    exact ⟨ko,.red_iota_succ _ _ _ _ pr (opt step call.major) pub succ ⟨safety,kd⟩ ctor fr
      (firing checked cl sub prod call ctor kd data) closed⟩
  | red_iota_string e out expanded str d pre lit exp step pub ctor fire data closed =>
    obtain ⟨call,pr⟩ := prefixView pre ke sub
    have kx := prod _ exp trivial
    have kd := optionalOut prod step kx
    obtain ⟨ko,fr⟩ := fireView cl sub call ctor kd fire
    exact ⟨ko,.red_iota_string _ _ _ _ _ pr (opt lit call.major) ⟨exp,trivial⟩ (opt step kx) pub ctor fr
      (firing checked cl sub prod call ctor kd data) closed⟩
  | red_iota_eta e out eta d pre step exp stuck pub ctor fire data closed =>
    obtain ⟨call,pr⟩ := prefixView pre ke sub
    have km := optionalOut prod step call.major
    have expansion := etaMajor (s := s) (ds := ds) (P := P) (a := eta) (b := d.reduced) checked cl sub prod km
    have input : _ := exp
    have shaped : Kept K d.reduced ∧
        (Core.Recursive.iotaBuses (tables ds A) (Filter K P)
          (policy checked (source s A) (tables ds A) (Filter K P)).etaArity).etaMajor eta d.reduced := by
      cases checked <;> exact expansion input
    obtain ⟨ko,fr⟩ := fireView cl sub call ctor shaped.1 fire
    exact ⟨ko,.red_iota_eta _ _ _ _ pr (opt step call.major) shaped.2 ⟨stuck,km⟩ pub ctor fr
      (firing checked cl sub prod call ctor shaped.1 data) closed⟩
  | red_iota_k e out d pre pub ctor rk first ty family c is it step eq ind ord head ni nf fire ck closed =>
    obtain ⟨call,pr⟩ := prefixView pre ke sub
    have kt := inferOut prod it call.major
    obtain ⟨kc,args⟩ := spineKept head (optionalOut prod step kt)
    have kk := (cl.family _ _ _ ord).mpr kc
    have kd := buildSpine ctor kk (allAppend.mp args).1
    obtain ⟨ko,fr⟩ := fireView cl sub call ctor kd fire
    exact ⟨ko,.red_iota_k _ _ _ pr pub ctor ⟨sub _ call.recursor,rk⟩ first _ _ _ _ ⟨it,call.major⟩
      (opt step kt) (fun diff => ⟨eq diff,call.major,kd⟩) ind ⟨sub _ kk,sub _ kc,ord⟩ head ni nf fr
      (kCheck checked sub prod call.recursor kk kt ck) closed⟩

end VLean.CoreSoundness.Locality
