import Proof.CoreSoundness.RecursiveSound
import Proof.CoreSoundness.RecursorCertificate
import Proof.CoreSoundness.Iota
import Spec.CoreSoundness.RecursiveRecursor

set_option autoImplicit false
namespace VLean.Core.Recursive
open VLean.CoreSoundness
open VLean.Core ConLeche.Model ConLeche.Model.Rules ConLeche.Sem
open VLean.Core.Recursive (Fact Derivation)
variable {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} {s : Environment}
variable {n : Names} {φ : ConLeche.Name → Nat} {m : EnvModel V env}
variable {facts : Fact → Prop} {ds : RecursorRows.Declarations}

theorem optionalRed (ih : ∀ {i}, facts i → Motive m n φ i) {a b : Expr}
    (h : a = b ∨ Core.Recursive.Red facts a b) : Reduced m n φ a b :=
  Reduced.orEq (red := Core.Recursive.Red facts) (fun h => ih (i := .red _ _) h) h

theorem scopeApps {P : Nat → Prop} (xs : List Expr) (f : Expr) (hf : Scoped P f)
    (hx : ∀ x ∈ xs, Scoped P x) : Scoped P (xs.foldl Expr.app f) := by
  induction xs generalizing f with
  | nil => exact hf
  | cons x xs ih => exact ih _ ⟨hf,hx x (by simp)⟩ (fun t h => hx t (List.mem_cons_of_mem _ h))

theorem scopeSpine {P : Nat → Prop} {e f : Expr} {xs : List Expr} (sp : Spine e f xs)
    (head : Scoped P f) (args : ∀ x ∈ xs, Scoped P x) : Scoped P e := by
  induction sp with
  | spine_head => exact head
  | spine_app _ _ _ _ _ ih => exact ⟨ih head (fun x hx => args x (List.mem_append_left _ hx)),args _ (by simp)⟩

private theorem fixedCall (n : Names) {d : RecursorRows.Row} {ds : RecursorRows.Declarations} {e : Expr}
    (pre : RecursorRows.Prefix s ds e d) : ¬ RigidHead e := by
  have head := (spineAgreement n id _ _ _ pre.2.2.1).1
  cases e <;> simp_all [RigidHead,term,ConLeche.Expr.getAppFn]

private theorem majorScope {P : Nat → Prop} {d : RecursorRows.Row} {e : Expr}
    (pre : RecursorRows.Prefix s ds e d) (sc : Scoped P e) : Scoped P d.major :=
  StructureProof.spineScope pre.2.2.1 sc (by simp)

theorem fireScope {P : Nat → Prop} {d : RecursorRows.Row} {e out : Expr}
    (pre : RecursorRows.Prefix s ds e d) (ctor : RecursorRows.CtorSpine d)
    (fire : RecursorRows.Fire ds d out) (sc : Scoped P e) (scm : Scoped P d.reduced) : Scoped P out := by
  obtain ⟨_,_,_,_,sub,rfl⟩ := fire
  apply scopeApps
  · apply scopeApps
    · exact scopeApps _ _ (closedScope _ (universeClosed sub)) (fun _ hx =>
        StructureProof.spineScope pre.2.2.1 sc (by simp [hx]))
    · exact fun _ hx => StructureProof.spineScope ctor scm (List.mem_append_right _ hx)
  · exact fun _ hx => StructureProof.spineScope pre.2.2.1 sc (List.mem_append_right _ hx)

private theorem fieldScope {P : Nat → Prop} {a : Expr} {c : Nat} {fs : List Expr}
    (h : StructureRows.EtaFields (Core.Recursive.DefEq facts) c a true fs) (s : Scoped P a) :
    ∀ x ∈ fs, Scoped P x := by
  induction h with
  | eta_fields_nil => simp
  | eta_fields_snoc p v _ same _ ih =>
    intro x hx
    rcases List.mem_append.mp hx with mem | last
    · exact ih x mem
    · simp only [List.mem_singleton] at last
      exact last ▸ same rfl ▸ s

theorem etaValue (pa : ProjectionAgreement ds.toDeclarations n env)
    (st : StructureAgreement ds.toDeclarations n env) (ih : ∀ {i}, facts i → Motive m n φ i)
    {a b : Expr} (h : EtaExpansionRow ds.toDeclarations facts a b) :
    ScopeResult a b ∧ ∀ w : World, Scoped w.available a → RedSem m.M φ w.depth (term n w.index a) (term n w.index b) := by
  cases h with
  | eta_major ty f c k us ps fs ctor head it step fields _ ar =>
    change us.length = ds.universeCount c at ar
    obtain ⟨sp,ord,ind,q,cd⟩ := ctor
    have scopes : ScopeResult a f := fun P sc => (optionalRed @ih step).scope P ((ih it).1 _ sc)
    constructor
    · intro P sc
      apply scopeSpine sp trivial
      intro x hx
      rcases List.mem_append.mp hx with hp | hf
      · exact StructureProof.spineScope head (scopes _ sc) hp
      · exact fieldScope fields sc _ hf
    intro w sc
    obtain ⟨tbl,found,kEq,pEq,fEq,uEq⟩ := pa.tableLookup _ _ _ _ _ _ ind ord cd
    obtain ⟨⟨cv,caps,hc,lp⟩,_⟩ := (m.laws.tower_ok φ).table _ _ found
    obtain ⟨_,_,_,_,cc,T,hk,lk,_⟩ := m.laws.proj_ok _ _ found
    obtain ⟨fh,fa⟩ := spineAgreement n w.index _ _ _ head
    obtain ⟨bh,ba⟩ := spineAgreement n w.index _ _ _ sp
    have form := (ConLeche.Expr.mkAppN_getApp (term n w.index b)).symm
    rw [bh,ba,List.map_append,StructureProof.exactFields n w.index fields] at form
    have res := EtaProof.restore (φ := φ) m
      (atFamily (g := .io) w ((ih it).2 w sc).1 ((ih it).1 _ sc) (optionalRed @ih step) head) fh
      (by simp [fa,pEq]) found hc (st.etaFlag _ _ ind _ _ hc) (by simp [lp,uEq,ar]) (lk.trans lp.symm) hk
    rw [form]
    simpa [kEq,fa,fEq,ConLeche.etaFabArgsE,term] using res

private theorem fireValue (m : EnvModel V env) (ag : EnvironmentAgreement s n env)
    (ra : RecursorAgreement s ds n env) (da : RecursorDomainAgreement s ds n env)
    (ih : ∀ {i}, facts i → Motive m n φ i) (w : World) {e out : Expr} (d : RecursorRows.Row)
    (pre : RecursorRows.Prefix s ds e d) (pub : RecursorRows.Public s ds d) (ctor : RecursorRows.CtorSpine d)
    (fire : RecursorRows.Fire ds d out) (data : FiringCase s ds facts d)
    (cl : closedPair e out) (sc : Scoped w.available e) (scm : Scoped w.available d.reduced)
    (step : RedSem m.M φ w.depth (term n w.index d.major) (term n w.index d.reduced)) :
    RedSem m.M φ w.depth (term n w.index e) (term n w.index out) :=
  data.elim (fun h => RecursorProof.run m ag ra w d pre pub ctor fire (RecursorProof.dataInputs h) cl step)
    (fun h => fireCertified m ag ra da @ih w d pre pub ctor fire h cl sc scm step)

theorem iotaValue (m : EnvModel V env) (ag : EnvironmentAgreement s n env)
    (ra : RecursorAgreement s ds n env) (da : RecursorDomainAgreement s ds n env) (ka : RecursorKAgreement s ds n env)
    (pa : ProjectionAgreement ds.toDeclarations n env) (st : StructureAgreement ds.toDeclarations n env)
    (ih : ∀ {i}, facts i → Motive m n φ i) {e out : Expr} {k : IotaKind} (h : IotaStep s ds facts k e out) :
    Reduced m n φ e out := by
  cases h with
  | @red_iota e out d pre step pub _ ctor fire data cl
  | @red_iota_succ e out _ d pre step pub _ _ ctor fire data cl =>
    refine ⟨fun P sc => fireScope pre ctor fire sc ((optionalRed @ih step).scope _ (majorScope pre sc)),
      fun h => ((fixedCall (n := n) pre) h).elim,?_⟩
    exact fun w sc => fireValue m ag ra da @ih w d pre pub ctor fire data cl sc ((optionalRed @ih step).scope _ (majorScope pre sc))
      ((optionalRed @ih step).value w (majorScope pre sc))
  | @red_iota_string e out ex str d pre lit exp step pub ctor fire data cl =>
    have zero := (ih exp).1
    refine ⟨fun P sc => fireScope pre ctor fire sc ((optionalRed @ih step).scope _ (closedScope _ zero)),
      fun h => ((fixedCall (n := n) pre) h).elim,?_⟩
    intro w sc
    have cv : RedSem m.M φ w.depth (term n w.index (.strLit str)) (term n w.index ex) := by
      rw [(ih exp).2]; exact Red.strLit_soundU.cond
    exact fireValue m ag ra da @ih w d pre pub ctor fire data cl sc ((optionalRed @ih step).scope _ (closedScope _ zero))
      (Red.trans_sound ((optionalRed @ih lit).value w (majorScope pre sc))
        (Red.trans_sound cv ((optionalRed @ih step).value w (closedScope _ zero))))
  | @red_iota_eta e out eta d pre step exp _ pub ctor fire data cl =>
    have eh := etaValue pa st @ih exp
    refine ⟨fun P sc => fireScope pre ctor fire sc (eh.1 _ ((optionalRed @ih step).scope _ (majorScope pre sc))),
      fun h => ((fixedCall (n := n) pre) h).elim,?_⟩
    exact fun w sc => fireValue m ag ra da @ih w d pre pub ctor fire data cl sc (eh.1 _ ((optionalRed @ih step).scope _ (majorScope pre sc)))
      (Red.trans_sound ((optionalRed @ih step).value w (majorScope pre sc)) (eh.2 _ ((optionalRed @ih step).scope _ (majorScope pre sc))))
  | @red_iota_k e out d pre pub ctor k first ty family c is it step eq ind ord head ni nil fire extra cl =>
    obtain ⟨q,cd,rt,tail,recTy,tele,sort,ip,hp⟩ := extra
    refine ⟨?_,fun h => ((fixedCall (n := n) pre) h).elim,?_⟩
    · intro P sc
      have types := (optionalRed @ih step).scope _ ((ih it).1 _ (majorScope pre sc))
      exact fireScope pre ctor fire sc (scopeSpine ctor trivial (fun _ hx =>
        StructureProof.spineScope head types (List.mem_append_left _ hx)))
    intro w scope
    apply RecursorProof.run m ag ra w d pre pub ctor fire
      ⟨c,0,q,rt,tail,ord,cd,recTy,tele,.inr (ka _ _ _ _ _ pre.2.2.2 k)⟩ cl
    have sc := majorScope pre scope
    have ht := (ih it).2 w sc
    obtain ⟨l,hp,hz⟩ := hp
    have prop := ((ih ip).2 w ((ih it).1 _ sc)).2 l (optionalRed @ih hp) (zeroLevel n φ l hz)
    obtain ⟨ch,ca⟩ := spineAgreement n w.index _ _ _ ctor
    have fargs := (spineAgreement n w.index _ _ _ head).2
    have form := (ConLeche.Expr.mkAppN_getApp (term n w.index d.reduced)).symm
    rw [ch,ca] at form
    intro fm
    obtain ⟨ft,lt,X⟩ := ht.1 fm
    obtain ⟨ff,lf,_⟩ := (optionalRed @ih step).value w ((ih it).1 _ sc) ft
    have sub := LeavesSub.trans lf lt
    have arg (x : ConLeche.Expr) (mem : x ∈ (d.ctorPrefix ++ d.fields).map (term n w.index)) :
        Frame w.depth x ∧ LeavesSub x (term n w.index d.major) := by
      have fm := Frame.spine ff x (by rw [fargs,List.map_append]; exact List.mem_append_left _ mem)
      exact ⟨fm.1,LeavesSub.trans fm.2 sub⟩
    have constFacts := closedFrame n w.index w.depth (.const d.ctorSlot d.ctorLevels) rfl rfl
    rw [form]
    refine ⟨Frame.mkAppN constFacts.1 (fun x mem => (arg x mem).1),?_,?_⟩
    · intro l hl
      rcases ConLeche.fvarLeaves_mkAppN hl with bad | ⟨x,mem,leaf⟩
      · exact constFacts.2 _ l bad
      · exact (arg x mem).2 l leaf
    · intro σ ok wd nonpt
      exact False.elim (nonpt (prop ft σ _ (ok.of_subset lt) (X σ ok wd).1))

end VLean.Core.Recursive
