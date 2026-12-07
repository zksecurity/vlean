import Proof.CoreSoundness.LocalFull
import Proof.TermAdmission.Ownership
import Proof.TermAdmission.Semantics

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness Locality VLean.TermAdmission Admission

-- A closed declaration checked before a step can reference only previously
-- typed constants. Free variables may be used during checking under binders.
private def named (P : Nat → Prop) : Expr → Prop
  | .const c _ => P c
  | .proj _ _ x => named P x
  | .app f x | .lam f x | .pi f x => named P f ∧ named P x
  | .letE t v b => named P t ∧ named P v ∧ named P b
  | _ => True

private theorem namesOfInst {P e xs k t} (h : Inst e xs k t) : named P t → named P e := by
  induction h <;> simp_all [named]

private def checkNames (P : Nat → Prop) : Core.Recursive.Fact → Prop
  | .check e _ => named P e
  | _ => True

private theorem inputNames {Γ : Context} {f : Core.Recursive.Fact} {P : Nat → Prop}
    (typed : ∀ i, HasType Γ i → P i) (h : Core.Recursive.Full Γ.1 Γ.2 f) :
    checkNames P f := by
  induction h with
  | step inputs row premises ih =>
    cases row <;> try trivial
    case core row =>
      cases row <;> try trivial
      case check_proj =>
        obtain ⟨ty,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,typedX,_⟩ := ‹ProjectionRows.TypeRow ..›
        exact (ih (.check _ ty) typedX : named P _)
      case base rule =>
        cases rule <;> try trivial
        case check_const => exact typed _ ⟨_,_,_,by assumption⟩
        all_goals
          have refs {e t} (h : Core.Recursive.Check inputs e t) : named P e := ih (.check e t) h
          first
          | exact ⟨refs (by assumption),refs (by assumption)⟩
          | exact ⟨refs (by assumption),namesOfInst (by assumption) (refs (by assumption))⟩
          | exact ⟨refs (by assumption),refs (by assumption),namesOfInst (by assumption) (refs (by assumption))⟩

private theorem closedNames {Γ : Context} {P : Nat → Prop} {e t : Expr}
    (typed : ∀ i, HasType Γ i → P i) (h : Core.Check Γ.1 Γ.2 e t) (closed : e.fvb = 0) : Kept P e := by
  have refs := inputNames typed h
  change named P e at refs
  clear h
  induction e <;> simp_all [named,Kept,Expr.fvb]

theorem closedCheckKept {Γ : Context} {P : Nat → Prop} {e t : Expr}
    (typed : ∀ i, HasType Γ i → P i) (h : Core.Check Γ.1 Γ.2 e t) (closed : e.fvb = 0) :
    Kept P e := closedNames typed h closed

-- A definition is the only point declaration that publishes a body.
-- Its references remain present at every later stage of a reachable prefix.
private theorem valueNames {Γ : Context} {history : List Declaration} (h : Admits history Γ)
    {P : Nat → Prop} (present : ∀ c, HasType Γ c → P c) :
    ∀ c e q, Γ.1.constValue c e q → Kept P e := by
  induction h with
  | empty => intro _ _ _ no; contradiction
  | @point prior before after d previous names step ih =>
    cases step with
    | admit fresh pin closed u formed bodies proof =>
      have old (c) : HasType before c → P c := by
        rintro ⟨ar,t,q,hit⟩
        exact present c ⟨ar,t,q,.inl hit⟩
      rintro c e q (h | ⟨rfl,pub⟩)
      · exact ih old _ _ _ h
      · have hb : d.value.body? = some e := by
          cases hv : d.value <;> simp_all [PointValue.published?,PointValue.body?]
        obtain ⟨ce,_,check,_⟩ := bodies e hb
        exact closedNames old check ce.1
  | @quotient prior before after d previous names step ih =>
    cases step
    rcases d with ⟨i,k,e,q,ctor⟩
    cases k <;> intro c v r h <;>
      exact ih (fun i ⟨ar,t,p,h⟩ => present i ⟨ar,t,p,.inl h⟩) c v r (h.elim id (fun bad => nomatch bad.2))
  | family _ _ _ _ step ih =>
    rw [familyResult step] at present ⊢
    exact ih (fun i ⟨ar,t,p,h⟩ => present i ⟨ar,t,p,.inl h⟩)
  | nested _ _ _ _ _ step ih =>
    rw [step.publication] at present ⊢
    exact ih (fun i h => present i (nestedType.mpr (.inl h)))

private abbrev OrdinaryRuleOrigin (history : List Declaration) (r j : Nat) (rhs : Expr) : Prop :=
    ∃ b, Declaration.family b ∈ history ∧ ∃ (i : Nat) (m : Member) (c : Constructor), b.members[i]? = some m ∧ m.ctors[j]? = some c ∧
      m.recursor.index = r ∧ c.rhs = rhs

private abbrev TypedRuleOrigin (Γ : Context) (rhs : Expr) : Prop :=
  ∃ (stage : Context) (t : Expr) (excluded : Nat → Prop), Core.Check stage.1 stage.2 rhs t ∧ rhs.fvb = 0 ∧
    Nested.ScopeClear excluded rhs ∧ ∀ i, HasType stage i → ¬excluded i → HasType Γ i

private theorem keptOutside {e : Expr} {P excluded : Nat → Prop}
    (kept : Kept P e) (clear : Nested.ScopeClear excluded e) :
    Kept (fun i => P i ∧ ¬excluded i) e := by
  induction e <;> simp_all [Kept,Nested.ScopeClear] <;> grind

private theorem keptMono {e : Expr} {P Q : Nat → Prop}
    (sub : ∀ i, P i → Q i) (kept : Kept P e) : Kept Q e := by
  induction e <;> simp_all [Kept] <;> grind

private theorem nestedStageType {roles ann c p shadow layout aux after}
    (step : Nested.Certificate roles ann c p shadow layout aux after)
    {i : Nat} (h : HasType (p.staged (Nested.shadowChecking c shadow) roles) i)
    (clear : ¬c.privateSlot i) : HasType after i := by
  rw [step.publication]
  obtain ⟨u,t,q,(((old | ⟨e,mem,eq,_,_⟩) | original) | recursor)⟩ := h
  · exact ⟨u,t,q,.inl (.inl old)⟩
  · subst i
    apply (clear (.inl ?_)).elim
    rw [step.hidden]
    exact List.mem_map_of_mem mem
  · exact ⟨u,t,q,.inl (.inr original)⟩
  · exact ⟨u,t,q,.inr recursor⟩

private theorem liftOrigin {history : List Declaration} {d : Declaration} {Γ after : Context} {r j rhs}
    (keep : ∀ i, HasType Γ i → HasType after i)
    (old : OrdinaryRuleOrigin history r j rhs ∨ TypedRuleOrigin Γ rhs) :
    OrdinaryRuleOrigin (d :: history) r j rhs ∨ TypedRuleOrigin after rhs := by
  rcases old with ⟨b,hb,h⟩ | ⟨stage,t,excluded,h,closed,clear,typed⟩
  · exact .inl ⟨b,List.mem_cons_of_mem _ hb,h⟩
  · exact .inr ⟨stage,t,excluded,h,closed,clear,fun i h no => keep i (typed i h no)⟩

private theorem ruleOrigin {history : List Declaration} {Γ : Context} (h : Admits history Γ)
    {r j f k : Nat} {rhs : Expr} (hit : Γ.2.recItem r j f k rhs) :
    OrdinaryRuleOrigin history r j rhs ∨ TypedRuleOrigin Γ rhs := by
  induction h with
  | empty => contradiction
  | @point _ _ _ d _ _ step ih =>
    cases step
    exact liftOrigin (fun _ ⟨u,t,q,h⟩ => ⟨u,t,q,.inl h⟩) (ih hit)
  | @quotient _ _ _ d _ _ step ih =>
    cases step
    rcases d with ⟨i,k,e,q,ctor⟩
    cases k <;> exact liftOrigin (fun _ ⟨u,t,q,h⟩ => ⟨u,t,q,.inl h⟩) (ih hit)
  | family _ _ _ _ step ih =>
    rw [familyResult step] at hit ⊢
    rcases hit with h | ⟨m,hm,c,hc,rfl,rfl,rfl,rfl⟩
    · exact liftOrigin (fun _ ⟨u,t,q,h⟩ => ⟨u,t,q,.inl h⟩) (ih h)
    · obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hm
      exact .inl ⟨_,List.mem_cons_self,i,m,c,hi,hc,rfl,rfl⟩
  | @nested prior after p c shadow layout aux _ _ _ _ _ step ih =>
    rw [step.publication] at hit ⊢
    rcases hit with h | ⟨rec,hm,item,hi,rfl,rfl,rfl,rfl⟩
    · exact liftOrigin (fun _ h => nestedType.mpr (.inl (show HasType (Nested.markPrivate c.before c.hidden) _ from h))) (ih h)
    · obtain ⟨safe,t,h⟩ := (step.recursors rec hm).2.2 item (List.mem_iff_getElem?.mpr ⟨_,hi⟩)
      refine .inr ⟨_,t,c.privateSlot,h,safe.2.1,safe.2.2.2,?_⟩
      intro i typed clear
      have result := nestedStageType step typed clear
      simpa only [step.publication] using result

theorem resolvedNames {E : ConLeche.Env} (n : Names) (t : Expr) (index : Nat → Nat)
    (h : (term n index t).constsResolve E = true) : Kept (fun c => (E.find? (n.constant c)).isSome = true) t := by
  induction t <;> simp_all [Kept,term,ConLeche.Expr.constsResolve]

theorem prefixReferences {Γ : Context} {h : List Declaration} (reachable : Admits h Γ)
    {n : Names} {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : ConLeche.Model.EnvModel V E)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    (records : ∀ b, Declaration.family b ∈ h → StoresFamily n E b) :
    Locality.Closed Γ.1 Γ.2 (fun c => (E.find? (n.constant c)).isSome = true) := by
  have present {i} (typed : HasType Γ i) : (E.find? (n.constant i)).isSome = true := by
    obtain ⟨ar,t,q,h⟩ := typed
    obtain ⟨ci,hit,_⟩ := ag.environment.typeLookup _ _ _ _ h
    exact Option.isSome_iff_exists.mpr ⟨ci,hit⟩
  refine ⟨⟨?_,fun c e q _ => valueNames reachable (fun _ => present) c e q,
    fun _ _ _ _ _ h => present ⟨_,_,_,h⟩⟩,?_,?_⟩
  · intro c ar t q _ ht
    obtain ⟨ci,hit,_,_,ty⟩ := ag.environment.typeLookup _ _ _ _ ht
    exact resolvedNames (declarationNames n ci.toConstantVal.levelParams) t id
      (ty ▸ (m.wf.consts _ (ConLeche.Env.find?_mem hit)).2.2.1)
  · intro k c j link
    obtain ⟨hk,hc⟩ := (owned reachable).1.ctorOf k c j link
    exact ⟨fun _ => present hc,fun _ => present hk⟩
  · intro r j f k rhs _ item
    rcases ruleOrigin reachable item with ⟨b,hb,i,member,c,hm,hc,rfl,rfl⟩ |
      ⟨stage,t,excluded,h,closed,clear,typed⟩
    · let entry : Entry := ⟨member.recursor,.recursor i,b.numUniverses+b.large.toNat⟩
      have mem : entry ∈ b.entries := List.mem_append_right _ (List.mem_map.mpr
        ⟨(member,i),List.mk_mem_zipIdx_iff_getElem?.mpr hm,rfl⟩)
      obtain ⟨ci,hit,nd,len,ty,-,info⟩ := records b hb entry mem
      clear nd len ty
      cases ci <;> simp only [entry] at info <;> try contradiction
      case recInfo cv mi rp ik rs =>
        obtain ⟨other,hm',_,_,_,rules⟩ := info
        obtain rfl := Option.some.inj (hm'.symm.trans hm)
        have inList := List.mem_map_of_mem (f := fun d : Constructor =>
          (n.constant d.index,d.numFields,term (declarationNames n cv.levelParams) id d.rhs))
          (List.mem_iff_getElem?.mpr ⟨j,hc⟩)
        change rs.map (fun r => (r.ctor,r.nfields,r.rhs)) = other.ctors.map (fun d =>
          (n.constant d.index,d.numFields,term (declarationNames n cv.levelParams) id d.rhs)) at rules
        rw [← rules] at inList
        obtain ⟨rl,hr,ht⟩ := List.mem_map.mp inList
        have agree := (Prod.mk.inj (Prod.mk.inj ht).2).2
        exact resolvedNames (declarationNames n cv.levelParams) c.rhs id
          (agree ▸ ((m.wf.consts _ (ConLeche.Env.find?_mem hit)).2.2.2.2.2 _ _ _ _ _ rfl rl hr).2.2.1)
    · have kept := keptOutside (closedCheckKept (fun _ h => h) h closed) clear
      exact keptMono (fun i ⟨typedAtStage,notPrivate⟩ => present (typed i typedAtStage notPrivate)) kept

end VLean.Core.Families
