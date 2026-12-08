import Proof.TermAdmission.AutoParamPoint
import Proof.Families.AutoParamStrips
import Proof.Families.Plain
import Proof.Families.ExampleTyping
import Proof.Families.ExampleLevels
import Proof.Families.IndexedSyntax

/-!
# A non-nested family whose constructor binder is `autoParam Syntax Syntax.missing`

`inductive S : Type | mk : (a : Syntax := Syntax.missing) → S` over prior slots `s` (`Syntax : Type`),
`m` (`Syntax.missing : Syntax`) and the wrapper `p` (`autoParam.{1}`, unfolding to `fun α _ => α`).
The opening of the constructor carries the stripped annotation `Syntax`, so the recursor and the
equation range over `Syntax`-typed fields while the constructor keeps the wrapped domain.
Every core fact is derived from the rules: the formation of the wrapped domain, the conversion of the
wrapper to its argument (delta then two betas), the constructor and recursor sorts, and the equation.
-/

set_option autoImplicit false
namespace VLean.Core.Families.Example.AutoParamFamily
open CoreSoundness Core.Admission VLean.TermAdmission.AutoParamPoint
open Core.Recursive (baseFull)

/-- The prior slots the family reads: `Syntax`, `Syntax.missing` and the wrapper's type and value. -/
structure Slots (G : Context) (p s m : Nat) : Prop where
  syn : ∃ q, G.1.constType s 0 syntaxType q
  miss : ∃ q, G.1.constType m 0 (.const s []) q
  wrap : ∃ q, G.1.constType p 1 (Reserved.autoParamType s) q ∧
    G.1.constValue p (Reserved.autoParamBody s) q
  cls : G.1.natOpClass p = 0
  elim : G.1.eliminator p = false

def one : Level := .succ .zero
def syn (s : Nat) : Expr := .const s []
/-- `autoParam.{1} Syntax Syntax.missing`. -/
def wrapped (p s m : Nat) : Expr := apps (.const p [one]) [syn s, .const m []]

macro "autoInst" : tactic => `(tactic|
  repeat' first
  | exact .linst_skip _ _ rfl rfl
  | exact .linsts_skip _ _ rfl rfl
  | exact .linstl_skip _ _ rfl
  | exact .linstls_skip _ _ rfl
  | exact .linsta_nil _
  | exact .linstas_nil _
  | exact .lget_last [] _ _ rfl
  | exact .lget_last [_] _ _ rfl
  | exact .lget_prev [_] _ _ _ (by decide) (.lget_last [] _ _ rfl)
  | apply LInst.linst_pi <;> try rfl
  | apply LInst.linst_app <;> try rfl
  | apply LInst.linst_const <;> try rfl
  | apply LInst.linst_sort <;> try rfl
  | refine LInstA.linsta_snoc [] [] _ _ _ (.linsta_nil _) ?_
  | apply LInstL.linstl_param
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstS.linsts_bvar <;> try rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_param)

section wrapper
variable {G : Context} {p s m : Nat}

theorem wrapperInst (s : Nat) :
    LInstS (Reserved.autoParamType s) [one] (.pi (.sort one) (.pi (syn s) (.sort one))) := by
  unfold Reserved.autoParamType syn
  autoInst

theorem wrapperBodyInst (s : Nat) :
    LInstS (Reserved.autoParamBody s) [one] (.lam (.sort one) (.lam (syn s) (.bvar 1))) := by
  unfold Reserved.autoParamBody syn
  autoInst

theorem sortChecked (G : Context) (u : Level) : Core.Check G.1 G.2 (.sort u) (.sort (.succ u)) :=
  baseFull (.check_sort _ ⟨rfl,rfl⟩)

theorem synChecked (h : Slots G p s m) : Core.Check G.1 G.2 (syn s) (.sort one) := by
  obtain ⟨q,hq⟩ := h.syn
  exact syntaxCheck hq

theorem missChecked (h : Slots G p s m) : Core.Check G.1 G.2 (.const m []) (syn s) := by
  obtain ⟨q,hq⟩ := h.miss
  exact baseFull (.check_const m 0 q [] _ _ rfl hq (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)

theorem wrapperConst (h : Slots G p s m) :
    Core.Check G.1 G.2 (.const p [one]) (.pi (.sort one) (.pi (syn s) (.sort one))) := by
  obtain ⟨q,ht,_⟩ := h.wrap
  exact baseFull (.check_const p 1 q [one] _ _ rfl ht (wrapperInst s) ⟨rfl,rfl⟩)

theorem wrappedChecked (h : Slots G p s m) : Core.Check G.1 G.2 (wrapped p s m) (.sort one) := by
  have f1 := appCheck (Γ := G) (A := .sort one) (B := .pi (syn s) (.sort one))
    (wrapperConst h) (synChecked h) rfl (by simp [Expr.lbr,syn]) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (A := syn s) (B := .sort one) f1 (missChecked h) rfl (by simp [Expr.lbr]) ⟨rfl,rfl⟩

theorem wrappedSort (h : Slots G p s m) : HasSort G (wrapped p s m) one :=
  ⟨_,wrappedChecked h,.inl rfl⟩

theorem synSort (h : Slots G p s m) : HasSort G (syn s) one := ⟨_,synChecked h,.inl rfl⟩

theorem wrapperRed (h : Slots G p s m) : Core.Red G.1 G.2 (wrapped p s m) (syn s) := by
  obtain ⟨q,ht,hv⟩ := h.wrap
  have delta : Core.Red G.1 G.2 (.const p [one]) (.lam (.sort one) (.lam (syn s) (.bvar 1))) :=
    baseFull (.red_delta p 1 q [one] _ _ _ rfl h.cls h.elim hv ht (wrapperBodyInst s) ⟨rfl,rfl⟩)
  have a1 := baseFull (.red_app _ _ (syn s) delta ⟨rfl,rfl⟩)
  have a2 := baseFull (.red_app _ _ (.const m []) a1 ⟨rfl,rfl⟩)
  have beta : Core.Red G.1 G.2 (apps (.lam (.sort one) (.lam (syn s) (.bvar 1))) [syn s,.const m []]) (syn s) :=
    Recursive.betaChainRow (k := 1) rfl rfl
  exact baseFull (.red_trans _ _ _ a2 beta ⟨rfl,rfl⟩)

theorem wrapperDefEq (h : Slots G p s m) (strict mode : Bool) (ok : mode = false ∨ strict = true) :
    Core.DefEq G.1 G.2 (wrapped p s m) (syn s) mode :=
  baseFull (.defeq_red _ _ _ strict mode true (wrapperRed h)
    (fun _ => baseFull (.defeq_const s [] [] strict strict (fun _ => rfl) .lvleqa_nil ⟨rfl,rfl,by cases strict <;> simp⟩))
    (fun bad => nomatch bad) (fun bad => nomatch bad) ⟨rfl,rfl,ok⟩)

end wrapper

section defs
variable (f k r p s m : Nat)

def fam : Expr := .const f []
def v : Level := .param 0
def formerType : Expr := .sort one
def ctorType : Expr := .pi (wrapped p s m) (fam f)
def motiveType : Expr := .pi (fam f) (.sort v)
def motive : Expr := .fvar 0 (motiveType f)
def field : Expr := .fvar 2 (syn s)
def ctorApp : Expr := .app (.const k []) (field s)
def minorType : Expr := close true [field s] (.app (motive f) (ctorApp k s))
def minor : Expr := .fvar 1 (minorType f k s)
def major : Expr := .fvar 2 (fam f)
def pre : List Expr := [motive f, minor f k s]
def recType : Expr := close true [major f, minor f k s, motive f] (.app (motive f) (major f))
def rhs : Expr := close false [field s, minor f k s, motive f] (.app (minor f k s) (field s))
def name : ConLeche.Name := .str .anonymous "AutoParamS"
def ctor : Constructor := ⟨⟨k,.str name "mk",ctorType f p s m⟩,1,rhs f k s⟩
def member : Member := ⟨⟨f,name,formerType⟩,0,[ctor f k p s m],⟨r,.str name "rec",recType f k s⟩,false⟩
def block : Block := ⟨0,0,[member f k r p s m],false,true⟩
def formerEntry : Entry := ⟨(member f k r p s m).former,.former 0,0⟩
def ctorEntry : Entry := ⟨(ctor f k p s m).toConstant,.ctor 0 0,0⟩
def recEntry : Entry := ⟨(member f k r p s m).recursor,.recursor 0,1⟩
end defs

section typing
variable {G : Context} {f k r p s m : Nat}

theorem symmDefEq (h : Slots G p s m) :
    Core.DefEq G.1 G.2 (syn s) (wrapped p s m) true :=
  baseFull (.defeq_symm _ _ true true (wrapperDefEq h true true (.inr rfl)) ⟨rfl,rfl,.inr rfl⟩)

theorem appCheckConv {g x A A' B : Expr}
    (fn : Core.Check G.1 G.2 g (.pi A B)) (arg : Core.Check G.1 G.2 x A')
    (conv : Core.DefEq G.1 G.2 A' A true)
    (bx : x.lbr = 0) (bb : B.lbr ≤ 1) (cl : closedPair (.app g x) (plug [x] 0 B)) :
    Core.Check G.1 G.2 (.app g x) (plug [x] 0 B) :=
  baseFull (.check_app _ _ _ _ _ _ _ fn (.inl rfl) arg (fun _ => conv)
    (plugCorrect _ (by simp [arrayLbr,bx]) _ _ bb) cl)

theorem famChecked (hit : G.1.constType f 0 formerType 0) : Core.Check G.1 G.2 (fam f) (.sort one) :=
  baseFull (.check_const f 0 0 [] _ _ rfl hit (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)

theorem ctorChecked (hit : G.1.constType k 0 (ctorType f p s m) 0) :
    Core.Check G.1 G.2 (.const k []) (ctorType f p s m) :=
  baseFull (.check_const k 0 0 [] _ _ rfl hit (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)

theorem fieldChecked : Core.Check G.1 G.2 (field s) (syn s) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

theorem ctorAppChecked (h : Slots G p s m) (hit : G.1.constType k 0 (ctorType f p s m) 0) :
    Core.Check G.1 G.2 (ctorApp k s) (fam f) :=
  appCheckConv (G := G) (A := wrapped p s m) (A' := syn s) (B := fam f) (ctorChecked hit)
    fieldChecked (symmDefEq h) rfl (by simp [fam,Expr.lbr]) ⟨rfl,rfl⟩

theorem motiveChecked : Core.Check G.1 G.2 (motive f) (motiveType f) :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

theorem motiveAt {x : Expr} (cx : Core.Check G.1 G.2 x (fam f)) (sx : x.lbr = 0) :
    Core.Check G.1 G.2 (.app (motive f) x) (.sort v) :=
  appCheck (Γ := G) (A := fam f) (B := .sort v) motiveChecked cx sx (by decide)
    ⟨by simp [Expr.lbr,motive,motiveType,fam,sx],rfl⟩

end typing

section sorts
variable {G : Context} {f k r p s m : Nat}

theorem closeOneChecked {d : Nat} {D B : Expr} {i j kk : Level}
    (dom : Core.Check G.1 G.2 D (.sort i)) (cod : Core.Check G.1 G.2 B (.sort j))
    (imax : LIMaxS i j kk) (fresh : (Expr.pi D (bind d 0 B)).fvb ≤ d)
    (bound : (bind d 0 B).lbr ≤ 1) (restore : plug [.fvar d D] 0 (bind d 0 B) = B)
    (cl : (Expr.pi D (bind d 0 B)).lbr = 0) : Core.Check G.1 G.2 (.pi D (bind d 0 B)) (.sort kk) := by
  have opened := plugCorrect [.fvar d D] rfl (bind d 0 B) 0 bound
  rw [restore] at opened
  exact baseFull (.check_pi _ _ _ _ _ _ _ _ _ fresh opened dom (.inl rfl) cod (.inl rfl) imax ⟨cl,rfl⟩)

theorem minorSort (h : Slots G p s m) (hk : G.1.constType k 0 (ctorType f p s m) 0) :
    Core.Check G.1 G.2 (minorType f k s) (.sort v) := by
  have body := motiveAt (G := G) (ctorAppChecked h hk) (by simp [ctorApp,field,Expr.lbr])
  exact closeOneChecked (G := G) (d := 2) (synChecked h) body (by familyImaxFact)
    (by simp [bind,motive,motiveType,ctorApp,field,fam,syn,Expr.fvb,Expr.lbr])
    (by simp [bind,motive,motiveType,ctorApp,field,fam,syn,Expr.fvb,Expr.lbr])
    (by simp [bind,plug,motive,motiveType,ctorApp,field,fam,syn,Expr.fvb,Expr.lbr])
    (by simp [bind,motive,motiveType,ctorApp,field,fam,syn,Expr.fvb,Expr.lbr])

/-- The level of the motive's type `S → Sort v`. -/
def motiveLevel : Level := .max one (.succ v)

theorem recSort (h : Slots G p s m) (hf : G.1.constType f 0 formerType 0)
    (hk : G.1.constType k 0 (ctorType f p s m) 0) :
    Core.Check G.1 G.2 (recType f k s) (.sort (.imax motiveLevel v)) := by
  have famC := famChecked (G := G) (f := f) hf
  have majorC : Core.Check G.1 G.2 (major f) (fam f) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have output := motiveAt (G := G) majorC rfl
  have first := closeOneChecked (G := G) (d := 2) famC output (by familyImaxFact)
    (by simp [bind,motive,motiveType,major,fam,Expr.fvb,Expr.lbr])
    (by simp [bind,motive,motiveType,major,fam,Expr.fvb,Expr.lbr])
    (by simp [bind,plug,motive,motiveType,major,fam,Expr.fvb,Expr.lbr])
    (by simp [bind,motive,motiveType,major,fam,Expr.fvb,Expr.lbr])
  have second := closeOneChecked (G := G) (d := 1) (minorSort h hk) first (by familyImaxFact)
    (by simp [bind,motive,motiveType,minor,minorType,major,fam,Expr.fvb,Expr.lbr,close,ctorApp,field,syn])
    (by simp [bind,motive,motiveType,minor,minorType,major,fam,Expr.fvb,Expr.lbr,close,ctorApp,field,syn])
    (by simp [bind,plug,motive,motiveType,minor,minorType,major,fam,Expr.fvb,Expr.lbr,close,ctorApp,field,syn])
    (by simp [bind,motive,motiveType,minor,minorType,major,fam,Expr.fvb,Expr.lbr,close,ctorApp,field,syn])
  have motSort : Core.Check G.1 G.2 (motiveType f) (.sort motiveLevel) :=
    piCheck (Γ := G) (A := fam f) (B := .sort v) famC (sortChecked G v) (by dsimp [motiveLevel]; familyImaxFact) rfl
  exact closeOneChecked (G := G) (d := 0) motSort second (by dsimp [motiveLevel]; familyImaxFact)
    (by simp [bind,motive,motiveType,minor,minorType,major,fam,Expr.fvb,Expr.lbr,close,ctorApp,field,syn])
    (by simp [bind,motive,motiveType,minor,minorType,major,fam,Expr.fvb,Expr.lbr,close,ctorApp,field,syn])
    (by simp [bind,plug,motive,motiveType,minor,minorType,major,fam,Expr.fvb,Expr.lbr,close,ctorApp,field,syn])
    (by simp [bind,motive,motiveType,minor,minorType,major,fam,Expr.fvb,Expr.lbr,close,ctorApp,field,syn])

end sorts

section certificate
variable {G : Context} {f k r p s m : Nat}

local macro "closeAuto" : tactic => `(tactic|
  simp [closable,agrees,close,bind,motive,motiveType,minor,minorType,major,fam,field,ctorApp,syn,rhs,
    recType,Expr.lbr,Expr.fvb])

theorem closedMinor : ClosePi Abs (.app (motive f) (ctorApp k s)) [field s] (minorType f k s) :=
  closePis [field s] _ (by closeAuto)

theorem closedRec : ClosePi Abs (.app (motive f) (major f)) (pre f k s ++ [major f]) (recType f k s) :=
  closePis [major f,minor f k s,motive f] _ (by closeAuto)

theorem closedRule : CloseLam Abs (.app (minor f k s) (field s)) (pre f k s ++ [field s]) (rhs f k s) :=
  closeLams [field s,minor f k s,motive f] _ (by closeAuto)

local macro "exprAuto" : tactic => `(tactic|
  simp [arrayFvb,closable,agrees,close,bind,plug,pre,motive,motiveType,minor,minorType,major,fam,field,
    ctorApp,syn,rhs,recType,Expr.lbr,Expr.fvb])

theorem ordered : LocalsAfter (pre f k s ++ [major f]) 0 :=
  .locals_after_snoc (pre f k s) (fam f) 0 2 (by exprAuto) (by omega)
    (.locals_after_snoc [motive f] (minorType f k s) 0 1 (by exprAuto) (by omega)
      (.locals_after_snoc [] (motiveType f) 0 0 (by exprAuto) (by omega) (.locals_after_nil _)))

theorem recInst : LInstS (recType f k s) [v] (recType f k s) := by
  autoInst

theorem rhsInst : LInstS (rhs f k s) [v] (rhs f k s) := by
  autoInst

theorem equation (hit : G.1.constType r 1 (recType f k s) 0) :
    Core.Infer G.1 G.2 (.app (apps (.const r [v]) (pre f k s)) (ctorApp k s)) (.app (motive f) (ctorApp k s)) ∧
    Core.Infer G.1 G.2 (.app (minor f k s) (field s)) (.app (motive f) (ctorApp k s)) := by
  have head : Core.Infer G.1 G.2 (.const r [v]) (recType f k s) :=
    baseFull (.infer_const r 1 0 [v] _ _ rfl hit recInst ⟨rfl,rfl⟩)
  have a := appInfer (Γ := G) (x := motive f) head rfl (by exprAuto) ⟨rfl,rfl⟩
  have b := appInfer (Γ := G) (x := minor f k s) a rfl (by exprAuto) ⟨rfl,rfl⟩
  exact ⟨appInfer (Γ := G) (x := ctorApp k s) b (by exprAuto) (by exprAuto) ⟨rfl,rfl⟩,
    appInfer (Γ := G) (baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)) (by exprAuto) (by exprAuto) ⟨rfl,rfl⟩⟩

theorem occConst {c f : Nat} (us : List Level) (h : c ≠ f) :
    Occurs (.const c us) [.const f []] false := by
  have := Occurs.occurs_const c us [.const f []] (decide (c = f) || false)
    (.ind_member_snoc c f [] [] false (.ind_member_nil c))
  simpa [h] using this

theorem wrappedAbsent (hp : p ≠ f) (hs : s ≠ f) (hm : m ≠ f) : Occurs (wrapped p s m) [.const f []] false :=
  .occurs_app _ _ _ false false
    (.occurs_app _ _ _ false false (occConst _ hp) (occConst _ hs)) (occConst _ hm)

theorem oneNorm : LNorm one one :=
  .lnorm_atom _ _ _ (.loffset_succ _ _ _ (.loffset_base _ (fun _ h => nomatch h))) (.inl rfl)

theorem ctorOpen {ann : Nat → Option Nat} (h : Slots G p s m) (hp : ann p = some 2) (hs : ann s ≠ some 0) :
    Opens ann G true 0 (ctorType f p s m) [field s] [wrapped p s m] (fam f) :=
  .pi (.inl rfl) (fun _ => AutoParamStrips.strips_autoParam [one] hp hs (.const m []))
    (.inr (wrapperDefEq h false false (.inl rfl))) (.inr ⟨one,synSort h⟩)
    ⟨by simp [ctorType,wrapped,apps,fam,syn,Expr.fvb],by simp [ctorType,wrapped,apps,fam,syn,Expr.fvb]⟩
    ⟨trivial,rfl,by simp [syn,Expr.fvb],by simp [syn,TermScoped]⟩
    (by simp [ctorType,wrapped,apps,fam,syn,Expr.lbr])
    (.inst_skip _ _ _ rfl (by simp [fam,Expr.lbr])) (.nil _ rfl)

/-- One constructor: a single field whose actual domain is the wrapper, opened with the stripped `Syntax`. -/
theorem constructorCertificate {ann : Nat → Option Nat} {b : Block} {mem : Member} {c : Constructor}
    {GF GR : Context} (hp : ann p = some 2) (hs : ann s ≠ some 0)
    (hpf : p ≠ f) (hsf : s ≠ f) (hmf : m ≠ f)
    (sF : Slots GF p s m) (sR : Slots GR p s m)
    (hfF : GF.1.constType f 0 formerType 0) (hkR : GR.1.constType k 0 (ctorType f p s m) 0)
    (hrR : GR.1.constType r 1 (recType f k s) 0)
    (hb : b = block f k r p s m) (hm' : mem = member f k r p s m) (hc : c = ctor f k p s m) :
    PlainConstructor ann GF GR b mem c [] (pre f k s) (motive f) (minor f k s) one false := by
  subst hb hm' hc
  constructor
  · exact ⟨one,_,piCheck (Γ := GF) (A := wrapped p s m) (B := fam f) (wrappedChecked sF)
      (famChecked hfF) (.limax_same _) rfl,.inl rfl⟩
  · have step := equation (G := GR) hrR
    refine ⟨ctorType f p s m,[field s],[],[wrapped p s m],1,minorType f k s,[one],
      .linst_skip _ _ rfl rfl,
      ctorOpen sF hp hs,rfl,rfl,?_,?_,rfl,?_,rfl,rfl,closedMinor,closedRule,
      rhs f k s,.app (.bvar 1) (.bvar 0),.app (minor f k s) (field s),.app (motive f) (ctorApp k s),
      .app (motive f) (ctorApp k s),rhsInst,?_,?_,step.1,step.2,.inl rfl⟩
    · exact .locals_after_snoc [] _ (arrayFvb (pre f k s)) 2 (by simp [arrayFvb]) (by exprAuto) (.locals_after_nil _)
    · intro a ha
      simp only [List.nil_append,List.mem_singleton] at ha
      subst ha
      exact wrappedAbsent hpf hsf hmf
    · intro i a l ha hl
      cases i with
      | zero =>
        obtain rfl := Option.some.inj ha
        obtain rfl := Option.some.inj hl
        exact ⟨wrappedSort sF,.inr (.geq_eq _ _ _ oneNorm oneNorm)⟩
      | succ i => cases ha
    · repeat' first | apply LamTail.lam_tail_step | exact .lam_tail_nil _
    · exact plugCorrect _ rfl _ 0 (by simp [Expr.lbr,pre])

theorem Slots.withTypes {b : Block} {roles : Roles} {es : List Entry} (h : Slots G p s m)
    (hp : ∀ e ∈ b.entries, e.constant.index ≠ p) : Slots (Families.withTypes G b roles es) p s m := by
  have none : b.entries.find? (fun e => e.constant.index == p) = none :=
    List.find?_eq_none.mpr (by intro e he; simpa using hp e he)
  refine ⟨?_,?_,?_,?_,?_⟩
  · obtain ⟨q,hq⟩ := h.syn; exact ⟨q,.inl hq⟩
  · obtain ⟨q,hq⟩ := h.miss; exact ⟨q,.inl hq⟩
  · obtain ⟨q,ht,hv⟩ := h.wrap; exact ⟨q,.inl ht,hv⟩
  · have := h.cls
    simp [Families.withTypes,none,this]
  · have := h.elim
    simp [Families.withTypes,none,this]

theorem Slots.withColumns {b : Block} {roles : Roles} (h : Slots G p s m)
    (hp : ∀ e ∈ b.entries, e.constant.index ≠ p) : Slots (Families.withColumns G b roles) p s m :=
  ⟨h.syn,h.miss,h.wrap,(Slots.withTypes (es := []) (roles := roles) h hp).cls,
    (Slots.withTypes (es := []) (roles := roles) h hp).elim⟩

theorem memberCertificate {ann : Nat → Option Nat} (roles : Roles) (Γ : Context)
    (hp : ann p = some 2) (hs : ann s ≠ some 0) (hpf : p ≠ f) (hsf : s ≠ f) (hmf : m ≠ f)
    (hpk : p ≠ k) (hpr : p ≠ r) (h : Slots Γ p s m) :
    PlainMember roles ann (Families.withColumns Γ (block f k r p s m) roles) (block f k r p s m) (member f k r p s m) := by
  have fresh : ∀ e ∈ (block f k r p s m).entries, e.constant.index ≠ p := by
    intro e he
    change e ∈ [formerEntry f k r p s m,ctorEntry f k p s m,recEntry f k r p s m] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl
    · exact fun e => hpf e.symm
    · exact fun e => hpk e.symm
    · exact fun e => hpr e.symm
  let B := block f k r p s m
  let C := Families.withColumns Γ B roles
  have sC : Slots C p s m := h.withColumns fresh
  have sF : Slots (Families.withTypes C B roles B.formers) p s m := sC.withTypes fresh
  have sR : Slots (Families.withTypes C B roles B.entries) p s m := sC.withTypes fresh
  have hf : (Families.withTypes C B roles B.formers).1.constType f 0 formerType 0 :=
    .inr ⟨formerEntry f k r p s m,.head _,rfl,rfl,rfl⟩
  have hk : (Families.withTypes C B roles B.entries).1.constType k 0 (ctorType f p s m) 0 :=
    .inr ⟨ctorEntry f k p s m,.tail _ (.head _),rfl,rfl,rfl⟩
  have hr : (Families.withTypes C B roles B.entries).1.constType r 1 (recType f k s) 0 :=
    .inr ⟨recEntry f k r p s m,.tail _ (.tail _ (.head _)),rfl,rfl,rfl⟩
  have hfR : (Families.withTypes C B roles B.entries).1.constType f 0 formerType 0 :=
    .inr ⟨formerEntry f k r p s m,.head _,rfl,rfl,rfl⟩
  refine ⟨rfl,rfl,rfl,⟨.succ one,_,sortChecked _ one,.inl rfl⟩,.occurs_leaf _ _ rfl,?_⟩
  refine ⟨one,one,[],[],[minor f k s],0,2,formerType,formerType,[false],rfl,ordered,
    .linst_skip _ _ rfl rfl,.nil _ rfl,.inl rfl,.inl rfl,rfl,rfl,rfl,rfl,?_,closedRec,
    .imax motiveLevel v,recSort sR hfR hk⟩
  intro i c x flag hc hx hflag
  cases i with
  | zero =>
    obtain rfl := Option.some.inj hc
    obtain rfl := Option.some.inj hx
    obtain rfl := Option.some.inj hflag
    exact constructorCertificate hp hs hpf hsf hmf sF sR hf hk hr rfl rfl rfl
  | succ i => simp [member] at hc

/-- **The ordinary family step** for `inductive S : Type | mk : autoParam Syntax Syntax.missing → S`
over typed `Syntax`, `Syntax.missing` and wrapper slots of the preceding context. -/
theorem familyStep {ann : Nat → Option Nat} (roles : Roles) (Γ : Context)
    (hp : ann p = some 2) (hs : ann s ≠ some 0) (hpf : p ≠ f) (hsf : s ≠ f) (hmf : m ≠ f)
    (hpk : p ≠ k) (hpr : p ≠ r) (hfk : f ≠ k) (hfr : f ≠ r) (hkr : k ≠ r) (h : Slots Γ p s m) :
    FamilyStep roles ann Γ (block f k r p s m) (published roles Γ (block f k r p s m)) := by
  apply FamilyStep.nonrecursive (member f k r p s m) (memberCertificate roles Γ hp hs hpf hsf hmf hpk hpr h).toIndexed
  · simp [Block.entries,Block.formers,Block.constructors,Block.recursors,block,member,ctor,List.zipIdx,
      hfk,hfr,hkr]
  · simp [Block.entries,Block.formers,Block.constructors,Block.recursors,block,member,ctor,List.zipIdx,name]
  · rfl
  · intro e he
    change e ∈ [formerEntry f k r p s m,ctorEntry f k p s m,recEntry f k r p s m] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨rfl,rfl,by simp [formerEntry,member,formerType,exprLpb,lpb,one]⟩
    · exact ⟨rfl,rfl,by simp [ctorEntry,ctor,ctorType,wrapped,apps,fam,syn,exprLpb,lpb,one]⟩
    · exact ⟨by simp [recEntry,member,recType,close,bind,minor,minorType,motive,motiveType,major,fam,field,ctorApp,syn,Expr.fvb],
        by simp [recEntry,member,recType,close,bind,minor,minorType,motive,motiveType,major,fam,field,ctorApp,syn,Expr.lbr],
        by simp [recEntry,member,recType,close,bind,minor,minorType,motive,motiveType,major,fam,field,ctorApp,syn,exprLpb,lpb,v]⟩
  · intro c hc
    change c ∈ [ctor f k p s m] at hc
    obtain rfl := List.mem_singleton.mp hc
    exact ⟨by simp [ctor,rhs,close,bind,minor,minorType,motive,motiveType,fam,field,ctorApp,syn,Expr.fvb],
      by simp [ctor,rhs,close,bind,minor,minorType,motive,motiveType,fam,field,ctorApp,syn,Expr.lbr],
      by simp [block,Bool.toNat,ctor,rhs,close,bind,minor,minorType,motive,motiveType,fam,field,ctorApp,syn,exprLpb,lpb,v]⟩

end certificate

section published
variable {before : Context} {i s m q₁ q₂ : Nat}

/-- The point step's published context carries the slots the family reads: the wrapper just admitted
over the prior `Syntax` and `Syntax.missing` slots. -/
theorem slots_published (hS : before.1.constType s 0 syntaxType q₁)
    (hM : before.1.constType m 0 (.const s []) q₂) :
    Slots (publishPoint before (point i s)) i s m := by
  have idx : (binaryNames.idxOf? Reserved.autoParamName) = none := by
    unfold binaryNames
    decide +kernel
  refine ⟨⟨q₁,.inl hS⟩,⟨q₂,.inl hM⟩,⟨0,.inr ⟨rfl,rfl,rfl⟩,.inr ⟨rfl,rfl⟩⟩,?_,?_⟩
  · simp [publishPoint,publish,point,idx]
  · simp [publishPoint,publish,point]

/-- The ordinary family is admitted right after the wrapper point, from the point's own published slots. -/
theorem familyAfterPoint {ann : Nat → Option Nat} (roles : Roles) {f k r : Nat}
    (hS : before.1.constType s 0 syntaxType q₁) (hM : before.1.constType m 0 (.const s []) q₂)
    (hp : ann i = some 2) (hs : ann s ≠ some 0) (hpf : i ≠ f) (hsf : s ≠ f) (hmf : m ≠ f)
    (hpk : i ≠ k) (hpr : i ≠ r) (hfk : f ≠ k) (hfr : f ≠ r) (hkr : k ≠ r) :
    FamilyStep roles ann (publishPoint before (point i s)) (block f k r i s m)
      (published roles (publishPoint before (point i s)) (block f k r i s m)) :=
  familyStep roles _ hp hs hpf hsf hmf hpk hpr hfk hfr hkr (slots_published hS hM)

end published

end VLean.Core.Families.Example.AutoParamFamily
