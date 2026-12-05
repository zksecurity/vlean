import Proof.TermAdmission.UserRecursiveExample

set_option autoImplicit false
namespace VLean.TermAdmission.PeanoLE
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (plugCorrect appCheck appInfer piCheck close closable closePis closeLams bind agrees)
open Core.Families.Example.Natural (N Z S L)

/-! The order on Peano: an indexed recursive Prop family with the left
endpoint as parameter and the right endpoint as index. -/

def P := Expr.sort .zero
def F := Expr.const 4 []
def RF := Expr.const 5 []
def ST := Expr.const 6 []
def R := Expr.const 7 []
def leAt (x y : Expr) := Expr.app (.app F x) y

def formerType := Expr.pi N (.pi N P)
def reflType := Expr.pi N (leAt (.bvar 0) (.bvar 0))
def stepType := Expr.pi N (.pi N (.pi (leAt (.bvar 1) (.bvar 0)) (leAt (.bvar 2) (.app S (.bvar 1)))))

def a := Expr.fvar 0 N
def ib := Expr.fvar 4 N
def motType := close true [ib] (.pi (leAt a ib) P)
def motive := Expr.fvar 1 motType
def reflMinorType := Expr.app (.app motive a) (.app RF a)
def minorR := Expr.fvar 2 reflMinorType
def x := Expr.fvar 4 N
def h := Expr.fvar 5 (leAt a x)
def ih := Expr.fvar 6 (.app (.app motive x) h)
def stepApp := apps ST [a,x,h]
def stepMinorType := close true [ih,h,x] (.app (.app motive (.app S x)) stepApp)
def minorS := Expr.fvar 3 stepMinorType
def prefixVars := [a,motive,minorR,minorS]
def major := Expr.fvar 5 (leAt a ib)
def recType := close true [major,ib,minorS,minorR,motive,a] (.app (.app motive ib) major)
def call := Expr.app (.app (apps R prefixVars) x) h
def openedStep := apps minorS [x,h,call]
def reflBody := close false [minorS,minorR,motive,a] minorR
def stepBody := close false [h,x,minorS,minorR,motive,a] openedStep

def root : ConLeche.Name := .str .anonymous "PeanoLE"
def reflCtor : Constructor := ⟨⟨5,root.str "refl",reflType⟩,0,reflBody⟩
def stepCtor : Constructor := ⟨⟨6,root.str "step",stepType⟩,2,stepBody⟩
def member : Member := ⟨⟨4,root,formerType⟩,1,[reflCtor,stepCtor],⟨7,root.str "rec",recType⟩,false⟩
def block : Block := ⟨0,1,[member],true,false⟩


/-! Typing in any context that stores the Peano constants and the formers. -/

section Typing
variable {G : Context}

theorem constAt {i : Nat} {t : Expr} (hit : G.1.constType i 0 t 0)
    (fv : t.fvb = 0) (lv : exprLpb t = 0) (lc : t.lbr = 0) :
    Core.Check G.1 G.2 (.const i []) t :=
  baseFull (.check_const i 0 0 [] _ _ rfl hit (.linsts_skip _ _ fv lv) ⟨rfl,lc⟩)

theorem sortChecked (u : Level) : Core.Check G.1 G.2 (.sort u) (.sort (.succ u)) :=
  baseFull (.check_sort _ ⟨rfl,rfl⟩)

theorem fvarChecked (d : Nat) (A : Expr) (lc : A.lbr = 0) : Core.Check G.1 G.2 (.fvar d A) A :=
  baseFull (.check_fvar _ _ ⟨rfl,lc⟩)

theorem leChecked (hF : G.1.constType 4 0 formerType 0) {u v : Expr}
    (cu : Core.Check G.1 G.2 u N) (cv : Core.Check G.1 G.2 v N) (lu : u.lbr = 0) (lv : v.lbr = 0) :
    Core.Check G.1 G.2 (leAt u v) P := by
  have f := appCheck (Γ := G) (B := .pi N P) (constAt hF rfl rfl rfl) cu lu (by decide)
    ⟨by simp [Expr.lbr,lu],rfl⟩
  exact appCheck (Γ := G) (B := P) f cv lv (by decide) ⟨by simp [Expr.lbr,F,lu,lv],rfl⟩

theorem succChecked (hS : G.1.constType 2 0 (.pi N N) 0) {u : Expr}
    (cu : Core.Check G.1 G.2 u N) (lu : u.lbr = 0) : Core.Check G.1 G.2 (.app S u) N :=
  appCheck (Γ := G) (B := N) (constAt hS rfl rfl rfl) cu lu (by decide)
    ⟨by simp [Expr.lbr,Core.Families.Example.Natural.S,lu],rfl⟩

theorem checkPiAt {d : Nat} {D B : Expr} {i j k : Level}
    (dom : Core.Check G.1 G.2 D (.sort i)) (cod : Core.Check G.1 G.2 B (.sort j))
    (imax : LIMaxS i j k) (fresh : (Expr.pi D (bind d 0 B)).fvb ≤ d)
    (bound : (bind d 0 B).lbr ≤ 1) (restore : Example.plug [.fvar d D] 0 (bind d 0 B) = B)
    (cl : (Expr.pi D (bind d 0 B)).lbr = 0) : Core.Check G.1 G.2 (.pi D (bind d 0 B)) (.sort k) := by
  have opened := plugCorrect [.fvar d D] rfl (bind d 0 B) 0 bound
  rw [restore] at opened
  exact baseFull (.check_pi _ _ _ _ _ _ _ _ _ fresh opened dom (.inl rfl) cod (.inl rfl) imax ⟨cl,rfl⟩)

theorem formerFormed (hN : G.1.constType 0 0 (.sort L) 0) : HasSort G formerType L := by
  have n := constAt (G := G) hN rfl rfl rfl
  have inner := piCheck (Γ := G) (A := N) (B := P) n (sortChecked .zero) (.limax_same _) rfl
  exact ⟨_,piCheck (Γ := G) (A := N) (B := .pi N P) n inner (.limax_same _) rfl,.inl rfl⟩

theorem reflFormed (hN : G.1.constType 0 0 (.sort L) 0) (hF : G.1.constType 4 0 formerType 0) :
    HasSort G reflType .zero := by
  have n := constAt (G := G) hN rfl rfl rfl
  have y := fvarChecked (G := G) 0 N rfl
  exact ⟨_,piCheck (Γ := G) (A := N) (B := leAt (.bvar 0) (.bvar 0)) n
    (leChecked hF y y rfl rfl) (.limax_zero_r _) rfl,.inl rfl⟩

theorem stepFormed (hN : G.1.constType 0 0 (.sort L) 0) (hS : G.1.constType 2 0 (.pi N N) 0)
    (hF : G.1.constType 4 0 formerType 0) : HasSort G stepType .zero := by
  have n := constAt (G := G) hN rfl rfl rfl
  let y0 := Expr.fvar 0 N
  let y1 := Expr.fvar 1 N
  have c0 := fvarChecked (G := G) 0 N rfl
  have c1 := fvarChecked (G := G) 1 N rfl
  have dom := leChecked hF c0 c1 rfl rfl
  have cod := leChecked hF c0 (succChecked hS c1 rfl) rfl rfl
  have inner := piCheck (Γ := G) (A := leAt y0 y1) (B := leAt y0 (.app S y1)) dom cod (.limax_same _) rfl
  have mid := piCheck (Γ := G) (A := N) (B := .pi (leAt y0 (.bvar 0)) (leAt y0 (.app S (.bvar 1))))
    n inner (.limax_zero_r _) rfl
  exact ⟨_,piCheck (Γ := G) (A := N)
    (B := .pi N (.pi (leAt (.bvar 1) (.bvar 0)) (leAt (.bvar 2) (.app S (.bvar 1))))) n mid
    (.limax_zero_r _) rfl,.inl rfl⟩

end Typing

/-! The recursive family certificate. -/

local macro "closeBinders" : tactic => `(tactic|
  simp [Example.closable,Example.agrees,Example.close,Example.bind,apps,prefixVars,minorS,minorR,stepMinorType,reflMinorType,motive,motType,
    major,a,ib,x,h,ih,leAt,F,RF,ST,R,P,N,S,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,
    call,openedStep,stepApp,recursiveFamily,block,member,universes,Expr.fvb,Expr.lbr])

section Certificate
open CoreSoundness.IotaWitness (spine)
variable {Γ : Context} {roles : Roles} {ann : Nat → Option Nat}

abbrev ΓF (Γ : Context) (roles : Roles) := withTypes Γ block roles block.formers
abbrev ΓR (Γ : Context) (roles : Roles) := withTypes Γ block roles block.entries

def formerEntry : Entry := ⟨member.former,.former 0,0⟩
def reflEntry : Entry := ⟨reflCtor.toConstant,.ctor 0 0,0⟩
def stepEntry : Entry := ⟨stepCtor.toConstant,.ctor 0 1,0⟩
def recEntry : Entry := ⟨member.recursor,.recursor 0,0⟩

theorem entries : block.entries = [formerEntry,reflEntry,stepEntry,recEntry] := rfl

theorem storedF {es : List Entry} (mem : formerEntry ∈ es) :
    (withTypes Γ block roles es).1.constType 4 0 formerType 0 := .inr ⟨_,mem,rfl,rfl,rfl⟩
theorem storedRefl {es : List Entry} (mem : reflEntry ∈ es) :
    (withTypes Γ block roles es).1.constType 5 0 reflType 0 := .inr ⟨_,mem,rfl,rfl,rfl⟩
theorem storedStep {es : List Entry} (mem : stepEntry ∈ es) :
    (withTypes Γ block roles es).1.constType 6 0 stepType 0 := .inr ⟨_,mem,rfl,rfl,rfl⟩
theorem storedRec {es : List Entry} (mem : recEntry ∈ es) :
    (withTypes Γ block roles es).1.constType 7 0 recType 0 := .inr ⟨_,mem,rfl,rfl,rfl⟩

theorem fToF : (ΓF Γ roles).1.constType 4 0 formerType 0 := storedF (.head _)
theorem fToR : (ΓR Γ roles).1.constType 4 0 formerType 0 := storedF (.head _)
theorem reflToR : (ΓR Γ roles).1.constType 5 0 reflType 0 := storedRefl (.tail _ (.head _))
theorem stepToR : (ΓR Γ roles).1.constType 6 0 stepType 0 := storedStep (.tail _ (.tail _ (.head _)))
theorem recToR : (ΓR Γ roles).1.constType 7 0 recType 0 :=
  storedRec (.tail _ (.tail _ (.tail _ (.head _))))

theorem stripN (h0 : ann 0 = none) : Strips ann N N :=
  .keep (.spine_head _ (fun _ _ eq => nomatch eq)) (fun c us eq => by
    cases eq; simp [h0])

theorem stripLe (h4 : ann 4 = none) (u v : Expr) : Strips ann (leAt u v) (leAt u v) :=
  .keep (spine 4 [] [u,v]) (fun c us eq => by cases eq; simp [h4])

theorem atomicStrip {e : Expr} (atom : occurrenceLeaf e = true) : Strips ann e e := by
  refine .keep (.spine_head e (fun f a eq => ?_)) (fun c us eq => ?_)
  · subst e; contradiction
  · subst e; contradiction

local macro "openBinder" : tactic => `(tactic|
  refine .pi (.inl rfl) ?_ (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
      (by simp [Core.TermScoped,a,x,h,leAt,F,N,Core.Families.Example.Natural.N,Expr.fvb,Expr.lbr])
      rfl (plugCorrect _ rfl _ 0 (by decide)) ?_)

theorem openFormer (h0 : ann 0 = none) :
    Opens ann (ΓF Γ roles) false 0 formerType [a,ib] [N,N] P := by
  openBinder
  · intro _; exact stripN h0
  · openBinder
    · intro _; exact stripN h0
    · exact .nil _ rfl

theorem openRefl : Opens ann (ΓF Γ roles) true 1 reflType [a] [N] (leAt a a) := by
  openBinder
  · simp
  · exact .nil _ rfl

theorem openStep (h0 : ann 0 = none) (h4 : ann 4 = none) :
    Opens ann (ΓF Γ roles) true 1 stepType [a,x,h] [N,N,leAt a x] (leAt a (.app S x)) := by
  openBinder
  · simp
  · openBinder
    · intro _; exact stripN h0
    · openBinder
      · intro _; exact stripLe h4 _ _
      · exact .nil _ rfl

section Recursor

def atMajor := Expr.app (.app motive ib) major
def stepBodyType := Expr.app (.app motive (.app S x)) stepApp

theorem motiveApplied {G : Context} (mot : Core.Check G.1 G.2 motive motType) {u v : Expr}
    (cu : Core.Check G.1 G.2 u N) (cv : Core.Check G.1 G.2 v (leAt a u)) (lu : u.lbr = 0) (lv : v.lbr = 0) :
    Core.Check G.1 G.2 (.app (.app motive u) v) P := by
  have f := appCheck (Γ := G) (B := .pi (leAt a (.bvar 0)) P) mot cu lu (by decide)
    ⟨by simp [Expr.lbr,motive,lu],by simp [Expr.lbr,Example.plug,leAt,F,a,lu,P]⟩
  exact appCheck (Γ := G) (B := P) f cv lv (by decide) ⟨by simp [Expr.lbr,motive,lu,lv],rfl⟩

theorem stepAppChecked {G : Context} (hST : G.1.constType 6 0 stepType 0) :
    Core.Check G.1 G.2 stepApp (leAt a (.app S x)) := by
  have st := constAt (G := G) hST rfl rfl rfl
  have f := appCheck (Γ := G) (B := .pi N (.pi (leAt (.bvar 1) (.bvar 0)) (leAt (.bvar 2) (.app S (.bvar 1)))))
    st (fvarChecked 0 N rfl) rfl (by decide) ⟨rfl,rfl⟩
  have g := appCheck (Γ := G) (B := .pi (leAt a (.bvar 0)) (leAt a (.app S (.bvar 1))))
    f (fvarChecked 4 N rfl) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (B := leAt a (.app S x)) g (fvarChecked 5 (leAt a x) rfl) rfl (by decide) ⟨rfl,rfl⟩

theorem motTypeChecked {G : Context} (hN : G.1.constType 0 0 (.sort L) 0)
    (hF : G.1.constType 4 0 formerType 0) : Core.Check G.1 G.2 motType (.sort L) := by
  have n := constAt (G := G) hN rfl rfl rfl
  have inner := piCheck (Γ := G) (A := leAt a ib) (B := P)
    (leChecked hF (fvarChecked 0 N rfl) (fvarChecked 4 N rfl) rfl rfl) (sortChecked .zero) (.limax_zero_l _) rfl
  exact checkPiAt (G := G) (d := 4) n inner (.limax_same _) (by decide) (by decide) rfl rfl

theorem reflMinorChecked {G : Context} (hRF : G.1.constType 5 0 reflType 0) : Core.Check G.1 G.2 reflMinorType P := by
  have r := appCheck (Γ := G) (B := leAt (.bvar 0) (.bvar 0)) (constAt hRF rfl rfl rfl)
    (fvarChecked 0 N rfl) rfl (by decide) ⟨rfl,rfl⟩
  exact motiveApplied (fvarChecked 1 motType rfl) (fvarChecked 0 N rfl) r rfl rfl

theorem stepMinorChecked {G : Context} (hN : G.1.constType 0 0 (.sort L) 0) (hS : G.1.constType 2 0 (.pi N N) 0)
    (hF : G.1.constType 4 0 formerType 0) (hST : G.1.constType 6 0 stepType 0) :
    Core.Check G.1 G.2 stepMinorType P := by
  have mot := fvarChecked (G := G) 1 motType rfl
  have cx := fvarChecked (G := G) 4 N rfl
  have ch := fvarChecked (G := G) 5 (leAt a x) rfl
  have body : Core.Check G.1 G.2 stepBodyType P :=
    motiveApplied mot (succChecked hS cx rfl) (stepAppChecked hST) rfl rfl
  have ihDom : Core.Check G.1 G.2 (.app (.app motive x) h) P := motiveApplied mot cx ch rfl rfl
  have c1 := checkPiAt (G := G) (d := 6) ihDom body (.limax_same _) (by decide) (by decide) rfl rfl
  have c2 := checkPiAt (G := G) (d := 5) (leChecked hF (fvarChecked 0 N rfl) cx rfl rfl) c1
    (.limax_same _) (by decide) (by decide) rfl rfl
  exact checkPiAt (G := G) (d := 4) (constAt hN rfl rfl rfl) c2 (.limax_zero_r _) (by decide) (by decide) rfl rfl

theorem sortRecursor (hN : Γ.1.constType 0 0 (.sort L) 0) (hS : Γ.1.constType 2 0 (.pi N N) 0) :
    Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 recType P := by
  let G := ΓR Γ roles
  have n : G.1.constType 0 0 (.sort L) 0 := .inl hN
  have s : G.1.constType 2 0 (.pi N N) 0 := .inl hS
  have cm : Core.Check G.1 G.2 atMajor P :=
    motiveApplied (fvarChecked 1 motType rfl) (fvarChecked 4 N rfl) (fvarChecked 5 (leAt a ib) rfl) rfl rfl
  have e1 := checkPiAt (G := G) (d := 5)
    (leChecked fToR (fvarChecked 0 N rfl) (fvarChecked 4 N rfl) rfl rfl) cm (.limax_same _)
    (by decide) (by decide) rfl rfl
  have e2 := checkPiAt (G := G) (d := 4) (constAt n rfl rfl rfl) e1 (.limax_zero_r _)
    (by decide) (by decide) rfl rfl
  have e3 := checkPiAt (G := G) (d := 3) (stepMinorChecked n s fToR stepToR) e2 (.limax_same _)
    (by decide) (by decide) rfl rfl
  have e4 := checkPiAt (G := G) (d := 2) (reflMinorChecked reflToR) e3 (.limax_same _)
    (by decide) (by decide) rfl rfl
  have e5 := checkPiAt (G := G) (d := 1) (motTypeChecked n fToR) e4 (.limax_zero_r _)
    (by decide) (by decide) rfl rfl
  exact checkPiAt (G := G) (d := 0) (constAt n rfl rfl rfl) e5 (.limax_zero_r _)
    (by decide) (by decide) rfl rfl

end Recursor

section Constructors

theorem nOccurs : Occurs N [recursiveFamily block member] false :=
  .occurs_const 0 [] _ false (.ind_member_snoc 0 4 [] [] false (.ind_member_nil _))

theorem fOccurs : Occurs F [recursiveFamily block member] true :=
  .occurs_const 4 [] _ true (.ind_member_snoc 4 4 [] [] false (.ind_member_nil _))

theorem leIndApp : IndApp (leAt a x) [recursiveFamily block member] 0 [] [a] 1 :=
  .ind_app _ _ _ _ 0 4 1 [] [] (spine 4 [] [a,x]) (.get_last [] _ _ rfl)
    (.ind_args_snoc [a] [a] _ x (.ind_args_base _ _) (.occurs_leaf _ _ rfl)) rfl

theorem inferRec {G : Context} (hit : G.1.constType 7 0 recType 0) :
    Core.Infer G.1 G.2 (apps R prefixVars) (.pi N (.pi (leAt a (.bvar 0)) (.app (.app motive (.bvar 1)) (.bvar 0)))) := by
  have r : Core.Infer G.1 G.2 R recType :=
    baseFull (.infer_const 7 0 0 [] _ _ rfl hit (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)
  have f := appInfer (Γ := G) (x := a) r rfl (by decide) ⟨rfl,rfl⟩
  have g := appInfer (Γ := G) (x := motive) f rfl (by decide) ⟨rfl,rfl⟩
  have n := appInfer (Γ := G) (x := minorR) g rfl (by decide) ⟨rfl,rfl⟩
  exact appInfer (Γ := G) (x := minorS) n rfl (by decide) ⟨rfl,rfl⟩

theorem reflEquation :
    IndexedEquation (ΓR Γ roles) 0 prefixVars [] [a] R (.app RF a) reflBody := by
  constructor
  refine ⟨reflBody,.bvar 1,minorR,reflMinorType,reflMinorType,.linsts_skip _ _ rfl rfl,?_,?_,?_,?_,.inl rfl⟩
  · repeat' first | exact .lam_tail_nil _ | apply LamTail.lam_tail_step
  · exact plugCorrect _ rfl (.bvar 1) 0 (by decide)
  · have f := appInfer (Γ := ΓR Γ roles) (x := a) (inferRec recToR) rfl (by decide) ⟨rfl,rfl⟩
    exact appInfer (Γ := ΓR Γ roles) (x := .app RF a) f rfl (by decide) ⟨rfl,rfl⟩
  · exact baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)

def stepTail : Expr := apps (.bvar 2)
  [.bvar 1,.bvar 0,apps R [.bvar 5,.bvar 4,.bvar 3,.bvar 2,.bvar 1,.bvar 0]]

theorem stepEquation :
    IndexedEquation (ΓR Γ roles) 0 prefixVars [x,h] [.app S x] R stepApp stepBody := by
  constructor
  refine ⟨stepBody,stepTail,openedStep,stepBodyType,stepBodyType,.linsts_skip _ _ rfl rfl,?_,?_,?_,?_,.inl rfl⟩
  · repeat' first | exact .lam_tail_nil _ | apply LamTail.lam_tail_step
  · exact plugCorrect _ rfl _ 0 (by decide)
  · have f := appInfer (Γ := ΓR Γ roles) (x := .app S x) (inferRec recToR) rfl (by decide) ⟨rfl,rfl⟩
    exact appInfer (Γ := ΓR Γ roles) (x := stepApp) f rfl (by decide) ⟨rfl,rfl⟩
  · have m : Core.Infer (ΓR Γ roles).1 (ΓR Γ roles).2 minorS stepMinorType := baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
    have f := appInfer (Γ := ΓR Γ roles) (x := x) m rfl (by decide) ⟨rfl,rfl⟩
    have g := appInfer (Γ := ΓR Γ roles) (x := h) f rfl (by decide) ⟨rfl,rfl⟩
    exact appInfer (Γ := ΓR Γ roles) (x := call) g rfl (by decide) ⟨rfl,rfl⟩

theorem reflCert (hN : Γ.1.constType 0 0 (.sort L) 0) :
    RecursiveConstructor ann (ΓF Γ roles) (ΓR Γ roles) block member reflCtor [a] prefixVars
      motive minorR .zero true false := by
  refine ⟨⟨.zero,reflFormed (.inl hN) fToF⟩,reflType,[],[N],[],[a],[],[],[],[],2,reflMinorType,[],
    ⟨.linst_skip _ _ rfl rfl,openRefl,rfl,rfl,rfl,?_,.locals_after_nil _,?_,?_⟩,
    ⟨rfl,?_,?_⟩,.nil,by simp [RecursiveSeparation],⟨rfl,.locals_after_nil _,.close_pi_nil _ rfl,?_⟩,reflEquation⟩
  · exact .locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _)
  · intro d hd; obtain rfl := List.mem_singleton.mp hd; exact nOccurs
  · intro d hd; obtain rfl := List.mem_singleton.mp hd; exact .occurs_leaf _ _ rfl
  · intro i d l hd; simp at hd
  · simp
  · exact closeLams [minorS,minorR,motive,a] _ (by closeBinders)

theorem stepFields :
    RecursiveFields ann (ΓF Γ roles) block member [a] (max (arrayFvb [x,h]) (arrayFvb prefixVars))
      motive (apps R prefixVars) [x,h] [N,leAt a x] [ih] [call] [N,leAt a x] [h] true := by
  refine .recursive [x] [N] [] [] [N] [] [] [] [x] h (leAt a x) (leAt a x) (leAt a x)
    (.app (.app motive x) h) call 6 false ?_ ?_ rfl leIndApp (.close_pi_nil _ rfl) (.close_lam_nil _ rfl)
  · exact .plain [] [] [] [] [] [] x N false .nil nOccurs
  · refine ⟨?_,?_,.locals_after_nil _,.nil _ rfl,.inl rfl,by simp⟩
    · exact .occurs_app _ _ _ true false (.occurs_app _ _ _ true false fOccurs (.occurs_leaf _ _ rfl))
        (.occurs_leaf _ _ rfl)
    · exact .uniform_app _ _ _ _ _
        (.uniform_target _ _ _ _ 0 (.ind_app _ _ _ _ 0 4 0 [] [] (spine 4 [] [a]) (.get_last [] _ _ rfl)
          (.ind_args_base _ _) rfl))
        (.uniform_plain _ _ _ _ (.occurs_leaf _ _ rfl))

theorem stepCert (hN : Γ.1.constType 0 0 (.sort L) 0) (hS : Γ.1.constType 2 0 (.pi N N) 0)
    (h0 : ann 0 = none) (h4 : ann 4 = none) :
    RecursiveConstructor ann (ΓF Γ roles) (ΓR Γ roles) block member stepCtor [a] prefixVars
      motive minorS .zero false true := by
  refine ⟨⟨.zero,stepFormed (.inl hN) (.inl hS) fToF⟩,stepType,[x,h],[N],[N,leAt a x],[.app S x],[ih],[call],
    [N,leAt a x],[h],3,stepMinorType,[L,.zero],
    ⟨.linst_skip _ _ rfl rfl,openStep h0 h4,rfl,rfl,rfl,?_,?_,?_,?_⟩,
    ⟨rfl,?_,?_⟩,stepFields,?_,⟨rfl,?_,?_,?_⟩,stepEquation⟩
  · exact .locals_after_snoc [a,x] _ _ _ (by decide) (by decide)
      (.locals_after_snoc [a] _ _ _ (by decide) (by decide)
        (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _)))
  · exact .locals_after_snoc [x] _ _ _ (by decide) (by decide)
      (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _))
  · intro d hd; obtain rfl := List.mem_singleton.mp hd; exact nOccurs
  · intro d hd; obtain rfl := List.mem_singleton.mp hd
    exact .occurs_app _ _ _ false false
      (.occurs_const 2 [] _ false (.ind_member_snoc 2 4 [] [] false (.ind_member_nil _))) (.occurs_leaf _ _ rfl)
  · intro i d l hd hl
    match i, hd, hl with
    | 0, hd, hl =>
      obtain rfl := Option.some.inj hd
      obtain rfl := Option.some.inj hl
      exact ⟨⟨_,constAt (G := ΓF Γ roles) (Or.inl hN) rfl rfl rfl,.inl rfl⟩,.inl .lz_zero⟩
    | 1, hd, hl =>
      obtain rfl := Option.some.inj hd
      obtain rfl := Option.some.inj hl
      exact ⟨⟨_,leChecked fToF (fvarChecked 0 N rfl) (fvarChecked 4 N rfl) rfl rfl,.inl rfl⟩,.inl .lz_zero⟩
  · simp only [Bool.false_eq_true,false_iff]
    intro all
    have no := all 0 x L rfl rfl
    simp [L,Level.isZero,x] at no
  · constructor
    · intro i j depth T D hi hr before hj
      have ilt : i < 2 := (List.getElem?_eq_some_iff.mp hi).1
      have jlt : j < 2 := (List.getElem?_eq_some_iff.mp hj).1
      have zero : i = 0 := by omega
      subst i
      have eq : Expr.fvar depth T = x := (Option.some.inj hi).symm
      rw [eq] at hr
      change x ∈ [h] at hr
      simp [x,h] at hr
    · simp [h,x,usesLocal,Core.Families.Example.Natural.S]
  · exact .locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _)
  · exact closePis [ih,h,x] _ (by closeBinders)
  · exact closeLams [h,x,minorS,minorR,motive,a] _ (by closeBinders)

end Constructors

theorem certificate (hN : Γ.1.constType 0 0 (.sort L) 0) (hS : Γ.1.constType 2 0 (.pi N N) 0)
    (h0 : ann 0 = none) (h4 : ann 4 = none) :
    RecursiveMember roles ann (withColumns Γ block roles) block member := by
  refine ⟨rfl,rfl,⟨L,formerFormed (G := withColumns Γ block roles) hN⟩,?_,.zero,.zero,[a],[ib],[N],[N],
    [minorR,minorS],1,5,formerType,P,motType,[true,false],[false,true],
    ⟨rfl,rfl,rfl,.linst_skip _ _ rfl rfl,openFormer h0,?_,.inl rfl,.inl rfl⟩,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,?_,
    ⟨?_,?_,?_,⟨_,sortRecursor (Γ := withColumns Γ block roles) hN hS⟩⟩⟩
  · exact .occurs_pi _ _ _ false false nOccurs (.occurs_pi _ _ _ false false nOccurs (.occurs_leaf _ _ rfl))
  · intro d hd; obtain rfl := List.mem_singleton.mp hd
    exact ⟨_,_,constAt (G := ΓF (withColumns Γ block roles) roles) (Or.inl hN) rfl rfl rfl,.inl rfl⟩
  · intro i c m erased rec hc hm he hr
    match i, hc, hm, he, hr with
    | 0, hc, hm, he, hr =>
      obtain rfl := Option.some.inj hc
      obtain rfl := Option.some.inj hm
      obtain rfl := Option.some.inj he
      obtain rfl := Option.some.inj hr
      exact reflCert (Γ := withColumns Γ block roles) hN
    | 1, hc, hm, he, hr =>
      obtain rfl := Option.some.inj hc
      obtain rfl := Option.some.inj hm
      obtain rfl := Option.some.inj he
      obtain rfl := Option.some.inj hr
      exact stepCert (Γ := withColumns Γ block roles) hN hS h0 h4
  · exact .locals_after_snoc (prefixVars ++ [ib]) _ _ _ (by decide) (by decide)
      (.locals_after_snoc prefixVars _ _ _ (by decide) (by decide)
        (.locals_after_snoc [a,motive,minorR] _ _ _ (by decide) (by decide)
          (.locals_after_snoc [a,motive] _ _ _ (by decide) (by decide)
            (.locals_after_snoc [a] _ _ _ (by decide) (by decide)
              (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _))))))
  · exact closePis [ib] _ (by closeBinders)
  · exact closePis [major,ib,minorS,minorR,motive,a] _ (by closeBinders)

theorem typeBounds : ∀ e ∈ block.entries, Closed e.universes e.constant.type := by
  intro e he
  rw [entries] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl,by decide⟩

theorem ruleBounds : ∀ c ∈ member.ctors, Closed 0 c.rhs := by
  intro c hc
  change c ∈ [reflCtor,stepCtor] at hc
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hc
  rcases hc with rfl | rfl <;> exact ⟨rfl,rfl,by decide⟩

theorem familyStep (hN : Γ.1.constType 0 0 (.sort L) 0) (hS : Γ.1.constType 2 0 (.pi N N) 0)
    (h0 : ann 0 = none) (h4 : ann 4 = none) :
    FamilyStep roles ann Γ block (published roles Γ block) :=
  .recursive member (certificate hN hS h0 h4) (by decide) (by decide) rfl typeBounds ruleBounds

end Certificate

/-! Admission after the Peano block. -/

section Admission

abbrev prior : List Declaration := [.family UserRecursive.block]
abbrev roles := Reserved.roles (canonical prior)
abbrev annotations := Reserved.annotations (canonical prior)
abbrev before := UserRecursive.before
abbrev after := published roles before block

theorem beforeN : before.1.constType 0 0 (.sort L) 0 := .inr ⟨_,.head _,rfl,rfl,rfl⟩
theorem beforeZ : before.1.constType 1 0 N 0 := .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩
theorem beforeS : before.1.constType 2 0 (.pi N N) 0 := .inr ⟨_,.tail _ (.tail _ (.head _)),rfl,rfl,rfl⟩

theorem unprotected : ∀ e ∈ block.entries, e.constant.name ∉ Reserved.protectedNames := by
  intro e mem
  rw [entries] at mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> decide

theorem fresh : ∀ e ∈ block.entries, Fresh before e.constant.index := by
  intro e mem
  rw [entries] at mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;>
  · rintro n t q (old | ⟨e,he,eq,_,_⟩)
    · exact old.elim
    · change e ∈ [_,_,_,_] at he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> cases eq

theorem newNames : NewNames prior (.family block) := by
  intro c hc prev hp old ho
  obtain rfl : prev = .family UserRecursive.block := List.mem_singleton.mp hp
  change c ∈ [_,_,_,_] at hc
  change old ∈ [_,_,_,_] at ho
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hc ho
  rcases hc with rfl | rfl | rfl | rfl <;> rcases ho with rfl | rfl | rfl | rfl <;> decide

theorem unmatched : Reserved.blockMatches (canonical []) UserRecursive.block = false := by decide

theorem canonicalNone (i : Nat) : canonical prior i = none := by
  change (match (Declaration.family UserRecursive.block).constants.lookup i with
    | some n => if Reserved.blockMatches (canonical []) UserRecursive.block then some n else none
    | none => none) = none
  rw [unmatched]
  split <;> rfl

theorem annotationsNone (i : Nat) : annotations i = none := by
  simp [annotations,Reserved.annotations,canonicalNone]

theorem reaches : Admits [.family block,.family UserRecursive.block] after :=
  .family UserRecursive.reachesFamily fresh newNames (fun e mem pin => (unprotected e mem pin).elim)
    (familyStep beforeN beforeS (annotationsNone 0) (annotationsNone 4))

end Admission

end VLean.TermAdmission.PeanoLE
