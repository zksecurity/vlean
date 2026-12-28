import ConLeche.Model.BasisEq
import Proof.Families.ExampleTyping
import Proof.Families.ExampleLevels
import Proof.TermAdmission.ReservedFamily

/-! The Eq family at arbitrary slots. Every judgment of its admission is
derived here, so the family can be admitted in any context. The derivations
are those of `Proof.TermAdmission.NatWitnessEq`, which fixes the slots. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Equality
open Core Core.Families Core.Families.Example CoreSoundness
open Core.Recursive (baseFull)

/-- The slots of Eq, Eq.refl and Eq.rec. -/
class Slots where
  former : Nat
  ctor : Nat
  recursor : Nat
  distinct : [former, ctor, recursor].Nodup

variable [s : Slots]

/-- Evaluate a closed bound on terms that mention the slots. -/
local macro "evaluate" : tactic => `(tactic| first | decide | exact Nat.le_of_ble_eq_true rfl)

def u := Level.param 1
def v := Level.param 0
def paramType := Expr.sort u
def prop := Expr.sort .zero
def formerType := Admission.QuotientPackage.eqType
def familyHead := Expr.const s.former [u]
def reflHead := Expr.const s.ctor [u]
def A := Expr.fvar 0 paramType
def a := Expr.fvar 1 A
def b := Expr.fvar 4 A
def target (x y : Expr) := apps familyHead [A,x,y]
def refl := apps reflHead [A,a]
def motiveType := Expr.pi A (.pi (apps familyHead [A,a,.bvar 0]) (.sort v))
def motive := Expr.fvar 2 motiveType
def minorType := apps motive [a,refl]
def minor := Expr.fvar 3 minorType
def major := Expr.fvar 5 (target a b)
def pre := [A,a,motive,minor]
/-- The types of the motive and of the minor premise below the binders of the
parameters. -/
def boundMotive := Expr.pi (.bvar 1) (.pi (apps familyHead [.bvar 2,.bvar 1,.bvar 0]) (.sort v))
def boundMinor := apps (.bvar 0) [.bvar 1,apps reflHead [.bvar 2,.bvar 1]]
def recursorType := Expr.pi paramType (.pi (.bvar 0) (.pi boundMotive (.pi boundMinor
  (.pi (.bvar 3) (.pi (apps familyHead [.bvar 4,.bvar 3,.bvar 0]) (apps (.bvar 3) [.bvar 1,.bvar 0]))))))
def rhs := Expr.lam paramType (.lam (.bvar 0) (.lam boundMotive (.lam boundMinor (.bvar 0))))
def constructorType := Expr.pi (.sort v) (.pi (.bvar 0) (apps (.const s.former [v]) [.bvar 1,.bvar 0,.bvar 0]))
def constructor : Constructor := ⟨⟨s.ctor, ConLeche.eqReflName, constructorType⟩, 0, rhs⟩

def member : Member :=
  ⟨⟨s.former, ConLeche.eqName, formerType⟩, 1, [constructor],
    ⟨s.recursor, .str ConLeche.eqName "rec", recursorType⟩, true⟩

def block : Block := ⟨1, 2, [member], false, true⟩

omit s in
private theorem atomicStrips {ann : Nat → Option Nat} {e : Expr}
    (atom : occurrenceLeaf e = true) : Strips ann e e := by
  refine .keep (.spine_head e (fun f a eq => ?_)) (fun c us eq => ?_)
  · subst e; contradiction
  · subst e; contradiction

local macro "openEqBinders" : tactic => `(tactic|
  repeat' first
  | exact .nil _ rfl
  | refine .pi (.inl rfl) (fun _ => atomicStrips rfl) (.inl rfl) (.inl rfl)
        ⟨by evaluate,by evaluate⟩ (by simp [Core.TermScoped,paramType,A,Expr.fvb,Expr.lbr]) rfl (plugCorrect _ rfl _ 0 (by evaluate)) ?_)

omit s in
private theorem openFormer {Γ : Context} {ann : Nat → Option Nat} :
    Opens ann Γ false 0 (.pi paramType (.pi (.bvar 0) (.pi (.bvar 1) prop)))
      [A,a,b] [paramType,A,A] prop := by
  openEqBinders

private theorem openConstructor {Γ : Context} {ann : Nat → Option Nat} :
    Opens ann Γ true 2 (.pi paramType (.pi (.bvar 0) (apps familyHead [.bvar 1,.bvar 0,.bvar 0])))
      [A,a] [paramType,A] (target a a) := by
  openEqBinders

local macro "closeEqBinders" : tactic => `(tactic|
  simp [closable,agrees,close,Example.bind,apps,pre,major,minor,minorType,motive,motiveType,
    A,a,b,paramType,target,refl,familyHead,reflHead,Expr.fvb,Expr.lbr])

private theorem motiveClosed : ClosePi Abs (.pi (target a b) (.sort v)) [b] motiveType :=
  closePis [b] _ (by closeEqBinders)

private theorem recursorClosed : ClosePi Abs (apps motive [b,major]) (pre ++ [b] ++ [major]) recursorType :=
  closePis [major,b,minor,motive,a,A] _ (by closeEqBinders)

private theorem rhsClosed : CloseLam Abs minor pre rhs :=
  closeLams [minor,motive,a,A] _ (by closeEqBinders)

private theorem binderOrder : LocalsAfter (pre ++ [b] ++ [major]) 0 := by
  exact .locals_after_snoc (pre ++ [b]) _ _ _ (by evaluate) (by evaluate)
    (.locals_after_snoc pre _ _ _ (by evaluate) (by evaluate)
      (.locals_after_snoc [A,a,motive] _ _ _ (by evaluate) (by evaluate)
        (.locals_after_snoc [A,a] _ _ _ (by evaluate) (by evaluate)
          (.locals_after_snoc [A] _ _ _ (by evaluate) (by evaluate)
            (.locals_after_snoc [] _ _ _ (by evaluate) (by evaluate) (.locals_after_nil _))))))

local macro "eqUniverseInstantiation" : tactic => `(tactic|
  repeat' first
  | exact .linst_skip _ _ rfl rfl
  | exact .linsts_skip _ _ rfl rfl
  | exact .linstl_skip _ _ rfl
  | exact .linstls_skip _ _ rfl
  | exact .linsta_nil _
  | exact .linstas_nil _
  | exact .lget_last [] _ _ rfl
  | exact .lget_last [_] _ _ rfl
  | exact .lget_prev [_] _ _ _ (by evaluate) (.lget_last [] _ _ rfl)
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
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_param)

omit s in
private theorem formerShift :
    LInst formerType [u] (.pi paramType (.pi (.bvar 0) (.pi (.bvar 1) prop))) := by
  eqUniverseInstantiation

private theorem constructorShift :
    LInst constructorType [u] (.pi paramType (.pi (.bvar 0) (apps familyHead [.bvar 1,.bvar 0,.bvar 0]))) := by
  change LInst (.pi (.sort v) (.pi (.bvar 0) (.app (.app (.app (.const s.former [v]) (.bvar 1)) (.bvar 0)) (.bvar 0))))
    [u] (.pi paramType (.pi (.bvar 0) (.app (.app (.app familyHead (.bvar 1)) (.bvar 0)) (.bvar 0))))
  eqUniverseInstantiation

private theorem rhsIdentity : LInstS rhs [v,u] rhs := by
  eqUniverseInstantiation

private theorem recursorIdentity : LInstS recursorType [v,u] recursorType := by
  eqUniverseInstantiation

variable {Γ : Context}

omit s in
private theorem sortChecked (u : Level) : Core.Check Γ.1 Γ.2 (.sort u) (.sort (.succ u)) :=
  baseFull (.check_sort _ ⟨rfl,rfl⟩)

omit s in
private theorem paramChecked : Core.Check Γ.1 Γ.2 A paramType :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

omit s in
private theorem aChecked : Core.Check Γ.1 Γ.2 a A :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

omit s in
private theorem bChecked : Core.Check Γ.1 Γ.2 b A :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

omit s in
private theorem formerFormed : ∃ w, HasSort Γ formerType w := by
  let A₀ := Expr.fvar 0 (.sort v)
  let one := Level.succ .zero
  let w := Level.max v one
  have wf : Core.Check Γ.1 Γ.2 A₀ (.sort v) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have d₂ : Core.Check Γ.1 Γ.2 (.pi A₀ prop) (.sort w) :=
    piCheck (Γ := Γ) wf (sortChecked .zero) (by familyImaxFact) rfl
  have d₁ : Core.Check Γ.1 Γ.2 (.pi A₀ (.pi A₀ prop)) (.sort w) :=
    piCheck (Γ := Γ) wf d₂ (by familyImaxFact) rfl
  have off : LOffset v v 0 := .loffset_base _ (by intro l h; cases h)
  have succ : LOffset (.succ v) v 1 := .loffset_succ _ _ _ off
  have maxOff : LOffset w w 0 := .loffset_base _ (by simp [w])
  have oneOff : LOffset one .zero 1 :=
    .loffset_succ _ _ _ (.loffset_base _ (by intro l h; cases h))
  have hi : LMaxS (.succ v) w (.max (.succ v) w) :=
    .lmax_plain _ _ _ _ _ _ (by intro h; cases h) (by simp [w]) succ maxOff
      (.inr (.llt_max _ _ _ _ _ _ _ maxOff off (.inl ⟨0,rfl⟩)))
      ⟨.inr (.llt_offset _ _ _ _ _ off succ (by evaluate)),
       .inr (.llt_zero _ _ _ _ _ oneOff succ (by intro h; cases h))⟩ trivial
  exact ⟨.max (.succ v) w,_,piCheck (Γ := Γ) (A := .sort v) (B := .pi (.bvar 0) (.pi (.bvar 1) prop))
    (sortChecked v) d₁ (.limax_pos _ _ _ rfl hi) rfl,.inl rfl⟩

private abbrev atFormer := Expr.pi paramType (.pi (.bvar 0) (.pi (.bvar 1) prop))
private abbrev atCtor := Expr.pi paramType (.pi (.bvar 0) (apps familyHead [.bvar 1,.bvar 0,.bvar 0]))

private theorem checkedFormer (hit : Γ.1.constType s.former 1 formerType 0) :
    Core.Check Γ.1 Γ.2 familyHead atFormer := by
  apply baseFull
  exact .check_const _ _ 0 _ _ _ rfl hit (by eqUniverseInstantiation) ⟨rfl,rfl⟩

private theorem checkedCtor (hit : Γ.1.constType s.ctor 1 constructorType 0) :
    Core.Check Γ.1 Γ.2 reflHead atCtor := by
  apply baseFull
  exact .check_const _ _ 0 _ _ _ rfl hit (by eqUniverseInstantiation) ⟨rfl,rfl⟩

private theorem targetChecked {x y : Expr}
    (former : Core.Check Γ.1 Γ.2 familyHead atFormer)
    (cx : Core.Check Γ.1 Γ.2 x A) (cy : Core.Check Γ.1 Γ.2 y A)
    (sx : x.lbr = 0) (sy : y.lbr = 0) : Core.Check Γ.1 Γ.2 (target x y) prop := by
  have h := appCheck (Γ := Γ) (B := .pi (.bvar 0) (.pi (.bvar 1) prop))
    former paramChecked rfl (by evaluate) ⟨rfl,rfl⟩
  have hx := appCheck (Γ := Γ) (A := A) (B := .pi A prop) h cx sx (by evaluate) ⟨by change max 0 x.lbr = 0; simp [sx],rfl⟩
  exact appCheck (Γ := Γ) (A := A) (B := prop) hx cy sy (by evaluate) ⟨by change max (max 0 x.lbr) y.lbr = 0; simp [sx,sy],rfl⟩

private theorem reflChecked (ctor : Core.Check Γ.1 Γ.2 reflHead atCtor) :
    Core.Check Γ.1 Γ.2 refl (target a a) := by
  have h := appCheck (Γ := Γ) (B := .pi (.bvar 0) (apps familyHead [.bvar 1,.bvar 0,.bvar 0]))
    ctor paramChecked rfl (by evaluate) ⟨rfl,rfl⟩
  exact appCheck (Γ := Γ) (A := A) (B := apps familyHead [A,.bvar 0,.bvar 0]) h aChecked
    rfl (by evaluate) ⟨rfl,rfl⟩

private theorem ctorFormed (hit : Γ.1.constType s.former 1 formerType 0) : HasSort Γ constructorType .zero := by
  let T := Expr.fvar 0 (.sort v)
  let x := Expr.fvar 1 T
  have t : Core.Check Γ.1 Γ.2 T (.sort v) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have xc : Core.Check Γ.1 Γ.2 x T := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have form : Core.Check Γ.1 Γ.2 (.const s.former [v]) formerType :=
    baseFull (.check_const _ _ 0 _ _ _ rfl hit (by eqUniverseInstantiation) ⟨rfl,rfl⟩)
  have f := appCheck (Γ := Γ) (B := .pi (.bvar 0) (.pi (.bvar 1) prop)) form t rfl (by evaluate) ⟨rfl,rfl⟩
  have g := appCheck (Γ := Γ) (A := T) (B := .pi T prop) f xc rfl (by evaluate) ⟨rfl,rfl⟩
  have h := appCheck (Γ := Γ) (A := T) (B := prop) g xc rfl (by evaluate) ⟨rfl,rfl⟩
  have cl := piCheck (Γ := Γ) (A := T) (B := apps (.const s.former [v]) [T,.bvar 0,.bvar 0])
    t h (.limax_zero_r _) rfl
  exact ⟨_,piCheck (Γ := Γ) (A := .sort v)
    (B := .pi (.bvar 0) (apps (.const s.former [v]) [.bvar 1,.bvar 0,.bvar 0]))
    (sortChecked v) cl (.limax_zero_r _) rfl,.inl rfl⟩

omit s in
/-- A Pi whose body `C` opens to `B` at depth `d`. -/
private theorem closedPi {d : Nat} {D B C : Expr} {i j k : Level}
    (dom : Core.Check Γ.1 Γ.2 D (.sort i)) (cod : Core.Check Γ.1 Γ.2 B (.sort j))
    (imax : LIMaxS i j k) (restore : plug [.fvar d D] 0 C = B) (bound : C.lbr ≤ 1)
    (fresh : (Expr.pi D C).fvb ≤ d) (cl : (Expr.pi D C).lbr = 0) :
    Core.Check Γ.1 Γ.2 (.pi D C) (.sort k) := by
  have opened := plugCorrect [.fvar d D] rfl C 0 bound
  rw [restore] at opened
  exact baseFull (.check_pi _ _ _ _ _ _ _ _ _ fresh opened dom (.inl rfl) cod (.inl rfl) imax ⟨cl,rfl⟩)

private theorem motiveAt {x y : Expr}
    (cx : Core.Check Γ.1 Γ.2 x A) (cy : Core.Check Γ.1 Γ.2 y (target a x))
    (sx : x.lbr = 0) (sy : y.lbr = 0) :
    Core.Check Γ.1 Γ.2 (apps motive [x,y]) (.sort v) := by
  have mot : Core.Check Γ.1 Γ.2 motive motiveType := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have atX := appCheck (Γ := Γ) (A := A) (B := .pi (target a (.bvar 0)) (.sort v))
    mot cx sx (by evaluate) ⟨by change max 0 x.lbr = 0; simp [sx],by
      change max (max 0 x.lbr) 0 = 0
      simp [sx]⟩
  exact appCheck (Γ := Γ) (A := target a x) (B := .sort v) atX cy sy (by evaluate)
    ⟨by change max (max 0 x.lbr) y.lbr = 0; simp [sx,sy],rfl⟩

private theorem recFormed (fe : Γ.1.constType s.former 1 formerType 0)
    (ce : Γ.1.constType s.ctor 1 constructorType 0) : ∃ w, Core.Check Γ.1 Γ.2 recursorType (.sort w) := by
  have fam := checkedFormer fe
  have targetTy := targetChecked fam aChecked bChecked rfl rfl
  have ma : Core.Check Γ.1 Γ.2 major (target a b) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have output := motiveAt bChecked ma rfl rfl
  have minorTy := motiveAt aChecked (reflChecked (checkedCtor ce)) rfl rfl
  let middle := Level.imax v (.imax u v)
  let upper := Level.imax (.max u (.succ v)) middle
  have atMajor := closedPi (d := 5) (k := v) (C := apps motive [b,.bvar 0])
    targetTy output (.limax_zero_l _) rfl (by evaluate) (by evaluate) rfl
  have atIndex := closedPi (d := 4) (k := .imax u v)
    (C := .pi (apps familyHead [A,a,.bvar 0]) (apps motive [.bvar 1,.bvar 0]))
    paramChecked atMajor (by familyImaxFact) rfl (by evaluate) (by evaluate) rfl
  have atMinor := closedPi (d := 3) (k := middle)
    (C := .pi A (.pi (apps familyHead [A,a,.bvar 0]) (apps motive [.bvar 1,.bvar 0])))
    minorTy atIndex (by familyImaxFact) rfl (by evaluate) (by evaluate) rfl
  have motBody := piCheck (Γ := Γ) (A := target a b) (B := .sort v) targetTy (sortChecked v) (.limax_zero_l _) rfl
  have motTy : Core.Check Γ.1 Γ.2 motiveType (.sort (.max u (.succ v))) :=
    closedPi (d := 4) paramChecked motBody (by familyImaxFact) rfl (by evaluate) (by evaluate) rfl
  have atMotive := closedPi (d := 2) (k := upper)
    (C := .pi (apps (.bvar 0) [a,refl]) (.pi A (.pi (apps familyHead [A,a,.bvar 0])
      (apps (.bvar 3) [.bvar 1,.bvar 0]))))
    motTy atMinor (by dsimp only [upper,middle]; familyImaxFact) rfl (by evaluate) (by evaluate) rfl
  have atPoint := closedPi (d := 1) (k := .imax u upper)
    (C := .pi (.pi A (.pi (apps familyHead [A,.bvar 1,.bvar 0]) (.sort v)))
      (.pi (apps (.bvar 0) [.bvar 1,apps reflHead [A,.bvar 1]]) (.pi A (.pi (apps familyHead [A,.bvar 3,.bvar 0])
        (apps (.bvar 3) [.bvar 1,.bvar 0])))))
    paramChecked atMotive (by dsimp only [upper,middle]; familyImaxFact) rfl (by evaluate) (by evaluate) rfl
  exact ⟨_,closedPi (d := 0) (k := .imax (.succ u) (.imax u upper)) (sortChecked u) atPoint
    (by dsimp only [upper,middle]; familyImaxFact) rfl (by evaluate) (by evaluate) rfl⟩

private theorem equation (hit : Γ.1.constType s.recursor 2 recursorType 0) :
    Core.Infer Γ.1 Γ.2 (.app (apps (.const s.recursor [v,u]) (pre ++ [a])) refl) minorType ∧
    Core.Infer Γ.1 Γ.2 minor minorType := by
  have recHead : Core.Infer Γ.1 Γ.2 (.const s.recursor [v,u]) recursorType := baseFull (.infer_const s.recursor 2 0 [v,u] recursorType recursorType
    rfl hit recursorIdentity ⟨rfl,rfl⟩)
  have f := appInfer (Γ := Γ) (x := A) recHead rfl (by evaluate) ⟨rfl,rfl⟩
  have g := appInfer (Γ := Γ) (x := a) f rfl (by evaluate) ⟨rfl,rfl⟩
  have h := appInfer (Γ := Γ) (x := motive) g rfl (by evaluate) ⟨rfl,rfl⟩
  have j := appInfer (Γ := Γ) (x := minor) h rfl (by evaluate) ⟨rfl,rfl⟩
  have k := appInfer (Γ := Γ) (x := a) j rfl (by evaluate) ⟨rfl,rfl⟩
  exact ⟨appInfer (Γ := Γ) (x := refl) k rfl (by evaluate) ⟨rfl,rfl⟩,
    baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)⟩

private def formerEntry : Entry := ⟨member.former,.former 0,1⟩
private def constructorEntry : Entry := ⟨constructor.toConstant,.ctor 0 0,1⟩
private def recursorEntry : Entry := ⟨member.recursor,.recursor 0,2⟩

private theorem publishedEntry (Γ : Context) {roles : Roles} {es : List Entry} (e : Entry) (mem : e ∈ es) :
    (withTypes Γ block roles es).1.constType e.constant.index e.universes e.constant.type 0 :=
  Or.inr ⟨e,mem,rfl,rfl,rfl⟩

private theorem constructorAdmission (roles : Roles) (ann : Nat → Option Nat) (Γ : Context) :
    IndexedConstructor ann (withTypes Γ block roles block.formers)
      (withTypes Γ block roles block.entries) block member constructor [A,a] pre motive minor .zero true := by
  constructor
  · exact ⟨.zero,ctorFormed (publishedEntry Γ formerEntry (.head _))⟩
  · refine ⟨_,[],[paramType,A],[],[a],3,minorType,[],
      ⟨constructorShift,openConstructor,rfl,rfl,rfl,.locals_after_nil _,?_,?_⟩,
      ⟨rfl,?_,?_⟩,⟨rfl,.close_pi_nil _ rfl,rhsClosed⟩,
      ⟨rhs,.bvar 0,minor,minorType,minorType,rhsIdentity,?_,?_,?_,?_,.inl rfl⟩⟩
    · intro p hp
      simp only [List.append_nil,List.mem_cons,List.mem_nil_iff,or_false] at hp
      rcases hp with rfl | rfl <;> exact .occurs_leaf _ _ rfl
    · intro p hp
      obtain rfl := List.mem_singleton.mp hp
      exact .occurs_leaf _ _ rfl
    · intro _ _ _ bad
      simp at bad
    · simp
    · repeat' first | exact .lam_tail_nil _ | apply LamTail.lam_tail_step
    · exact plugCorrect _ rfl (.bvar 0) 0 (by evaluate)
    · exact (equation (publishedEntry Γ recursorEntry (.tail _ (.tail _ (.head _))))).1
    · exact (equation (publishedEntry Γ recursorEntry (.tail _ (.tail _ (.head _))))).2

/-- The canonical Eq telescope has two parameters and the endpoint as its
only index. Refl has zero fields and supplies its parameter as that index. -/
theorem certified (roles : Roles) (ann : Nat → Option Nat) (Γ : Context) :
    IndexedMember roles ann Γ block member := by
  refine ⟨rfl,rfl,formerFormed,?_,.zero,.zero,[A,a],[b],[paramType,A],[A],[minor],2,5,_,prop,
    motiveType,[true],⟨rfl,rfl,rfl,formerShift,openFormer,?_,.inl rfl,.inl rfl⟩,⟨rfl,rfl⟩,
    rfl,rfl,?_,⟨binderOrder,motiveClosed,recursorClosed,?_⟩⟩
  · exact .occurs_pi _ _ _ false false (.occurs_leaf _ _ rfl)
      (.occurs_pi _ _ _ false false (.occurs_leaf _ _ rfl)
        (.occurs_pi _ _ _ false false (.occurs_leaf _ _ rfl) (.occurs_leaf _ _ rfl)))
  · intro domain mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨u,_,paramChecked,.inl rfl⟩
  · intro j c x flag hc hx hf
    cases j with
    | zero =>
      obtain rfl := Option.some.inj hc
      obtain rfl := Option.some.inj hx
      obtain rfl := Option.some.inj hf
      exact constructorAdmission _ _ _
    | succ j => simp [member] at hc
  · exact recFormed (publishedEntry Γ formerEntry (.head _)) (publishedEntry Γ constructorEntry (.tail _ (.head _)))

theorem admission (roles : Roles) (ann : Nat → Option Nat) (Γ : Context) :
    FamilyStep roles ann Γ block (published roles Γ block) := by
  apply FamilyStep.nonrecursive member (certified roles ann _)
  · exact s.distinct
  · change [ConLeche.eqName,ConLeche.eqReflName,.str ConLeche.eqName "rec"].Nodup
    decide
  · rfl
  · intro e he
    change e ∈ [formerEntry,constructorEntry,recursorEntry] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> exact ⟨rfl,rfl,by evaluate⟩
  · intro c hc
    change c ∈ [constructor] at hc
    obtain rfl := List.mem_singleton.mp hc
    exact ⟨rfl,rfl,by evaluate⟩

end VLean.EndToEnd.Selection.Equality
