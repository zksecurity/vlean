import Proof.TermAdmission.PeanoLEBlock

set_option autoImplicit false
namespace VLean.TermAdmission.AccLarge
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (plug plugCorrect appCheck appInfer piCheck close closable closePis closeLams bind
  bindCorrect agrees)
open Core.Families.Example.Natural (N Z S L)
open CoreSoundness.IotaWitness (spine)
open PeanoLE (P constAt sortChecked fvarChecked checkPiAt)

/-! Accessibility for the constantly false relation on the user Peano type:
`Acc : N → Prop` with `intro : (i : N) → ((j : N) → False → Acc j) → Acc i`.
The recursive field is function valued and lives in Prop, and the only
other field is the result index, so the family eliminates into every
universe. -/

def U := Level.param 0
def F := Expr.const 4 []
def C := Expr.const 5 []
def accAt (x : Expr) := Expr.app F x
def falseP := Expr.pi P (.bvar 0)
def fieldType := Expr.pi N (.pi falseP (accAt (.bvar 1)))
def formerType := Expr.pi N P
def ctorType := Expr.pi N (.pi fieldType (accAt (.bvar 1)))

def iv := Expr.fvar 2 N
def fld := Expr.fvar 3 fieldType
def jv := Expr.fvar 4 N
def pv := Expr.fvar 5 falseP
def majorV := Expr.fvar 3 (accAt iv)

def motTypeAt (u : Level) := close true [iv] (.pi (accAt iv) (.sort u))
def motiveAt (u : Level) := Expr.fvar 0 (motTypeAt u)
def hypTypeAt (u : Level) := close true [pv,jv] (.app (.app (motiveAt u) jv) (apps fld [jv,pv]))
def hypAt (u : Level) := Expr.fvar 4 (hypTypeAt u)
def minorTypeAt (u : Level) :=
  close true [hypAt u,fld,iv] (.app (.app (motiveAt u) iv) (apps C [iv,fld]))
def minorAt (u : Level) := Expr.fvar 1 (minorTypeAt u)
def recTypeAt (u : Level) :=
  close true [majorV,iv,minorAt u,motiveAt u] (.app (.app (motiveAt u) iv) majorV)
def callAt (u : Level) :=
  close false [pv,jv] (.app (apps (.const 6 [u]) [motiveAt u,minorAt u,jv]) (apps fld [jv,pv]))
def rhsAt (u : Level) :=
  close false [fld,iv,minorAt u,motiveAt u] (apps (minorAt u) [iv,fld,callAt u])

abbrev motType := motTypeAt U
abbrev motive := motiveAt U
abbrev hypType := hypTypeAt U
abbrev hyp := hypAt U
abbrev minorType := minorTypeAt U
abbrev minor := minorAt U
abbrev recType := recTypeAt U
abbrev call := callAt U
abbrev rhs := rhsAt U
abbrev R := Expr.const 6 [U]
abbrev prefixVars := [motive,minor]

def root : ConLeche.Name := .str .anonymous "AccFalse"
def ctor : Constructor := ⟨⟨5,root.str "intro",ctorType⟩,2,rhs⟩
def member : Member := ⟨⟨4,root,formerType⟩,1,[ctor],⟨6,root.str "rec",recType⟩,false⟩
def block : Block := ⟨0,0,[member],true,true⟩

abbrev ann0 : Nat → Option Nat := fun _ => none

local macro "closeBinders" : tactic => `(tactic|
  simp [Example.closable,Example.agrees,Example.close,Example.bind,apps,motTypeAt,motiveAt,hypTypeAt,hypAt,
    minorTypeAt,minorAt,recTypeAt,callAt,rhsAt,iv,fld,jv,pv,majorV,accAt,falseP,fieldType,F,C,P,U,N,
    Core.Families.Example.Natural.N,recursiveFamily,block,member,universes,Expr.fvb,Expr.lbr])

local macro "accLevels" : tactic => `(tactic|
  repeat' first
  | exact .linst_skip _ _ rfl rfl
  | exact .linsts_skip _ _ rfl rfl
  | exact .linstl_skip _ _ rfl
  | exact .linstls_skip _ _ rfl
  | exact .linsta_nil _
  | exact .linstas_nil _
  | exact .lget_last [] _ _ rfl
  | apply LInst.linst_pi <;> try rfl
  | apply LInst.linst_lam <;> try rfl
  | apply LInst.linst_app <;> try rfl
  | apply LInst.linst_const <;> try rfl
  | apply LInst.linst_sort <;> try rfl
  | apply LInst.linst_fvar <;> try rfl
  | refine LInstA.linsta_snoc [] [] _ _ _ (.linsta_nil _) ?_
  | apply LInstL.linstl_param
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstS.linsts_fvar <;> try rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_param)

/-! Typing in any context that stores the Peano type and the former. -/

section Typing
variable {G : Context}

theorem accChecked (hF : G.1.constType 4 0 formerType 0) {u : Expr}
    (cu : Core.Check G.1 G.2 u N) (lu : u.lbr = 0) : Core.Check G.1 G.2 (accAt u) P :=
  appCheck (Γ := G) (B := P) (constAt hF rfl rfl rfl) cu lu (by decide) ⟨by simp [Expr.lbr,F,lu],rfl⟩

theorem falseChecked : Core.Check G.1 G.2 falseP P :=
  piCheck (Γ := G) (A := P) (B := .bvar 0) (sortChecked .zero) (fvarChecked 0 P rfl) (.limax_zero_r _) rfl

theorem fieldChecked (hN : G.1.constType 0 0 (.sort L) 0) (hF : G.1.constType 4 0 formerType 0) :
    Core.Check G.1 G.2 fieldType P := by
  have inner := piCheck (Γ := G) (A := falseP) (B := accAt (.fvar 0 N)) falseChecked
    (accChecked hF (fvarChecked 0 N rfl) rfl) (.limax_same _) rfl
  exact piCheck (Γ := G) (A := N) (B := .pi falseP (accAt (.bvar 1))) (constAt hN rfl rfl rfl) inner
    (.limax_zero_r _) rfl

theorem ctorChecked (hN : G.1.constType 0 0 (.sort L) 0) (hF : G.1.constType 4 0 formerType 0) :
    Core.Check G.1 G.2 ctorType P := by
  have inner := piCheck (Γ := G) (A := fieldType) (B := accAt (.fvar 0 N)) (fieldChecked hN hF)
    (accChecked hF (fvarChecked 0 N rfl) rfl) (.limax_same _) rfl
  exact piCheck (Γ := G) (A := N) (B := .pi fieldType (accAt (.bvar 1))) (constAt hN rfl rfl rfl) inner
    (.limax_zero_r _) rfl

theorem formerFormed (hN : G.1.constType 0 0 (.sort L) 0) : HasSort G formerType L :=
  ⟨_,piCheck (Γ := G) (A := N) (B := P) (constAt hN rfl rfl rfl) (sortChecked .zero) (.limax_same _) rfl,.inl rfl⟩

end Typing

/-! The recursive family certificate. -/

section Certificate
variable {Γ : Context} {roles : Roles}

abbrev ΓF (Γ : Context) (roles : Roles) := withTypes Γ block roles block.formers
abbrev ΓR (Γ : Context) (roles : Roles) := withTypes Γ block roles block.entries

def formerEntry : Entry := ⟨member.former,.former 0,0⟩
def ctorEntry : Entry := ⟨ctor.toConstant,.ctor 0 0,0⟩
def recEntry : Entry := ⟨member.recursor,.recursor 0,1⟩

theorem entries : block.entries = [formerEntry,ctorEntry,recEntry] := rfl

theorem storedF {es : List Entry} (mem : formerEntry ∈ es) :
    (withTypes Γ block roles es).1.constType 4 0 formerType 0 := .inr ⟨_,mem,rfl,rfl,rfl⟩
theorem storedC {es : List Entry} (mem : ctorEntry ∈ es) :
    (withTypes Γ block roles es).1.constType 5 0 ctorType 0 := .inr ⟨_,mem,rfl,rfl,rfl⟩
theorem storedRec {es : List Entry} (mem : recEntry ∈ es) :
    (withTypes Γ block roles es).1.constType 6 1 recType 0 := .inr ⟨_,mem,rfl,rfl,rfl⟩

theorem fToF : (ΓF Γ roles).1.constType 4 0 formerType 0 := storedF (.head _)
theorem fToR : (ΓR Γ roles).1.constType 4 0 formerType 0 := storedF (.head _)
theorem cToR : (ΓR Γ roles).1.constType 5 0 ctorType 0 := storedC (.tail _ (.head _))
theorem recToR : (ΓR Γ roles).1.constType 6 1 recType 0 := storedRec (.tail _ (.tail _ (.head _)))

theorem keepStrip {e : Expr} (head : ∀ f a, e ≠ .app f a) : Strips ann0 e e :=
  .keep (.spine_head _ head) (fun _ _ _ => by simp)

theorem stripN : Strips ann0 N N := keepStrip (fun _ _ h => by cases h)
theorem stripFalse : Strips ann0 falseP falseP := keepStrip (fun _ _ h => by cases h)
theorem stripField : Strips ann0 fieldType fieldType := keepStrip (fun _ _ h => by cases h)

local macro "openBinder" : tactic => `(tactic|
  refine .pi (.inl rfl) ?_ (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
      (by simp [Core.TermScoped,iv,fld,jv,pv,accAt,F,falseP,fieldType,P,N,
        Core.Families.Example.Natural.N,Expr.fvb,Expr.lbr])
      rfl (plugCorrect _ rfl _ 0 (by decide)) ?_)

theorem openFormer : Opens ann0 (ΓF Γ roles) false 0 formerType [iv] [N] P := by
  openBinder
  · intro _; exact stripN
  · exact .nil _ rfl

theorem openCtor : Opens ann0 (ΓF Γ roles) true 0 ctorType [iv,fld] [N,fieldType] (accAt iv) := by
  openBinder
  · intro _; exact stripN
  · openBinder
    · intro _; exact stripField
    · exact .nil _ rfl

theorem openField : Opens ann0 (ΓF Γ roles) false 0 fieldType [jv,pv] [N,falseP] (accAt jv) := by
  openBinder
  · intro _; exact stripN
  · openBinder
    · intro _; exact stripFalse
    · exact .nil _ rfl

section Recursor
variable {G : Context}

theorem motiveApplied {u : Level} (mot : Core.Check G.1 G.2 (motiveAt u) (motTypeAt u)) {x y : Expr}
    (cx : Core.Check G.1 G.2 x N) (cy : Core.Check G.1 G.2 y (accAt x)) (lx : x.lbr = 0) (ly : y.lbr = 0) :
    Core.Check G.1 G.2 (.app (.app (motiveAt u) x) y) (.sort u) := by
  have f := appCheck (Γ := G) (B := .pi (accAt (.bvar 0)) (.sort u)) mot cx lx (by simp [Expr.lbr,accAt,F])
    ⟨by simp [Expr.lbr,motiveAt,lx],by simp [Expr.lbr,plug,accAt,F,lx]⟩
  exact appCheck (Γ := G) (B := .sort u) f cy ly (by simp [Expr.lbr]) ⟨by simp [Expr.lbr,motiveAt,lx,ly],rfl⟩

theorem ctorApplied (hC : G.1.constType 5 0 ctorType 0) :
    Core.Check G.1 G.2 (apps C [iv,fld]) (accAt iv) := by
  have f := appCheck (Γ := G) (B := .pi fieldType (accAt (.bvar 1))) (constAt hC rfl rfl rfl)
    (fvarChecked 2 N rfl) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (B := accAt iv) f (fvarChecked 3 fieldType rfl) rfl (by decide) ⟨rfl,rfl⟩

theorem fieldApplied :
    Core.Check G.1 G.2 (apps fld [jv,pv]) (accAt jv) := by
  have f := appCheck (Γ := G) (B := .pi falseP (accAt (.bvar 1))) (fvarChecked 3 fieldType rfl)
    (fvarChecked 4 N rfl) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (B := accAt jv) f (fvarChecked 5 falseP rfl) rfl (by decide) ⟨rfl,rfl⟩

theorem motTypeChecked (hN : G.1.constType 0 0 (.sort L) 0) (hF : G.1.constType 4 0 formerType 0) :
    Core.Check G.1 G.2 motType (.sort (.max L (.succ U))) := by
  have inner := piCheck (Γ := G) (A := accAt iv) (B := .sort U)
    (accChecked hF (fvarChecked 2 N rfl) rfl) (sortChecked U) (.limax_zero_l _) rfl
  exact checkPiAt (G := G) (d := 2) (constAt hN rfl rfl rfl) inner (by familyImaxFact) (by decide) (by decide) rfl rfl

theorem hypTypeChecked (hN : G.1.constType 0 0 (.sort L) 0) :
    Core.Check G.1 G.2 hypType (.sort U) := by
  have body := motiveApplied (G := G) (fvarChecked 0 motType rfl) (fvarChecked 4 N rfl) fieldApplied rfl rfl
  have c1 := checkPiAt (G := G) (d := 5) falseChecked body (.limax_zero_l _) (by decide) (by decide) rfl rfl
  exact checkPiAt (G := G) (d := 4) (constAt hN rfl rfl rfl) c1 (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl

theorem minorTypeChecked (hN : G.1.constType 0 0 (.sort L) 0) (hF : G.1.constType 4 0 formerType 0)
    (hC : G.1.constType 5 0 ctorType 0) : Core.Check G.1 G.2 minorType (.sort U) := by
  have body := motiveApplied (G := G) (fvarChecked 0 motType rfl) (fvarChecked 2 N rfl) (ctorApplied hC) rfl rfl
  have c1 := checkPiAt (G := G) (d := 4) (hypTypeChecked hN) body (.limax_same _) (by decide) (by decide) rfl rfl
  have c2 := checkPiAt (G := G) (d := 3) (fieldChecked hN hF) c1 (.limax_zero_l _) (by decide) (by decide) rfl rfl
  exact checkPiAt (G := G) (d := 2) (constAt hN rfl rfl rfl) c2 (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl

theorem recTypeChecked (hN : G.1.constType 0 0 (.sort L) 0) (hF : G.1.constType 4 0 formerType 0)
    (hC : G.1.constType 5 0 ctorType 0) : ∃ u, Core.Check G.1 G.2 recType (.sort u) := by
  have body := motiveApplied (G := G) (fvarChecked 0 motType rfl) (fvarChecked 2 N rfl) (fvarChecked 3 (accAt iv) rfl) rfl rfl
  have e1 := checkPiAt (G := G) (d := 3) (accChecked hF (fvarChecked 2 N rfl) rfl) body (.limax_zero_l _)
    (by decide) (by decide) rfl rfl
  have e2 := checkPiAt (G := G) (d := 2) (constAt hN rfl rfl rfl) e1 (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl
  have e3 := checkPiAt (G := G) (d := 1) (minorTypeChecked hN hF hC) e2 (.limax_same _) (by decide) (by decide) rfl rfl
  exact ⟨_,checkPiAt (G := G) (d := 0) (motTypeChecked hN hF) e3 (by familyImaxFact) (by decide) (by decide) rfl rfl⟩

end Recursor

section Constructor

theorem nOccurs : Occurs N [recursiveFamily block member] false :=
  .occurs_const 0 [] _ false (.ind_member_snoc 0 4 [] [] false (.ind_member_nil _))

theorem fOccurs : Occurs F [recursiveFamily block member] true :=
  .occurs_const 4 [] _ true (.ind_member_snoc 4 4 [] [] false (.ind_member_nil _))

theorem falseOccurs : Occurs falseP [recursiveFamily block member] false :=
  .occurs_pi _ _ _ false false (.occurs_leaf _ _ rfl) (.occurs_leaf _ _ rfl)

theorem fieldOccurs : Occurs fieldType [recursiveFamily block member] true :=
  .occurs_pi _ _ _ false true nOccurs (.occurs_pi _ _ _ false true falseOccurs
    (.occurs_app _ _ _ true false fOccurs (.occurs_leaf _ _ rfl)))

theorem familyApp : IndApp F [recursiveFamily block member] 0 [] [] 0 :=
  .ind_app _ _ _ _ 0 4 0 [] [] (spine 4 [] []) (.get_last [] _ _ rfl) (.ind_args_base _ _) rfl

theorem accApp : IndApp (accAt jv) [recursiveFamily block member] 0 [] [] 1 :=
  .ind_app _ _ _ _ 0 4 1 [] [] (spine 4 [] [jv]) (.get_last [] _ _ rfl)
    (.ind_args_snoc [] [] _ jv (.ind_args_base _ _) (.occurs_leaf _ _ rfl)) rfl

theorem fieldUniform : Uniform fieldType [recursiveFamily block member] [] [] :=
  .uniform_pi _ _ _ _ _ (.uniform_plain _ _ _ _ nOccurs)
    (.uniform_pi _ _ _ _ _ (.uniform_plain _ _ _ _ falseOccurs)
      (.uniform_app _ _ _ _ _ (.uniform_target _ _ _ _ 0 familyApp)
        (.uniform_plain _ _ _ _ (.occurs_leaf _ _ rfl))))

abbrev walked : List Expr := [N,closeArguments [jv,pv] [N,falseP] (accAt jv)]

theorem fieldsFold :
    RecursiveFields ann0 (ΓF Γ roles) block member [] (max (arrayFvb [iv,fld]) (arrayFvb prefixVars))
      motive (apps R prefixVars) [iv,fld] [N,fieldType] [hyp] [call] walked [fld] true := by
  refine .recursive [iv] [N] [] [] [N] [] [jv,pv] [N,falseP] [jv] fld fieldType (accAt jv) (accAt jv)
    hypType call 4 false (.plain [] [] [] [] [] [] iv N false .nil nOccurs) ?_ rfl accApp ?_ ?_
  · refine ⟨fieldOccurs,fieldUniform,?_,openField,.inl rfl,?_⟩
    · exact .locals_after_snoc [jv] _ _ _ (by decide) (by decide)
        (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _))
    · intro d hd
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
      rcases hd with rfl | rfl
      · exact nOccurs
      · exact falseOccurs
  · exact closePis [pv,jv] _ (by closeBinders)
  · exact closeLams [pv,jv] _ (by closeBinders)

theorem inferRec {G : Context} (hit : G.1.constType 6 1 recType 0) :
    Core.Infer G.1 G.2 (apps R prefixVars) (.pi N (.pi (accAt (.bvar 0)) (.app (.app motive (.bvar 1)) (.bvar 0)))) := by
  have r : Core.Infer G.1 G.2 R recType :=
    baseFull (.infer_const 6 1 0 _ _ _ rfl hit (by accLevels) ⟨rfl,rfl⟩)
  have f := appInfer (Γ := G) (x := motive) r rfl (by decide) ⟨rfl,rfl⟩
  exact appInfer (Γ := G) (x := minor) f rfl (by decide) ⟨rfl,rfl⟩

def bodyTail : Expr := apps (.bvar 2)
  [.bvar 1,.bvar 0,.lam N (.lam falseP (apps R [.bvar 5,.bvar 4,.bvar 1,.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)]))]

theorem equation :
    IndexedEquation (ΓR Γ roles) 1 prefixVars [iv,fld] [iv] R (apps C [iv,fld]) rhs := by
  refine ⟨rhs,bodyTail,apps minor [iv,fld,call],.app (.app motive iv) (apps C [iv,fld]),
    .app (.app motive iv) (apps C [iv,fld]),?_,?_,?_,?_,?_,.inl rfl⟩
  · accLevels
  · repeat' first | exact .lam_tail_nil _ | apply LamTail.lam_tail_step
  · exact plugCorrect _ rfl _ 0 (by decide)
  · have f := appInfer (Γ := ΓR Γ roles) (x := iv) (inferRec recToR) rfl (by decide) ⟨rfl,rfl⟩
    exact appInfer (Γ := ΓR Γ roles) (x := apps C [iv,fld]) f rfl (by decide) ⟨rfl,rfl⟩
  · have m : Core.Infer (ΓR Γ roles).1 (ΓR Γ roles).2 minor minorType := baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
    have f := appInfer (Γ := ΓR Γ roles) (x := iv) m rfl (by decide) ⟨rfl,rfl⟩
    have g := appInfer (Γ := ΓR Γ roles) (x := fld) f rfl (by decide) ⟨rfl,rfl⟩
    exact appInfer (Γ := ΓR Γ roles) (x := call) g rfl (by decide) ⟨rfl,rfl⟩

theorem ctorCert (hN : Γ.1.constType 0 0 (.sort L) 0) :
    RecursiveConstructor ann0 (ΓF Γ roles) (ΓR Γ roles) block member ctor [] prefixVars
      motive minor .zero true true := by
  refine ⟨⟨.zero,_,ctorChecked (G := ΓF Γ roles) (.inl hN) fToF,.inl rfl⟩,ctorType,[iv,fld],[],[N,fieldType],[iv],
    [hyp],[call],walked,[fld],1,minorType,[L,.zero],
    ⟨.linst_skip _ _ rfl rfl,openCtor,rfl,rfl,rfl,?_,?_,by simp,?_⟩,
    ⟨rfl,?_,?_⟩,fieldsFold,?_,⟨rfl,?_,?_,?_⟩,equation⟩
  · exact .locals_after_snoc [iv] _ _ _ (by decide) (by decide)
      (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _))
  · exact .locals_after_snoc [iv] _ _ _ (by decide) (by decide)
      (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _))
  · intro d hd; obtain rfl := List.mem_singleton.mp hd; exact .occurs_leaf _ _ rfl
  · intro i d l hd hl
    match i, hd, hl with
    | 0, hd, hl =>
      obtain rfl := Option.some.inj hd
      obtain rfl := Option.some.inj hl
      exact ⟨⟨_,constAt (G := ΓF Γ roles) (Or.inl hN) rfl rfl rfl,.inl rfl⟩,.inl .lz_zero⟩
    | 1, hd, hl =>
      obtain rfl := Option.some.inj hd
      obtain rfl := Option.some.inj hl
      exact ⟨⟨_,fieldChecked (G := ΓF Γ roles) (.inl hN) fToF,.inl rfl⟩,.inl .lz_zero⟩
  · simp only [true_iff]
    intro i x l hx hl
    match i, hx, hl with
    | 0, hx, hl =>
      obtain rfl := Option.some.inj hx
      exact .inr (.head _)
    | 1, hx, hl =>
      obtain rfl := Option.some.inj hl
      exact .inl rfl
  · constructor
    · intro i j depth T D hi hr before hj
      have ilt : i < 2 := (List.getElem?_eq_some_iff.mp hi).1
      have jlt : j < 2 := (List.getElem?_eq_some_iff.mp hj).1
      have one : i = 0 := by omega
      subst i
      have eq : Expr.fvar depth T = iv := (Option.some.inj hi).symm
      rw [eq] at hr
      simp [iv,fld] at hr
    · intro depth T hr x hx
      obtain ⟨rfl,rfl⟩ : depth = 3 ∧ T = fieldType := by simpa [fld] using hr
      obtain rfl := List.mem_singleton.mp hx
      rfl
  · exact .locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _)
  · exact closePis [hyp,fld,iv] _ (by closeBinders)
  · exact closeLams [fld,iv,minor,motive] _ (by closeBinders)

end Constructor

theorem certificate (hN : Γ.1.constType 0 0 (.sort L) 0) :
    RecursiveMember roles ann0 (withColumns Γ block roles) block member := by
  refine ⟨rfl,rfl,⟨L,formerFormed (G := withColumns Γ block roles) hN⟩,?_,.zero,.zero,[],[iv],[],[N],
    [minor],0,3,formerType,P,motType,[true],[true],
    ⟨rfl,rfl,rfl,.linst_skip _ _ rfl rfl,openFormer,?_,.inl rfl,.inl rfl⟩,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,?_,
    ⟨?_,?_,?_,recTypeChecked (Or.inl hN) fToR cToR⟩⟩
  · exact .occurs_pi _ _ _ false false nOccurs (.occurs_leaf _ _ rfl)
  · intro d hd; obtain rfl := List.mem_singleton.mp hd
    exact ⟨_,_,constAt (G := ΓF (withColumns Γ block roles) roles) (Or.inl hN) rfl rfl rfl,.inl rfl⟩
  · intro i c m erased rec hc hm he hr
    match i, hc, hm, he, hr with
    | 0, hc, hm, he, hr =>
      obtain rfl := Option.some.inj hc
      obtain rfl := Option.some.inj hm
      obtain rfl := Option.some.inj he
      obtain rfl := Option.some.inj hr
      exact ctorCert (Γ := withColumns Γ block roles) hN
  · exact .locals_after_snoc (prefixVars ++ [iv]) _ _ _ (by decide) (by decide)
      (.locals_after_snoc prefixVars _ _ _ (by decide) (by decide)
        (.locals_after_snoc [motive] _ _ _ (by decide) (by decide)
          (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _))))
  · exact closePis [iv] _ (by closeBinders)
  · exact closePis [majorV,iv,minor,motive] _ (by closeBinders)

theorem typeBounds : ∀ e ∈ block.entries, Closed e.universes e.constant.type := by
  intro e he
  rw [entries] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl <;> exact ⟨by decide,by decide,by decide⟩

theorem ruleBounds : ∀ c ∈ member.ctors, Closed (block.numUniverses+block.large.toNat) c.rhs := by
  intro c hc
  obtain rfl := List.mem_singleton.mp hc
  exact ⟨by decide,by decide,by decide⟩

theorem familyStep (hN : Γ.1.constType 0 0 (.sort L) 0) :
    FamilyStep roles ann0 Γ block (published roles Γ block) :=
  .recursive member (certificate hN) (by decide) (by decide) rfl typeBounds ruleBounds

end Certificate

/-! Admission after the Peano block. -/

section Admission

abbrev prior := PeanoLE.prior
abbrev roles := PeanoLE.roles
abbrev before := PeanoLE.before
abbrev after := published roles before block

theorem unprotected : ∀ e ∈ block.entries, e.constant.name ∉ Reserved.protectedNames := by
  intro e mem
  rw [entries] at mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl <;> decide

theorem fresh : ∀ e ∈ block.entries, Fresh before e.constant.index := by
  intro e mem
  rw [entries] at mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl <;>
  · rintro n t q (old | ⟨e,he,eq,_,_⟩)
    · exact old.elim
    · change e ∈ [_,_,_,_] at he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> cases eq

theorem newNames : NewNames prior (.family block) := by
  intro c hc prev hp old ho
  obtain rfl : prev = .family UserRecursive.block := List.mem_singleton.mp hp
  change c ∈ [_,_,_] at hc
  change old ∈ [_,_,_,_] at ho
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hc ho
  rcases hc with rfl | rfl | rfl <;> rcases ho with rfl | rfl | rfl | rfl <;> decide

theorem annotationsEq : Reserved.annotations (canonical prior) = ann0 := funext PeanoLE.annotationsNone

theorem reaches : Admits [.family block,.family UserRecursive.block] after := by
  refine .family UserRecursive.reachesFamily fresh newNames (fun e mem pin => (unprotected e mem pin).elim) ?_
  rw [annotationsEq]
  exact familyStep PeanoLE.beforeN

end Admission

end VLean.TermAdmission.AccLarge
