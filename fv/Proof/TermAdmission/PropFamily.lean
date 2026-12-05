import Proof.Families.ExampleTyping
import Proof.Families.Plain
import Spec.TermAdmission.Semantics

set_option autoImplicit false
namespace VLean.TermAdmission.PropFamily
open Core Core.Admission Core.Families
open Core.Families.Example
open Core.Recursive (baseFull)

/- Two injections of a closed proposition. The proof deliberately goes
through the family rule: the direct field rule requires a positive result. -/
private def fieldType : Expr := .pi (.sort .zero) (.bvar 0)
private def choice : Expr := .const 0 []
private def motiveType : Expr := .pi choice (.sort .zero)
private def motive : Expr := .fvar 0 motiveType
private def field : Expr := .fvar 3 fieldType
private def major : Expr := .fvar 3 choice
private def ctorIndex (right : Bool) : Nat := if right then 2 else 1
private def ctorApp (right : Bool) : Expr := .app (.const (ctorIndex right) []) field
private def minorType (right : Bool) : Expr := close true [field] (.app motive (ctorApp right))
private def minor (right : Bool) : Expr := .fvar (ctorIndex right) (minorType right)
private def pre := [motive,minor false,minor true]
private def recType : Expr := close true [major,minor true,minor false,motive] (.app motive major)
private def rhs (right : Bool) :=
  close false [field,minor true,minor false,motive] (.app (minor right) field)
private def name : ConLeche.Name := .str .anonymous "ProofChoice"
private def ctor (right : Bool) : Constructor :=
  ⟨⟨ctorIndex right,.str name (if right then "right" else "left"),.pi fieldType choice⟩,1,rhs right⟩
private def member : Member :=
  ⟨⟨0,name,.sort .zero⟩,0,[ctor false,ctor true],⟨3,.str name "rec",recType⟩,false⟩
private def block : Block := ⟨0,0,[member],false,false⟩
private def formerEntry : Entry := ⟨member.former,.former 0,0⟩
private def ctorEntry (right : Bool) : Entry := ⟨(ctor right).toConstant,.ctor 0 right.toNat,0⟩
private def recEntry : Entry := ⟨member.recursor,.recursor 0,0⟩

private theorem typeRead (Γ : Context) {roles : Roles} {es : List Entry} (e : Entry) (h : e ∈ es) :
    (withTypes Γ block roles es).1.constType e.constant.index e.universes e.constant.type 0 :=
  .inr ⟨e,h,rfl,rfl,rfl⟩

variable {Γ : Context}

private theorem sortField : Core.Check Γ.1 Γ.2 fieldType (.sort .zero) :=
  piCheck (Γ := Γ) (A := .sort .zero) (B := .bvar 0) (baseFull (.check_sort _ ⟨rfl,rfl⟩))
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) (.limax_zero_r _) rfl

private theorem monoCheck {i : Nat} {t : Expr} (hit : Γ.1.constType i 0 t 0)
    (fv : t.fvb = 0) (lv : exprLpb t = 0) (lc : t.lbr = 0) :
    Core.Check Γ.1 Γ.2 (.const i []) t :=
  baseFull (.check_const _ _ 0 _ _ _ rfl hit (.linsts_skip _ _ fv lv) ⟨rfl,lc⟩)

private theorem sortChoice (hit : Γ.1.constType 0 0 (.sort .zero) 0) :
    Core.Check Γ.1 Γ.2 choice (.sort .zero) := monoCheck hit rfl rfl rfl

private theorem motiveAt {x : Expr} (typed : Core.Check Γ.1 Γ.2 x choice) (lc : x.lbr = 0) :
    Core.Check Γ.1 Γ.2 (.app motive x) (.sort .zero) :=
  appCheck (Γ := Γ) (A := choice) (B := .sort .zero)
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) typed lc (by decide)
    ⟨by simp [Expr.lbr,motive,lc],rfl⟩

private theorem piAt {d : Nat} {A B : Expr} {i j k : Level}
    (dom : Core.Check Γ.1 Γ.2 A (.sort i)) (cod : Core.Check Γ.1 Γ.2 B (.sort j))
    (imax : LIMaxS i j k) (fresh : (Expr.pi A (Core.Families.Example.bind d 0 B)).fvb ≤ d)
    (bound : (Core.Families.Example.bind d 0 B).lbr ≤ 1) (restore : plug [.fvar d A] 0 (Core.Families.Example.bind d 0 B) = B)
    (cl : (Expr.pi A (Core.Families.Example.bind d 0 B)).lbr = 0) :
    Core.Check Γ.1 Γ.2 (.pi A (Core.Families.Example.bind d 0 B)) (.sort k) :=
  baseFull (.check_pi _ _ _ _ _ _ _ _ _ fresh (by
    have h := plugCorrect [.fvar d A] rfl (Core.Families.Example.bind d 0 B) 0 bound
    rwa [restore] at h)
    dom (.inl rfl) cod (.inl rfl) imax ⟨cl,rfl⟩)

private theorem sortMinor (right : Bool) (hit : Γ.1.constType (ctorIndex right) 0 (.pi fieldType choice) 0) :
    Core.Check Γ.1 Γ.2 (minorType right) (.sort .zero) := by
  have arg : Core.Check Γ.1 Γ.2 field fieldType := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have app : Core.Check Γ.1 Γ.2 (ctorApp right) choice :=
    appCheck (Γ := Γ) (A := fieldType) (B := choice) (monoCheck hit rfl rfl rfl) arg rfl (by decide) ⟨rfl,rfl⟩
  have use := motiveAt app (by cases right <;> rfl)
  cases right <;> exact piAt (Γ := Γ) (d := 3) sortField use (.limax_zero_r _)
    (by decide) (by decide) rfl rfl

private theorem sortRecursor (left : Γ.1.constType 1 0 (.pi fieldType choice) 0)
    (right : Γ.1.constType 2 0 (.pi fieldType choice) 0)
    (type : Γ.1.constType 0 0 (.sort .zero) 0) :
    Core.Check Γ.1 Γ.2 recType (.sort .zero) := by
  have z := sortChoice type
  have m := motiveAt (Γ := Γ) (x := major) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl
  have p := piAt (Γ := Γ) (d := 3) z m (.limax_zero_r _) (by decide) (by decide) rfl rfl
  have q := piAt (Γ := Γ) (d := 2) (sortMinor true right) p (.limax_zero_r _) (by decide) (by decide) rfl rfl
  have r := piAt (Γ := Γ) (d := 1) (sortMinor false left) q (.limax_zero_r _) (by decide) (by decide) rfl rfl
  have mot : Core.Check Γ.1 Γ.2 motiveType (.sort (.succ .zero)) :=
    piCheck (Γ := Γ) (A := choice) (B := .sort .zero) z
      (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (.limax_zero_l _) rfl
  exact piAt (Γ := Γ) (d := 0) mot r (.limax_zero_r _) (by decide) (by decide) rfl rfl

private theorem ordered : LocalsAfter (pre ++ [major]) 0 :=
  .locals_after_snoc pre _ _ _ (by decide) (by decide)
    (.locals_after_snoc [motive,minor false] _ _ _ (by decide) (by decide)
      (.locals_after_snoc [motive] _ _ _ (by decide) (by decide)
        (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _))))

local macro "closeChoice" : tactic => `(tactic|
  simp [closable,agrees,close,Core.Families.Example.bind,minor,minorType,motive,field,major,ctorApp,ctorIndex,choice,fieldType,motiveType,Expr.lbr,Expr.fvb])

private theorem closedRec : ClosePi Abs (.app motive major) (pre ++ [major]) recType :=
  closePis [major,minor true,minor false,motive] _ (by closeChoice)

private theorem closedMinor (right : Bool) :
    ClosePi Abs (.app motive (ctorApp right)) [field] (minorType right) := by
  cases right <;> exact closePis [field] _ (by closeChoice)

private theorem closedRule (right : Bool) :
    CloseLam Abs (.app (minor right) field) (pre ++ [field]) (rhs right) := by
  cases right <;> exact closeLams [field,minor true,minor false,motive] _ (by closeChoice)

private theorem equations (right : Bool) (hit : Γ.1.constType 3 0 recType 0) :
    Core.Infer Γ.1 Γ.2 (.app (apps (.const 3 []) pre) (ctorApp right)) (.app motive (ctorApp right)) ∧
    Core.Infer Γ.1 Γ.2 (.app (minor right) field) (.app motive (ctorApp right)) := by
  have head : Core.Infer Γ.1 Γ.2 (.const 3 []) recType :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl hit (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)
  have p := appInfer (Γ := Γ) (x := motive) head rfl (by decide) ⟨rfl,rfl⟩
  have q := appInfer (Γ := Γ) (x := minor false) p rfl (by decide) ⟨rfl,rfl⟩
  have r := appInfer (Γ := Γ) (x := minor true) q rfl (by decide) ⟨rfl,rfl⟩
  cases right <;> exact
    ⟨appInfer (Γ := Γ) r rfl (by decide) ⟨rfl,rfl⟩,
      appInfer (Γ := Γ) (baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩⟩

private theorem ctorOpen {ann : Nat → Option Nat} :
    Opens ann Γ true 0 (.pi fieldType choice) [field] [fieldType] choice :=
  .pi (.inl rfl) (fun _ => .keep (.spine_head _ (fun _ _ h => nomatch h)) (fun _ _ h => nomatch h))
    (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩ ⟨trivial,rfl,by decide,by simp [fieldType,TermScoped]⟩
    rfl (.inst_skip _ _ _ rfl (by decide)) (.nil _ rfl)

private theorem formerAbsent : Occurs fieldType [.const 0 []] false :=
  .occurs_pi _ _ _ false false (.occurs_leaf _ _ rfl) (.occurs_leaf _ _ rfl)

private def tail (right : Bool) : Expr := .app (.bvar (if right then 1 else 2)) (.bvar 0)

private theorem constructorCertificate {ann : Nat → Option Nat} {roles : Roles} (Γ : Context) (right : Bool) :
    PlainConstructor ann (withTypes Γ block roles block.formers)
      (withTypes Γ block roles block.entries) block member (ctor right) [] pre motive (minor right) .zero true := by
  constructor
  · have formed := sortChoice (Γ := withTypes Γ block roles block.formers)
      (typeRead (roles := roles) (es := block.formers) Γ formerEntry (.head _))
    exact ⟨.zero,_,piCheck (A := fieldType) (B := choice) sortField formed (.limax_zero_r _) rfl,.inl rfl⟩
  · let step := equations (Γ := withTypes Γ block roles block.entries) right
      (typeRead (roles := roles) (es := block.entries) Γ recEntry (.tail _ (.tail _ (.tail _ (.head _)))))
    refine ⟨.pi fieldType choice,[field],[],[fieldType],ctorIndex right,minorType right,[.zero],
      .linst_skip _ _ rfl rfl,ctorOpen,rfl,rfl,?_,?_,rfl,?_,rfl,rfl,closedMinor right,closedRule right,
      rhs right,tail right,.app (minor right) field,.app motive (ctorApp right),.app motive (ctorApp right),
      ?_,?_,?_,step.1,step.2,.inl rfl⟩
    · exact .locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _)
    · intro a ha
      obtain rfl := List.mem_singleton.mp ha
      exact formerAbsent
    · intro i a l ha hl
      cases i with
      | zero =>
        obtain rfl := Option.some.inj ha
        obtain rfl := Option.some.inj hl
        exact ⟨⟨_,sortField,.inl rfl⟩,.inl .lz_zero⟩
      | succ i => cases ha
    · cases right <;> exact .linsts_skip _ _ rfl rfl
    · cases right <;> repeat' first | apply LamTail.lam_tail_step | exact .lam_tail_nil _
    · cases right <;> exact plugCorrect _ rfl _ 0 (by decide)

private theorem memberCertificate (roles : Roles) (ann : Nat → Option Nat) (Γ : Context) :
    PlainMember roles ann (withColumns Γ block roles) block member := by
  let G := withColumns Γ block roles
  refine ⟨rfl,rfl,rfl,⟨.succ .zero,_,baseFull (.check_sort _ ⟨rfl,rfl⟩),.inl rfl⟩,
    .occurs_leaf _ _ rfl,?_⟩
  have recFormed := sortRecursor (Γ := withTypes G block roles block.entries)
    (typeRead (roles := roles) (es := block.entries) G (ctorEntry false) (.tail _ (.head _)))
    (typeRead (roles := roles) (es := block.entries) G (ctorEntry true) (.tail _ (.tail _ (.head _))))
    (typeRead (roles := roles) (es := block.entries) G formerEntry (.head _))
  refine ⟨.zero,.zero,[],[],[minor false,minor true],0,3,.sort .zero,.sort .zero,[true,true],
    rfl,ordered,.linst_skip _ _ rfl rfl,.nil _ rfl,.inl rfl,.inl rfl,rfl,rfl,rfl,rfl,?_,closedRec,.zero,recFormed⟩
  intro i c x flag hc hx hf
  cases i with
  | zero =>
    obtain rfl := Option.some.inj hc
    obtain rfl := Option.some.inj hx
    obtain rfl := Option.some.inj hf
    exact constructorCertificate G false
  | succ i =>
    cases i with
    | zero =>
      obtain rfl := Option.some.inj hc
      obtain rfl := Option.some.inj hx
      obtain rfl := Option.some.inj hf
      exact constructorCertificate G true
    | succ i => cases hc

private theorem notProtected (e : Entry) (mem : e ∈ block.entries) :
    e.constant.name ∉ Reserved.protectedNames := by
  change e ∈ [formerEntry,ctorEntry false,ctorEntry true,recEntry] at mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> decide

private theorem reaches :
    Admits [.family block] (published (Reserved.roles (canonical [])) empty block) := by
  apply Admits.family .empty (fun _ _ _ _ _ h => h.elim) (by simp [NewNames])
    (fun e mem pin => (notProtected e mem pin).elim)
  apply FamilyStep.nonrecursive member (memberCertificate _ _ empty).toIndexed
  · decide
  · decide
  · rfl
  · intro e mem
    change e ∈ [formerEntry,ctorEntry false,ctorEntry true,recEntry] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl,by decide⟩
  · intro c mem
    change c ∈ [ctor false,ctor true] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl <;> exact ⟨rfl,rfl,by decide⟩

end VLean.TermAdmission.PropFamily

namespace VLean.TermAdmission
open Core Core.Admission Core.Families

theorem propFamilyWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block)
        (m : Families.Member) (l r : Families.Constructor),
      h.declarations = [.family b] ∧ b.members = [m] ∧ m.ctors = [l,r] ∧
      m.former.type = .sort .zero ∧ l.numFields = 1 ∧ r.numFields = 1 ∧ b.large = false ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) := by
  refine ⟨_,⟨_,PropFamily.reaches⟩,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,trivial⟩
  intro d mem
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨rfl,PropFamily.notProtected⟩

end VLean.TermAdmission
