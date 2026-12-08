/- The exact True block used in the canonical Nat.div address cone. -/
import Proof.Families.Enumeration
import Proof.TermAdmission.HistoryNames
import Proof.TermAdmission.NatAddWitnessCases

set_option autoImplicit false
namespace VLean.TermAdmission.NatTrueFamily
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example
open NatAddWitnessCases (fixedConst)

private abbrev u : Level := .param 0
def truth : Expr := .const 150 []
def introTerm : Expr := .const 151 []
def motiveType : Expr := .pi truth (.sort u)
def motive : Expr := .fvar 0 motiveType
def minor : Expr := .fvar 1 (.app motive introTerm)
def prefixVars := [motive,minor]
def recType : Expr := .pi motiveType (.pi (.app (.bvar 0) introTerm) (.pi truth (.app (.bvar 2) (.bvar 0))))
def equationBody : Expr := .lam motiveType (.lam (.app (.bvar 0) introTerm) (.bvar 0))
def name : ConLeche.Name := .str .anonymous "True"
def introCtor : Constructor := ⟨⟨151,name.str "intro",truth⟩,0,equationBody⟩
def member : Member := ⟨⟨150,name,.sort .zero⟩,0,[introCtor],⟨152,name.str "rec",recType⟩,true⟩
def block : Block := ⟨0,0,[member],false,true⟩

private def formerEntry : Entry := ⟨member.former,.former 0,0⟩
private def introEntry : Entry := ⟨introCtor.toConstant,.ctor 0 0,0⟩
private def recEntry : Entry := ⟨member.recursor,.recursor 0,1⟩
private abbrev staged (G : Context) (roles : Roles) := withTypes G block roles block.entries

private theorem typeFormer (G : Context) (roles : Roles) :
    Core.Check (staged G roles).1 (staged G roles).2 truth (.sort .zero) :=
  fixedConst (.inr ⟨formerEntry,.head _,rfl,rfl,rfl⟩) rfl rfl rfl

private theorem typeIntro (G : Context) (roles : Roles) :
    Core.Check (staged G roles).1 (staged G roles).2 introTerm truth :=
  fixedConst (.inr ⟨introEntry,.tail _ (.head _),rfl,rfl,rfl⟩) rfl rfl rfl

theorem formed (G : Context) (roles : Roles) :
    ∃ l, Core.Check (staged G roles).1 (staged G roles).2 recType (.sort l) := by
  let R := staged G roles
  have motiveSort := piCheck (Γ := R) (B := .sort u) (typeFormer G roles)
    (baseFull (.check_sort u ⟨rfl,rfl⟩)) (w := .succ u) (by familyImaxFact) rfl
  have motiveCheck : Core.Check R.1 R.2 motive motiveType := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have applied {x : Expr} (hx : Core.Check R.1 R.2 x truth) (closed : x.lbr = 0) :
      Core.Check R.1 R.2 (.app motive x) (.sort u) :=
    appCheck (Γ := R) (B := .sort u) motiveCheck hx closed (by decide)
      ⟨by simp [Expr.lbr,motive,motiveType,truth,closed],rfl⟩
  have major : Core.Check R.1 R.2 (.pi truth (.app motive (.bvar 0))) (.sort u) :=
    piCheck (Γ := R) (B := .app motive (.bvar 0)) (typeFormer G roles)
      (applied (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl) (by familyImaxFact) rfl
  have rest : Core.Check R.1 R.2 (.pi (.app motive introTerm) (.pi truth (.app motive (.bvar 0)))) (.sort u) :=
    piCheck (Γ := R) (B := .pi truth (.app motive (.bvar 0))) (applied (typeIntro G roles) rfl) major
      (.limax_same _) rfl
  exact ⟨_,piCheck (Γ := R) (A := motiveType)
    (B := .pi (.app (.bvar 0) introTerm) (.pi truth (.app (.bvar 2) (.bvar 0))))
    motiveSort rest (w := .imax (.succ u) u) (by familyImaxFact) rfl⟩

private theorem levelId : LInstLS u [u] u := .linstls_param 0 _ _ (.lget_last [] _ _ rfl)
private theorem motiveLevels : LInstS motiveType [u] motiveType :=
  .linsts_pi _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl) (.linsts_sort _ _ _ rfl levelId)
private theorem recLevels : LInstS recType [u] recType :=
  .linsts_pi _ _ _ _ _ rfl motiveLevels (.linsts_skip _ _ rfl rfl)
private theorem rhsLevels : LInstS equationBody [u] equationBody :=
  .linsts_lam _ _ _ _ _ rfl motiveLevels (.linsts_skip _ _ rfl rfl)

private theorem ordered : LocalsAfter prefixVars 0 :=
  .locals_after_snoc [motive] _ _ _ (by decide) (by decide)
    (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _))

private theorem ruleCloses : CloseLam Abs minor prefixVars equationBody :=
  closeLams [minor,motive] _ (by
    simp [closable,agrees,Example.close,Example.bind,minor,motive,motiveType,introTerm,truth,Expr.lbr,Expr.fvb])

private theorem equation (G : Context) (roles : Roles) :
    DirectEquation (staged G roles) block member introCtor prefixVars [] minor := by
  let R := staged G roles
  have recHead : Core.Infer R.1 R.2 (.const 152 [u]) recType :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl
      (.inr ⟨recEntry,.tail _ (.tail _ (.head _)),rfl,rfl,rfl⟩) recLevels ⟨rfl,rfl⟩)
  have a := appInfer (Γ := R) (x := motive) (A := motiveType)
    (B := .pi (.app (.bvar 0) introTerm) (.pi truth (.app (.bvar 2) (.bvar 0))))
    recHead rfl (by decide) ⟨rfl,rfl⟩
  have b := appInfer (Γ := R) (x := minor) (A := .app motive introTerm)
    (B := .pi truth (.app motive (.bvar 0))) a rfl (by decide) ⟨rfl,rfl⟩
  have result := appInfer (Γ := R) (x := introTerm) (A := truth) (B := .app motive (.bvar 0))
    b rfl (by decide) ⟨rfl,rfl⟩
  exact ⟨rfl,rfl,ordered,ruleCloses,
    ⟨equationBody,.bvar 0,minor,.app motive introTerm,.app motive introTerm,
      rhsLevels,.lam_tail_step _ _ _ _ (.lam_tail_step _ _ _ _ (.lam_tail_nil _)),
      .inst_var 0 _ _ 0 rfl (Nat.zero_le _) (by decide) (.get_prev [minor] _ motive _ (by decide)
        (.get_last [] _ _ rfl)),result,baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩),.inl rfl⟩⟩

theorem familyStep (G : Context) (roles : Roles) (ann : Nat → Option Nat) :
    FamilyStep roles ann G block (published roles G block) := by
  let before := withColumns G block roles
  refine .direct member ?_ (by decide) (by decide) rfl ?_
  · refine ⟨rfl,rfl,rfl,rfl,by decide, .zero,[.app (.bvar 0) introTerm],rfl,
      .inr ⟨.lz_zero,rfl,rfl⟩,⟨rfl,rfl,formed before roles⟩,?_⟩
    intro j ctor minorTy hc hm
    cases j with
    | zero =>
      obtain rfl := Option.some.inj hc
      obtain rfl := Option.some.inj hm
      exact ⟨⟨none,.nullary rfl rfl,rfl,.lam_prefix_step _ _ _ _ _
        (.lam_prefix_step _ _ _ _ _ (.lam_prefix_nil _ _))⟩,prefixVars,[],minor,equation before roles⟩
    | succ j => simp [member] at hc
  · intro e he
    change e ∈ [formerEntry,introEntry,recEntry] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> exact ⟨rfl,rfl,by decide⟩

set_option maxRecDepth 100000 in
theorem authenticated : Reserved.blockMatches (canonical []) block = true := by decide

end VLean.TermAdmission.NatTrueFamily
