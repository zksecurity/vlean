import Proof.AdmissionSoundness.ConversionStore

set_option autoImplicit false
namespace VLean.AdmissionSoundness.Conversion
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules VLean.AdmissionRules.Examples

private theorem typeOf {ks : List Cell} {i : Cell} (mem : i ∈ ks) :
    (source store ks).constType i.val (slot i).u.val (expr (slot i).ty) (slot i).rank.val :=
  ⟨i,mem,rfl,rfl,rfl,rfl⟩

private theorem valueOf {ks : List Cell} {i : Cell} (mem : i ∈ ks) (defn : (slot i).kind = 1) :
    (source store ks).constValue i.val (expr (slot i).value) (slot i).rank.val :=
  ⟨i,mem,rfl,defn,rfl,rfl⟩

private theorem instParam : LInstLS (.param 0) [.zero] .zero :=
  .linstls_param 0 [.zero] .zero (.lget_last [] .zero 0 rfl)

private theorem universeCheck {ks : List Cell} (d : (0 : Cell) ∈ ks) :
    CoreSoundness.Check (source store ks) (expr 5) (expr 1) :=
  .check_const 0 1 2 [.zero] (expr 3) _ rfl (typeOf d)
    (.linsts_sort _ _ _ rfl (.linstls_succ _ _ _ instParam)) ⟨rfl,rfl⟩

private theorem simpleCheck {ks : List Cell} (i : Cell) (h : i ∈ ks) (arity : (slot i).u = 0)
    (fv : (expr (slot i).ty).fvb = 0) (lp : exprLpb (expr (slot i).ty) = 0)
    (closed : (expr (slot i).ty).lbr = 0) :
    CoreSoundness.Check (source store ks) (.const i.val []) (expr (slot i).ty) :=
  .check_const _ _ _ _ _ _ (by rw [arity]; rfl) (typeOf h) (.linsts_skip _ _ fv lp) ⟨rfl,closed⟩

private theorem deltaUniverse {ks : List Cell} (d : (0 : Cell) ∈ ks) :
    Red (source store ks) (expr 5) (expr 0) :=
  .red_delta 0 1 2 [.zero] (expr 2) (expr 3) _ rfl rfl rfl (valueOf d rfl) (typeOf d)
    (.linsts_sort _ _ _ rfl instParam) ⟨rfl,rfl⟩

private theorem deltaAlias {ks : List Cell} (alias : (2 : Cell) ∈ ks) :
    Red (source store ks) (expr 7) (expr 6) :=
  .red_delta 2 0 6 [] (expr 6) (expr 5) _ rfl rfl rfl (valueOf alias rfl) (typeOf alias)
    (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩

private theorem convert {ks : List Cell} (alias : (2 : Cell) ∈ ks) :
    CoreSoundness.DefEq (source store ks) (expr 7) (expr 6) false :=
  .defeq_red _ _ _ false false false (deltaAlias alias) (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_const _ 1 [] [] (.spine_head _ (fun _ _ h => nomatch h)) rfl
      (fun h => (h rfl).elim) (fun _ => by decide)) ⟨rfl,rfl,Or.inl rfl⟩

abbrev supports (f : Fact) (set : Cell) : Prop := set = support f

private theorem includedRefl (d : Digest) : Included member d d := fun _ => id

theorem scopedMessages : SupportedCoreMessages store inputs slots member supports := by
  intro ks _ f set raw eq
  subst set
  cases f <;> try trivial
  case check e t r =>
    change (_,_,_) ∈ _ at raw
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at raw
    rcases raw with h|h|h|h|h|h <;> obtain ⟨rfl,rfl,rfl⟩ := h <;> dsimp only <;> intro keep <;> refine ⟨by unfold Ranged; decide,?_⟩
    · exact .check_sort (.param 0) ⟨rfl,rfl⟩
    · exact .check_sort (.succ (.param 0)) ⟨rfl,rfl⟩
    · exact universeCheck (keep 0 (by decide) (by decide) (includedRefl _))
    · exact simpleCheck 1 (keep 1 (by decide) (by decide) (includedRefl _)) rfl rfl rfl rfl
    · exact simpleCheck 2 (keep 2 (by decide) (by decide) (includedRefl _)) rfl rfl rfl rfl
    · exact simpleCheck 3 (keep 3 (by decide) (by decide) (includedRefl _)) rfl rfl rfl rfl
  case red e t r =>
    change (_,_,_) ∈ _ at raw
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at raw
    rcases raw with h|h <;> obtain ⟨rfl,rfl,rfl⟩ := h <;> dsimp only <;> intro keep <;> refine ⟨by unfold Ranged; decide,?_⟩
    · exact deltaUniverse (keep 0 (by decide) (by decide) (includedRefl _))
    · exact deltaAlias (keep 2 (by decide) (by decide) (includedRefl _))
  case defEq e t mode r =>
    change (_,_,_,_) = (_,_,_,_) at raw
    obtain ⟨rfl,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using raw :
      e = 7 ∧ t = 6 ∧ mode = 0 ∧ r = 8)
    dsimp only
    intro keep
    exact ⟨by unfold Ranged; decide, convert (keep 2 (by decide) (by decide) (includedRefl _))⟩

theorem messages : CoreMessages store inputs slots := by
  intro ks r sub all
  refine ⟨?_,?_,?_,?_⟩
  · intro e t h; exact scopedMessages ks sub (.check e t r) _ h rfl (fun i hi lt _ => all i hi lt)
  · intro e t h; exact h.elim
  · intro e t h; exact scopedMessages ks sub (.red e t r) _ h rfl (fun i hi lt _ => all i hi lt)
  · intro e t mode h; exact scopedMessages ks sub (.defEq e t mode r) _ h rfl (fun i hi lt _ => all i hi lt)

theorem noImports : NoJudgmentImports store inputs := by
  refine ⟨?_,fun _ _ h => h.elim,?_,?_,fun _ _ _ _ h => h.elim⟩
  all_goals intros; simp +decide [inputs,available] at *

end VLean.AdmissionSoundness.Conversion
