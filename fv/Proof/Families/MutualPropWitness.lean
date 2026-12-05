import Proof.Families.MutualPropExample

/-! The candidate challenge's `mutualPropWitness`, restated verbatim and
proved from the concrete two-proposition example. -/

set_option autoImplicit false
namespace VLean.FamilySoundness.MutualPropCheck
open Core Core.Families CoreSoundness

theorem mutualPropWitness :
    let roles := Core.Admission.Reserved.roles (fun _ => none)
    let annotations := Core.Admission.Reserved.annotations (fun _ => none)
    ∃ (b : Block) (L : MutualLayout) (a d : Member) (ca cd : Constructor) (Γ : Context),
      MutualFamily roles annotations (withColumns Core.Admission.empty b roles) b L ∧
      FamilyStep roles annotations Core.Admission.empty b Γ ∧ Core.Admission.Admits [.family b] Γ ∧
      b.numUniverses = 0 ∧ b.numParams = 0 ∧ b.members = [a,d] ∧
      b.recursive = true ∧ b.large = false ∧ a.numIndices = 0 ∧ d.numIndices = 0 ∧
      a.ctors = [ca] ∧ d.ctors = [cd] ∧ ca.numFields = 1 ∧ cd.numFields = 1 ∧
      a.former.name = ConLeche.Name.anonymous.str "SampleMutualPropA" ∧
      d.former.name = ConLeche.Name.anonymous.str "SampleMutualPropB" ∧
      ca.name = a.former.name.str "intro" ∧ cd.name = d.former.name.str "intro" ∧
      a.recursor.name = a.former.name.str "rec" ∧ d.recursor.name = d.former.name.str "rec" ∧
      (b.entries.map (·.constant.index)).Nodup ∧ (b.entries.map (·.constant.name)).Nodup ∧
      (∀ e ∈ b.entries, Closed e.universes e.constant.type) ∧
      (∀ m ∈ b.members, ∀ c ∈ m.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs) ∧
      Γ.1.recData a.recursor.index 4 0 0 ∧ Γ.1.recData d.recursor.index 4 0 0 ∧
      Γ.2.indData a.former.index 0 0 1 1 ∧ Γ.2.indData d.former.index 0 0 1 1 ∧
      Γ.2.ctorData ca.index 0 1 0 ∧ Γ.2.ctorData cd.index 0 1 0 ∧
      Γ.2.recItem a.recursor.index 0 1 ca.index ca.rhs ∧ Γ.2.recItem d.recursor.index 0 1 cd.index cd.rhs ∧
      (∀ p q, ¬ Γ.2.recK a.recursor.index p q) ∧ (∀ p q, ¬ Γ.2.recK d.recursor.index p q) ∧
      (let A := Expr.const a.former.index []
       let D := Expr.const d.former.index []
       let CA := Expr.const ca.index []
       let CD := Expr.const cd.index []
       let RA := Expr.const a.recursor.index []
       let RD := Expr.const d.recursor.index []
       let binderTypes := [
         Expr.pi A (.sort .zero), Expr.pi D (.sort .zero),
         Expr.pi D (.pi (.app (.bvar 1) (.bvar 0)) (.app (.bvar 3) (.app CA (.bvar 1)))),
         Expr.pi A (.pi (.app (.bvar 3) (.bvar 0)) (.app (.bvar 3) (.app CD (.bvar 1))))]
       let front := [Expr.bvar 4,.bvar 3,.bvar 2,.bvar 1,.bvar 0]
       a.former.type = .sort .zero ∧ d.former.type = .sort .zero ∧
       ca.type = .pi D A ∧ cd.type = .pi A D ∧
       a.recursor.type = binderTypes.foldr Expr.pi (.pi A (.app (.bvar 4) (.bvar 0))) ∧
       d.recursor.type = binderTypes.foldr Expr.pi (.pi D (.app (.bvar 3) (.bvar 0))) ∧
       ca.rhs = binderTypes.foldr Expr.lam (.lam D (apps (.bvar 2) [.bvar 0,apps RD front])) ∧
       cd.rhs = binderTypes.foldr Expr.lam (.lam A (apps (.bvar 1) [.bvar 0,apps RA front]))) := by
  dsimp only
  open Core.Families.Example.MutualProp in
  refine ⟨block,layout,memberA,memberB,introA,introB,published historyRoles Core.Admission.empty block,
    historyCertificate,step,admitted,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    indexNames,declNames,typeBounds,ruleBounds,
    .inr ⟨memberA,.head _,rfl,rfl,rfl⟩,.inr ⟨memberB,.tail _ (.head _),rfl,rfl,rfl⟩,
    .inr ⟨memberA,.head _,rfl,rfl,rfl,rfl,rfl⟩,.inr ⟨memberB,.tail _ (.head _),rfl,rfl,rfl,rfl,rfl⟩,
    .inr ⟨memberA,.head _,introA,.head _,rfl,rfl,rfl⟩,.inr ⟨memberB,.tail _ (.head _),introB,.head _,rfl,rfl,rfl⟩,
    .inr ⟨memberA,.head _,introA,rfl,rfl,rfl,rfl,rfl⟩,.inr ⟨memberB,.tail _ (.head _),introB,rfl,rfl,rfl,rfl,rfl⟩,
    ?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rintro p q (none | ⟨m,hm,_,isK,_⟩)
    · exact none
    · change m ∈ [memberA,memberB] at hm
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
      rcases hm with rfl | rfl <;> exact Bool.noConfusion isK
  · rintro p q (none | ⟨m,hm,_,isK,_⟩)
    · exact none
    · change m ∈ [memberA,memberB] at hm
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
      rcases hm with rfl | rfl <;> exact Bool.noConfusion isK

end VLean.FamilySoundness.MutualPropCheck
