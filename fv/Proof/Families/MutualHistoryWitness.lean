import Proof.Families.MutualCertificateWitness
import Proof.Families.MutualTreeForestHistory

/-! The strengthened Tree/Forest witness: the certificate and every syntax
pin of `certificateWitness`, together with a family step of the block from
the empty context and its admission after the empty history. The step is
supplied separately so the witness also checks the admission wrapper. -/

set_option autoImplicit false
namespace VLean.Core.Families.Example.TreeForest
open CoreSoundness

theorem historyWitness {Δ : Context}
    (step : FamilyStep (Core.Admission.Reserved.roles (fun _ => none))
      (Core.Admission.Reserved.annotations (fun _ => none)) Core.Admission.empty block Δ) :
    let roles := Core.Admission.Reserved.roles (fun _ => none)
    let annotations := Core.Admission.Reserved.annotations (fun _ => none)
    ∃ (b : Block) (L : MutualLayout) (t f : Member) (node nil cons : Constructor) (Γ : Context),
      MutualFamily roles annotations (withColumns Core.Admission.empty b roles) b L ∧
      FamilyStep roles annotations Core.Admission.empty b Γ ∧
      Core.Admission.Admits [.family b] Γ ∧
      b.numUniverses = 1 ∧ b.numParams = 1 ∧ b.members = [t,f] ∧
      b.large = true ∧ b.recursive = true ∧ t.numIndices = 0 ∧ f.numIndices = 0 ∧
      t.ctors = [node] ∧ f.ctors = [nil,cons] ∧ node.numFields = 2 ∧ nil.numFields = 0 ∧ cons.numFields = 2 ∧
      t.former.name = ConLeche.Name.anonymous.str "SampleTree" ∧
      f.former.name = ConLeche.Name.anonymous.str "SampleForest" ∧
      node.name = t.former.name.str "node" ∧ nil.name = f.former.name.str "nil" ∧
      cons.name = f.former.name.str "cons" ∧
      (b.entries.map (·.constant.index)).Nodup ∧ (b.entries.map (·.constant.name)).Nodup ∧
      (∀ m ∈ b.members, m.recursor.name = m.former.name.str "rec") ∧
      (∀ e ∈ b.entries, Closed e.universes e.constant.type) ∧
      (∀ m ∈ b.members, ∀ c ∈ m.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs) ∧
      (
        let w := Level.param 0
        let v := Level.param 0
        let u := Level.param 1
        let Tw := Expr.const t.former.index [w]
        let Fw := Expr.const f.former.index [w]
        let T := Expr.const t.former.index [u]
        let F := Expr.const f.former.index [u]
        let N := Expr.const node.index [u]
        let Z := Expr.const nil.index [u]
        let C := Expr.const cons.index [u]
        let RT := Expr.const t.recursor.index [v,u]
        let RF := Expr.const f.recursor.index [v,u]
        let binderTypes := [Expr.sort (.succ u),
          .pi (.app T (.bvar 0)) (.sort v),
          .pi (.app F (.bvar 1)) (.sort v),
          .pi (.bvar 2) (.pi (.app F (.bvar 3)) (.pi (.app (.bvar 2) (.bvar 0))
            (.app (.bvar 4) (apps N [.bvar 5,.bvar 2,.bvar 1])))),
          .app (.bvar 1) (.app Z (.bvar 3)),
          .pi (.app T (.bvar 4)) (.pi (.app F (.bvar 5))
            (.pi (.app (.bvar 5) (.bvar 1)) (.pi (.app (.bvar 5) (.bvar 1))
              (.app (.bvar 6) (apps C [.bvar 8,.bvar 3,.bvar 2])))))]
        let front := [Expr.bvar 7,.bvar 6,.bvar 5,.bvar 4,.bvar 3,.bvar 2]
        t.former.type = .pi (.sort (.succ w)) (.sort (.succ w)) ∧
        f.former.type = .pi (.sort (.succ w)) (.sort (.succ w)) ∧
        node.type = .pi (.sort (.succ w)) (.pi (.bvar 0) (.pi (.app Fw (.bvar 1)) (.app Tw (.bvar 2)))) ∧
        nil.type = .pi (.sort (.succ w)) (.app Fw (.bvar 0)) ∧
        cons.type = .pi (.sort (.succ w)) (.pi (.app Tw (.bvar 0)) (.pi (.app Fw (.bvar 1)) (.app Fw (.bvar 2)))) ∧
        t.recursor.type = binderTypes.foldr Expr.pi (.pi (.app T (.bvar 5)) (.app (.bvar 5) (.bvar 0))) ∧
        f.recursor.type = binderTypes.foldr Expr.pi (.pi (.app F (.bvar 5)) (.app (.bvar 4) (.bvar 0))) ∧
        node.rhs = binderTypes.foldr Expr.lam (.lam (.bvar 5) (.lam (.app F (.bvar 6))
          (apps (.bvar 4) [.bvar 1,.bvar 0,apps RF (front ++ [.bvar 0])])) ) ∧
        nil.rhs = binderTypes.foldr Expr.lam (.bvar 1) ∧
        cons.rhs = binderTypes.foldr Expr.lam (.lam (.app T (.bvar 5)) (.lam (.app F (.bvar 6))
          (apps (.bvar 2) [.bvar 1,.bvar 0,apps RT (front ++ [.bvar 1]),apps RF (front ++ [.bvar 0])])))) := by
  dsimp only
  refine ⟨block,layout,treeMember,forestMember,nodeCtor,nilCtor,consCtor,Δ,
    certificate (by decide) (by decide),step,historyOfStep step,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,indexNames,declNames,?_,typeBounds,ruleBounds,canonicalDeclarations⟩
  intro m hm
  change m ∈ [treeMember,forestMember] at hm
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
  rcases hm with rfl | rfl <;> rfl

/-- The witness with the facts the block publishes, for a step whose
target is the block's publication after the empty context. -/
theorem publishedWitness
    (step : FamilyStep (Core.Admission.Reserved.roles (fun _ => none))
      (Core.Admission.Reserved.annotations (fun _ => none)) Core.Admission.empty block
        (published (Core.Admission.Reserved.roles (fun _ => none)) Core.Admission.empty block)) :
    let roles := Core.Admission.Reserved.roles (fun _ => none)
    let annotations := Core.Admission.Reserved.annotations (fun _ => none)
    ∃ (b : Block) (L : MutualLayout) (t f : Member) (node nil cons : Constructor) (Γ : Context),
      MutualFamily roles annotations (withColumns Core.Admission.empty b roles) b L ∧
      FamilyStep roles annotations Core.Admission.empty b Γ ∧
      Core.Admission.Admits [.family b] Γ ∧
      Γ.1.recData t.recursor.index 6 0 0 ∧ Γ.1.recData f.recursor.index 6 0 0 ∧
      Γ.2.indData t.former.index 1 0 1 1 ∧ Γ.2.indData f.former.index 1 0 2 1 ∧
      Γ.2.ctorData node.index 1 2 0 ∧ Γ.2.ctorData nil.index 1 0 0 ∧ Γ.2.ctorData cons.index 1 2 0 ∧
      Γ.2.recItem t.recursor.index 0 2 node.index node.rhs ∧
      Γ.2.recItem f.recursor.index 0 0 nil.index nil.rhs ∧
      Γ.2.recItem f.recursor.index 1 2 cons.index cons.rhs ∧
      b.numUniverses = 1 ∧ b.numParams = 1 ∧ b.members = [t,f] ∧
      b.large = true ∧ b.recursive = true ∧ t.numIndices = 0 ∧ f.numIndices = 0 ∧
      t.ctors = [node] ∧ f.ctors = [nil,cons] ∧ node.numFields = 2 ∧ nil.numFields = 0 ∧ cons.numFields = 2 ∧
      t.former.name = ConLeche.Name.anonymous.str "SampleTree" ∧
      f.former.name = ConLeche.Name.anonymous.str "SampleForest" ∧
      node.name = t.former.name.str "node" ∧ nil.name = f.former.name.str "nil" ∧
      cons.name = f.former.name.str "cons" ∧
      (b.entries.map (·.constant.index)).Nodup ∧ (b.entries.map (·.constant.name)).Nodup ∧
      (∀ m ∈ b.members, m.recursor.name = m.former.name.str "rec") ∧
      (∀ e ∈ b.entries, Closed e.universes e.constant.type) ∧
      (∀ m ∈ b.members, ∀ c ∈ m.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs) ∧
      (
        let w := Level.param 0
        let v := Level.param 0
        let u := Level.param 1
        let Tw := Expr.const t.former.index [w]
        let Fw := Expr.const f.former.index [w]
        let T := Expr.const t.former.index [u]
        let F := Expr.const f.former.index [u]
        let N := Expr.const node.index [u]
        let Z := Expr.const nil.index [u]
        let C := Expr.const cons.index [u]
        let RT := Expr.const t.recursor.index [v,u]
        let RF := Expr.const f.recursor.index [v,u]
        let binderTypes := [Expr.sort (.succ u),
          .pi (.app T (.bvar 0)) (.sort v),
          .pi (.app F (.bvar 1)) (.sort v),
          .pi (.bvar 2) (.pi (.app F (.bvar 3)) (.pi (.app (.bvar 2) (.bvar 0))
            (.app (.bvar 4) (apps N [.bvar 5,.bvar 2,.bvar 1])))),
          .app (.bvar 1) (.app Z (.bvar 3)),
          .pi (.app T (.bvar 4)) (.pi (.app F (.bvar 5))
            (.pi (.app (.bvar 5) (.bvar 1)) (.pi (.app (.bvar 5) (.bvar 1))
              (.app (.bvar 6) (apps C [.bvar 8,.bvar 3,.bvar 2])))))]
        let front := [Expr.bvar 7,.bvar 6,.bvar 5,.bvar 4,.bvar 3,.bvar 2]
        t.former.type = .pi (.sort (.succ w)) (.sort (.succ w)) ∧
        f.former.type = .pi (.sort (.succ w)) (.sort (.succ w)) ∧
        node.type = .pi (.sort (.succ w)) (.pi (.bvar 0) (.pi (.app Fw (.bvar 1)) (.app Tw (.bvar 2)))) ∧
        nil.type = .pi (.sort (.succ w)) (.app Fw (.bvar 0)) ∧
        cons.type = .pi (.sort (.succ w)) (.pi (.app Tw (.bvar 0)) (.pi (.app Fw (.bvar 1)) (.app Fw (.bvar 2)))) ∧
        t.recursor.type = binderTypes.foldr Expr.pi (.pi (.app T (.bvar 5)) (.app (.bvar 5) (.bvar 0))) ∧
        f.recursor.type = binderTypes.foldr Expr.pi (.pi (.app F (.bvar 5)) (.app (.bvar 4) (.bvar 0))) ∧
        node.rhs = binderTypes.foldr Expr.lam (.lam (.bvar 5) (.lam (.app F (.bvar 6))
          (apps (.bvar 4) [.bvar 1,.bvar 0,apps RF (front ++ [.bvar 0])])) ) ∧
        nil.rhs = binderTypes.foldr Expr.lam (.bvar 1) ∧
        cons.rhs = binderTypes.foldr Expr.lam (.lam (.app T (.bvar 5)) (.lam (.app F (.bvar 6))
          (apps (.bvar 2) [.bvar 1,.bvar 0,apps RT (front ++ [.bvar 1]),apps RF (front ++ [.bvar 0])])))) := by
  dsimp only
  have tree : treeMember ∈ block.members := List.mem_cons_self
  have forest : forestMember ∈ block.members := List.mem_cons_of_mem _ List.mem_cons_self
  refine ⟨block,layout,treeMember,forestMember,nodeCtor,nilCtor,consCtor,_,
    certificate (by decide) (by decide),step,historyOfStep step,
    .inr ⟨treeMember,tree,rfl,rfl,rfl⟩,.inr ⟨forestMember,forest,rfl,rfl,rfl⟩,
    .inr ⟨treeMember,tree,rfl,rfl,rfl,rfl,rfl⟩,.inr ⟨forestMember,forest,rfl,rfl,rfl,rfl,rfl⟩,
    .inr ⟨treeMember,tree,nodeCtor,List.mem_cons_self,rfl,rfl,rfl⟩,
    .inr ⟨forestMember,forest,nilCtor,List.mem_cons_self,rfl,rfl,rfl⟩,
    .inr ⟨forestMember,forest,consCtor,List.mem_cons_of_mem _ List.mem_cons_self,rfl,rfl,rfl⟩,
    .inr ⟨treeMember,tree,nodeCtor,rfl,rfl,rfl,rfl,rfl⟩,
    .inr ⟨forestMember,forest,nilCtor,rfl,rfl,rfl,rfl,rfl⟩,
    .inr ⟨forestMember,forest,consCtor,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,indexNames,declNames,?_,typeBounds,ruleBounds,canonicalDeclarations⟩
  intro m hm
  change m ∈ [treeMember,forestMember] at hm
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
  rcases hm with rfl | rfl <;> rfl

end VLean.Core.Families.Example.TreeForest
