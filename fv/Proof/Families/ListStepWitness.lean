import Proof.Families.ListCanonical

set_option autoImplicit false
namespace VLean.Core.Families.Example.ListFamily
open CoreSoundness

theorem stepWitness
    (step : FamilyStep (Core.Admission.Reserved.roles (fun _ => none))
      (Core.Admission.Reserved.annotations (fun _ => none)) Core.Admission.empty block
      (published (Core.Admission.Reserved.roles (fun _ => none)) Core.Admission.empty block)) :
    let roles := Core.Admission.Reserved.roles (fun _ => none)
    let annotations := Core.Admission.Reserved.annotations (fun _ => none)
    let u := ConLeche.Level.param ConLeche.uN
    let v := ConLeche.Level.param ConLeche.u1N
    let A := ConLeche.Expr.sort (.succ u)
    let L := ConLeche.Expr.const ConLeche.listName [u]
    let N := ConLeche.Expr.const ConLeche.listNilName [u]
    let C := ConLeche.Expr.const ConLeche.listConsName [u]
    let R := ConLeche.Expr.const (ConLeche.listName.str "rec") [v,u]
    let motive := ConLeche.Expr.forallE (.app L (.bvar 0)) (.sort v)
    let nilMinor := ConLeche.Expr.app (.bvar 0) (.app N (.bvar 1))
    let consMinor := ConLeche.Expr.forallE (.bvar 2) (.forallE (.app L (.bvar 3))
      (.forallE (.app (.bvar 3) (.bvar 0))
        (.app (.bvar 4) (ConLeche.Expr.mkAppN C [.bvar 5,.bvar 2,.bvar 1]))))
    let binders := [A,motive,nilMinor,consMinor]
    ∃ (b : Block) (m : Member) (nil cons : Constructor) (Γ : Context) (n : Names),
      RecursiveMember roles annotations (withColumns Core.Admission.empty b roles) b m ∧
      FamilyStep roles annotations Core.Admission.empty b Γ ∧
      b.numUniverses = 1 ∧ b.numParams = 1 ∧ b.large = true ∧ b.members = [m] ∧
      m.numIndices = 0 ∧ m.ctors = [nil,cons] ∧ nil.numFields = 0 ∧ cons.numFields = 2 ∧
      m.former.name = ConLeche.listName ∧ nil.name = ConLeche.listNilName ∧ cons.name = ConLeche.listConsName ∧
      m.recursor.name = ConLeche.listName.str "rec" ∧
      (∀ e ∈ b.entries, n.constant e.constant.index = e.constant.name) ∧
      term (declarationNames n [ConLeche.uN]) id m.former.type = .forallE A A ∧
      term (declarationNames n [ConLeche.uN]) id nil.type = .forallE A (.app L (.bvar 0)) ∧
      term (declarationNames n [ConLeche.uN]) id cons.type = .forallE A
        (.forallE (.bvar 0) (.forallE (.app L (.bvar 1)) (.app L (.bvar 2)))) ∧
      term (declarationNames n [ConLeche.u1N,ConLeche.uN]) id m.recursor.type =
        binders.foldr ConLeche.Expr.forallE (.forallE (.app L (.bvar 3)) (.app (.bvar 3) (.bvar 0))) ∧
      term (declarationNames n [ConLeche.u1N,ConLeche.uN]) id nil.rhs =
        binders.foldr ConLeche.Expr.lam (.bvar 1) ∧
      term (declarationNames n [ConLeche.u1N,ConLeche.uN]) id cons.rhs =
        binders.foldr ConLeche.Expr.lam (.lam (.bvar 3) (.lam (.app L (.bvar 4))
          (ConLeche.Expr.mkAppN (.bvar 2) [.bvar 1,.bvar 0,
            ConLeche.Expr.mkAppN R [.bvar 5,.bvar 4,.bvar 3,.bvar 2,.bvar 0]]))) ∧
      Γ.2.indData m.former.index 1 0 2 1 ∧ Γ.1.recData m.recursor.index 4 0 0 ∧
      Γ.2.ctorData nil.index 1 0 0 ∧ Γ.2.ctorData cons.index 1 2 0 ∧
      Γ.2.recItem m.recursor.index 0 0 nil.index nil.rhs ∧
      Γ.2.recItem m.recursor.index 1 2 cons.index cons.rhs ∧
      (∀ p q, ¬ Γ.2.recK m.recursor.index p q) := by
  dsimp only
  obtain ⟨formerEq,nilEq,consEq,recEq,nilRhs,consRhs⟩ := canonicalDeclarations
  refine ⟨block,member,nilCtor,consCtor,_,names,certificate (by decide),step,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,entryNames,
    formerEq,nilEq,consEq,recEq,nilRhs,consRhs,?_,?_,?_,?_,?_,?_,?_⟩
  · exact .inr ⟨member,List.mem_singleton_self _,rfl,rfl,rfl,rfl,rfl⟩
  · exact .inr ⟨member,List.mem_singleton_self _,rfl,rfl,rfl⟩
  · exact .inr ⟨member,List.mem_singleton_self _,nilCtor,List.mem_cons_self,rfl,rfl,rfl⟩
  · exact .inr ⟨member,List.mem_singleton_self _,consCtor,List.mem_cons_of_mem _ (List.mem_singleton_self _),rfl,rfl,rfl⟩
  · exact .inr ⟨member,List.mem_singleton_self _,nilCtor,rfl,rfl,rfl,rfl,rfl⟩
  · exact .inr ⟨member,List.mem_singleton_self _,consCtor,rfl,rfl,rfl,rfl,rfl⟩
  · intro p q h
    rcases h with old | ⟨m,hm,_,flag,_⟩
    · exact old.elim
    · obtain rfl := List.mem_singleton.mp hm
      contradiction

end VLean.Core.Families.Example.ListFamily
