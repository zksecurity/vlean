import Proof.Families.NestedRoseRawAdmission
import Proof.Families.NestedPublicWitnessHistories
import Proof.TermAdmission.PublicSoundnessBridge
import Proof.TermAdmission.AutoParamCovered

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission Core.Families Core.Families.Nested

open VLean.FamilySoundness.NestedRose
open VLean.FamilySoundness

theorem nestedRoseWitness :
    ∃ (Γ : Context) (list : Block),
      Admits [.nested block,.family list] Γ ∧
      list.members.map (fun m => (m.former.index,m.former.name)) = [(0,listName)] ∧
      Γ.2.ctorOf 1 0 0 ∧
      Γ.2.recItem 6 0 1 5 nodeRhs ∧ Γ.2.recItem 7 0 0 1 nilRhs ∧ Γ.2.recItem 7 1 2 2 consRhs ∧
      Red Γ.1 Γ.2 auxCall nilBranch := by
  refine ⟨RawAdmission.after,listBlock,RawAdmission.reaches,rfl,?_,?_,RawAdmission.auxNilItem,?_,
    RawAdmission.auxNilReduces⟩
  · exact .inl (.inr ⟨_,.head _,_,rfl,rfl,rfl⟩)
  · exact .inr ⟨_,.head _,_,rfl,rfl,rfl,rfl,rfl⟩
  · exact .inr ⟨_,.tail _ (.head _),_,rfl,rfl,rfl,rfl,rfl⟩


theorem nestedRosePublicCertificate :
    ∃ (list : Block) (before after : Context)
      (src : PublicCheck.Sources before (sourceGroups [.family list]))
      (w : PublicCheck.RelaxedWitness),
      Admits [.family list] before ∧
      list.members.map (fun m => (m.former.index,m.former.name)) = [(0,listName)] ∧
      NewNames [.family list] (.nested block) ∧
      (∀ c ∈ block.constants, c.name ∉ Reserved.protectedNames) ∧
      PublicCheck.RelaxedCertificate (Reserved.roles (canonical [.family list]))
        (Reserved.annotations (canonical [.family list])) (sourceGroups [.family list])
        before block src w after := by
  refine ⟨listBlock,userBefore,_,roseSources,rw,
    UserListElimination.reachesFamily,rfl,?_,?_,rose_certificate_extension⟩
  · intro c hc d hd prev hp
    obtain rfl := List.mem_singleton.mp hd
    change c ∈ [_,_,_,_] at hc
    change prev ∈ [_,_,_,_] at hp
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hc hp
    rcases hc with rfl | rfl | rfl | rfl <;>
      rcases hp with rfl | rfl | rfl | rfl <;> decide
  · decide

private theorem nestedUnprotectedOfAdmits {xs : List Declaration} {Γ : Context}
    (h : Admits xs Γ) : ∀ p, Declaration.nested p ∈ xs →
      ∀ c ∈ p.constants, c.name ∉ Reserved.protectedNames := by
  induction h with
  | empty => intro p hp; cases hp
  | point _ _ _ ih | quotient _ _ _ ih =>
    intro p hp
    exact ih p ((List.mem_cons.mp hp).resolve_left (by intro eq; cases eq))
  | family _ _ _ _ _ ih =>
    intro p hp
    exact ih p ((List.mem_cons.mp hp).resolve_left (by intro eq; cases eq))
  | nested _ _ unprotected _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with eq | old
    · obtain rfl := Declaration.nested.inj eq
      exact unprotected
    · exact ih p old

theorem nestedNatRejected (xs : List Declaration) (Γ : Context) (p : PublicBlock)
    (admitted : Admits xs Γ) (seen : Declaration.nested p ∈ xs)
    (named : ∃ c ∈ p.constants, c.name = ConLeche.natName) : False := by
  obtain ⟨c, hc, name⟩ := named
  exact nestedUnprotectedOfAdmits admitted p seen c hc (by rw [name]; decide)

theorem nestedRoseCoveredModel (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Context) (list : Block),
      let xs : List Declaration := [.nested block,.family list]
      Admits xs Γ ∧ (∀ d ∈ xs, Covered d) ∧ StandardAxiomsOnly xs ∧
      list.members.map (fun m => (m.former.index,m.former.name)) = [(0,listName)] ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate xs)) := by
  let xs : List Declaration := [.nested block,.family listBlock]
  have coverage : ∀ d ∈ xs, Covered d := by
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact VLean.FamilySoundness.NestedRawChain.rose_unprotected
    · obtain rfl := List.mem_singleton.mp hd
      exact .inl (by decide)
  have standard : StandardAxiomsOnly xs := by
    intro later p prior eq _
    have mem : Declaration.point p ∈ xs := by
      rw [eq]
      exact List.mem_append_right _ (.head _)
    simp [xs] at mem
  exact ⟨RawAdmission.after,listBlock,RawAdmission.reaches,coverage,standard,rfl,
    coveredSoundnessStandard V RawAdmission.after ⟨xs,RawAdmission.reaches⟩ coverage standard⟩

theorem nestedMutualCoveredModel (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Context) (list : Block) (p : PublicBlock),
      let xs : List Declaration := [.nested p,.family list]
      Admits xs Γ ∧ (∀ d ∈ xs, Covered d) ∧ StandardAxiomsOnly xs ∧
      list.members.map (fun m => (m.former.index,m.former.name)) = [(0,listName)] ∧
      p.original.numUniverses = 0 ∧ p.original.numParams = 0 ∧
      p.original.members.map (fun m => (m.former.index,m.former.type,m.ctors.map (·.type))) =
        [(4,.sort (.succ .zero),[.pi (.app (.const 0 [.zero]) (.const 5 [])) (.const 4 [])]),
         (5,.sort (.succ .zero),[.pi (.app (.const 0 [.zero]) (.const 4 [])) (.const 5 [])])] ∧
      p.auxiliary.length = 2 ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate xs)) := by
  let xs : List Declaration := [.nested NestedMutual.block,.family listBlock]
  have coverage : ∀ d ∈ xs, Covered d := by
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact NestedRawChain.mut_unprotected
    · obtain rfl := List.mem_singleton.mp hd
      exact .inl (by decide)
  obtain ⟨hu,hp,signature,aux⟩ := NestedPublicWitnessHistories.mut_signature
  exact ⟨_,listBlock,NestedMutual.block,NestedPublicWitnessHistories.mut_reaches,coverage,
    NestedPublicWitnessHistories.mut_standard,NestedPublicWitnessHistories.list_member,hu,hp,signature,aux,
    coveredSoundnessStandard V _ ⟨xs,NestedPublicWitnessHistories.mut_reaches⟩ coverage
      NestedPublicWitnessHistories.mut_standard⟩

theorem nestedThroughNestedCoveredModel (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Context) (list : Block) (box p : PublicBlock),
      let xs : List Declaration := [.nested p,.nested box,.family list]
      Admits xs Γ ∧ (∀ d ∈ xs, Covered d) ∧ StandardAxiomsOnly xs ∧
      list.members.map (fun m => (m.former.index,m.former.name)) = [(0,listName)] ∧
      box.original.numUniverses = 0 ∧ box.original.numParams = 1 ∧
      box.original.members.map (fun m => (m.former.index,m.former.type,m.ctors.map (·.type))) =
        [(4,.pi (.sort (.succ .zero)) (.sort (.succ .zero)),
          [.pi (.sort (.succ .zero)) (.pi (.bvar 0) (.app (.const 4 []) (.bvar 1))),
           .pi (.sort (.succ .zero)) (.pi (.app (.const 0 [.zero]) (.app (.const 4 []) (.bvar 0)))
             (.app (.const 4 []) (.bvar 1)))])] ∧
      box.auxiliary.length = 1 ∧ p.original.numUniverses = 0 ∧ p.original.numParams = 0 ∧
      p.original.members.map (fun m => (m.former.index,m.former.type,m.ctors.map (·.type))) =
        [(9,.sort (.succ .zero),[.pi (.app (.const 4 []) (.const 9 [])) (.const 9 [])])] ∧
      p.auxiliary.length = 2 ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate xs)) := by
  let xs : List Declaration := [.nested NestedThroughBox.block,.nested NestedBox.block,.family listBlock]
  have coverage : ∀ d ∈ xs, Covered d := by
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact NestedRawChain.thr_unprotected
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact NestedRawChain.box_unprotected
      · obtain rfl := List.mem_singleton.mp hd
        exact .inl (by decide)
  obtain ⟨bu,bp,bs,ba⟩ := NestedPublicWitnessHistories.box_signature
  obtain ⟨tu,tp,ts,ta⟩ := NestedPublicWitnessHistories.thr_signature
  exact ⟨_,listBlock,NestedBox.block,NestedThroughBox.block,NestedPublicWitnessHistories.thr_reaches,
    coverage,NestedPublicWitnessHistories.thr_standard,NestedPublicWitnessHistories.list_member,
    bu,bp,bs,ba,tu,tp,ts,ta,
    coveredSoundnessStandard V _ ⟨xs,NestedPublicWitnessHistories.thr_reaches⟩ coverage
      NestedPublicWitnessHistories.thr_standard⟩

theorem autoParamOrdinaryFamilyCoveredModel (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Context) (list b : Block) (syn : PublicBlock) (wrapper : Point),
      let xs : List Declaration := [.family b,.point wrapper,.nested syn,.family list]
      let ann := Reserved.annotations (canonical [.point wrapper,.nested syn,.family list])
      let wrapped : Expr := apps (.const 9 [.succ .zero]) [.const 4 [],.const 5 []]
      let under : Expr := apps (.const 9 [.succ .zero]) [.const 4 []]
      let over : Expr := apps (.const 9 [.succ .zero]) [.const 4 [],.const 5 [],.const 5 []]
      Admits xs Γ ∧ (∀ d ∈ xs, Covered d) ∧ StandardAxiomsOnly xs ∧
      list.members.map (fun m => (m.former.index,m.former.name)) = [(0,listName)] ∧
      Reserved.syntaxWitness 4 syn = true ∧
      syn.original.members.map (fun m => (m.former.index,m.former.type,m.ctors.map (·.type))) =
        [(4,.sort (.succ .zero),[.const 4 [],
          .pi (.app (.const 0 [.zero]) (.const 4 [])) (.const 4 [])])] ∧
      wrapper = ⟨9,ConLeche.autoParamName,1,Reserved.autoParamType 4,
        .definition (Reserved.autoParamBody 4)⟩ ∧
      b.members.map (fun m => (m.former.index,m.former.type,m.ctors.map (·.type))) =
        [(10,.sort (.succ .zero),[.pi wrapped (.const 10 [])])] ∧
      canonical xs 9 = some ConLeche.autoParamName ∧ ann 9 = some 2 ∧
      Strips ann wrapped (.const 4 []) ∧
      (∀ out, Strips ann under out → out = under) ∧
      (∀ out, Strips ann over out → out = over) ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate xs))  := by
  obtain ⟨Γ,list,b,syn,wrapper,admitted,coverage,standard,listMember,syntaxWitness,syntaxSignature,
    wrapperShape,familySignature,canonicalSlot,annSlot,saturated,under,over⟩ :=
    AutoParamCovered.autoParamOrdinaryFamilyClosed
  exact ⟨Γ,list,b,syn,wrapper,admitted,coverage,standard,listMember,syntaxWitness,syntaxSignature,
    wrapperShape,familySignature,canonicalSlot,annSlot,saturated,under,over,
    coveredSoundnessStandard V Γ ⟨[.family b,.point wrapper,.nested syn,.family list],admitted⟩ coverage standard⟩

end VLean.TermAdmission
