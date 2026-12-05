import Proof.Families.StageReplays
import Proof.Families.DirectRows

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness Locality VLean.TermAdmission ConLeche.Model ConLeche.Sem

private theorem keptFold {K : Nat → Prop} {ds : List Expr} {z : Expr}
    (dom : ∀ a ∈ ds, Kept K a) (last : Kept K z) : Kept K (ds.foldr Expr.pi z) := by
  induction ds with
  | nil => exact last
  | cons a ds ih =>
    exact ⟨dom a List.mem_cons_self,ih (fun d hd => dom d (List.mem_cons_of_mem _ hd))⟩

/-- All constants in the direct recursor type come from the former, the
constructors or a domain in an already formed constructor type. -/
theorem DirectMember.typeReferences {roles ann Γ b m} (h : DirectMember roles ann Γ b m)
    {K : Nat → Prop} (former : K m.former.index)
    (ctors : ∀ c ∈ m.ctors, Kept K c.type ∧ K c.index) :
    Kept K m.recursor.type := by
  obtain ⟨l,minors,_,_,len,shape,_,rows⟩ := h.shape
  rw [shape]
  refine ⟨⟨former,trivial⟩,keptFold ?_ ⟨former,trivial,trivial⟩⟩
  intro t ht
  obtain ⟨j,atTy⟩ := List.getElem?_of_mem ht
  have valid : j < m.ctors.length := len ▸ (List.getElem?_eq_some_iff.mp atTy).1
  let c := m.ctors[j]
  obtain ⟨field,form,rfl,_⟩ := (rows j c t (List.getElem?_eq_getElem valid) atTy).shape
  obtain ⟨ty,entry⟩ := ctors c (List.getElem_mem valid)
  cases form with
  | nullary => exact ⟨trivial,entry⟩
  | field domain shifted _ eq _ _ _ _ _ sub =>
    rw [eq] at ty
    exact ⟨plainKept sub ty.1,trivial,entry,trivial⟩

theorem DirectMember.replayType {roles ann Γ b member} (h : DirectMember roles ann Γ b member)
    (fixed : withColumns Γ b roles = Γ)
    {V : Type _} [ConLeche.SetTheory V] {n E F} (m : EnvModel V F)
    (ag : Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (preserve : ∀ k ci, E.find? k = some ci → F.find? k = some ci)
    (ordinary : ∀ e ∈ b.entries, roles b e.position = none)
    (recVacant : F.find? (n.constant member.recursor.index) = none)
    (ctors : let G := withTypes Γ b roles (b.formers ++ b.constructors); Agreements G.1 G.2 n F) :
    let G := withTypes Γ b roles (b.formers ++ b.constructors)
    ∃ u, Core.Check G.1 G.2 member.recursor.type (.sort u) := by
  obtain ⟨_,_,_,_,_,_,formed,_⟩ := h.shape
  exact replayRecursorTyping h.single fixed m ag owners scope preserve ordinary recVacant ctors
    (fun {_} _ former types _ _ => h.typeReferences former types) formed

private theorem stripTranslatedFold (n : Names) (ds : List Expr) (e : Expr) :
    (term n id (ds.foldr Expr.pi e)).stripPis ds.length =
      some (ds.map (term n id),term n id e) := by
  induction ds with
  | nil => rfl
  | cons a ds ih =>
    simp only [List.foldr_cons,List.length_cons,term,ConLeche.Expr.stripPis,ih,List.map_cons,Option.map_some]

theorem DirectMember.recursorSpine {roles ann Γ b m} (h : DirectMember roles ann Γ b m) (n : Names) :
    ∃ ds, (m.recursor.translate n b.recFormals).type.stripPis b.recPrefix =
      some (ds,.forallE
        (.const (n.constant m.former.index) ((familyFormals b.numUniverses).map .param))
        (.app (.bvar b.recPrefix) (.bvar 0))) := by
  obtain ⟨_,minors,_,_,len,shape,_,_⟩ := h.shape
  let ns := declarationNames n b.recFormals
  have prefixSize : b.recPrefix = minors.length + 1 := by
    simp [Block.recPrefix,Block.constructors,h.single,h.noParams,len,List.zipIdx,Nat.add_comm]
  refine ⟨term ns id (directMotive b m) :: minors.map (term ns id),?_⟩
  change (term ns id m.recursor.type).stripPis _ = _
  rw [shape,prefixSize]
  change Option.map (fun x => (term ns id (directMotive b m) :: x.1,x.2))
    ((term ns id (minors.foldr Expr.pi (directResult b m))).stripPis minors.length) = _
  rw [stripTranslatedFold]
  simp only [Option.map_some,directResult,directMajor,term,len]
  change some (_, ConLeche.Expr.forallE (.const (n.constant m.former.index)
    ((universes b.numUniverses b.large.toNat).map (level ns))) _) = _
  rw [show (universes b.numUniverses b.large.toNat).map (level ns) =
    (familyFormals b.numUniverses).map .param from selectedFormals b n]

end VLean.Core.Families
