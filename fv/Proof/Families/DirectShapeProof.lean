import Proof.Families.MotiveLevel
import Proof.Families.StageReplays
import Proof.Families.DirectRows

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness Locality VLean.TermAdmission ConLeche.Model ConLeche.Sem

theorem keptFold {K : Nat → Prop} {ds : List Expr} {z : Expr}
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
  obtain ⟨l,minors,_,_,⟨len,shape,_⟩,rows⟩ := h.shape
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
  obtain ⟨_,_,_,_,⟨_,_,formed⟩,_⟩ := h.shape
  exact replayRecursorTyping h.single fixed m ag owners scope preserve ordinary recVacant ctors
    (fun {_} _ former types _ _ => h.typeReferences former types) formed

private theorem stripTranslatedFold (n : Names) (ds : List Expr) (e : Expr) :
    (term n id (ds.foldr Expr.pi e)).stripPis ds.length =
      some (ds.map (term n id),term n id e) := by
  induction ds with
  | nil => rfl
  | cons a ds ih =>
    simp only [List.foldr_cons,List.length_cons,term,ConLeche.Expr.stripPis,ih,List.map_cons,Option.map_some]

theorem DirectRecursorShape.spine {Γ b m minors} (h : DirectRecursorShape Γ b m minors)
    (single : b.members = [m]) (noParams : b.numParams = 0) (n : Names) :
    ∃ ds, (m.recursor.translate n b.recFormals).type.stripPis b.recPrefix =
      some (ds,.forallE
        (.const (n.constant m.former.index) ((familyFormals b.numUniverses).map .param))
        (.app (.bvar b.recPrefix) (.bvar 0))) := by
  obtain ⟨len,shape,_⟩ := h
  let ns := declarationNames n b.recFormals
  have prefixSize : b.recPrefix = minors.length + 1 := by
    simp [Block.recPrefix,Block.constructors,single,noParams,len,List.zipIdx,Nat.add_comm]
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

theorem DirectMember.recursorSpine {roles ann Γ b m} (h : DirectMember roles ann Γ b m) (n : Names) :
    ∃ ds, (m.recursor.translate n b.recFormals).type.stripPis b.recPrefix =
      some (ds,.forallE
        (.const (n.constant m.former.index) ((familyFormals b.numUniverses).map .param))
        (.app (.bvar b.recPrefix) (.bvar 0))) := by
  obtain ⟨_,_,_,_,shape,_⟩ := h.shape
  exact shape.spine h.single h.noParams n

theorem DirectRecursorShape.resultType {Γ b m minors} (h : DirectRecursorShape Γ b m minors)
    (single : b.members = [m]) (noParams : b.numParams = 0) (n : Names) :
    b.numParams < b.recPrefix ∧ ∃ ds, (m.recursor.translate n b.recFormals).type.stripPis (b.recPrefix+1) =
      some (ds,.app (.bvar (b.recPrefix-b.numParams)) (.bvar 0)) := by
  obtain ⟨ds,strip⟩ := h.spine single noParams n
  have pos : 0 < b.recPrefix := by simp only [Block.recPrefix,single,List.length_singleton]; omega
  let A := ConLeche.Expr.const (n.constant m.former.index) ((familyFormals b.numUniverses).map .param)
  let B := ConLeche.Expr.app (.bvar b.recPrefix) (.bvar 0)
  have tail : (ConLeche.Expr.forallE A B).stripPis 1 = some ([A],B) := rfl
  refine ⟨by rwa [noParams],ds ++ [A],?_⟩
  have read := ConLeche.stripPis_append b.recPrefix strip tail
  simpa only [noParams,Nat.sub_zero] using read

theorem DirectMember.resultType {roles ann Γ b m} (h : DirectMember roles ann Γ b m) (n : Names) :
    b.numParams < b.recPrefix ∧ ∃ ds, (m.recursor.translate n b.recFormals).type.stripPis (b.recPrefix+1) =
      some (ds,.app (.bvar (b.recPrefix-b.numParams)) (.bvar 0)) := by
  obtain ⟨_,_,_,_,shape,_⟩ := h.shape
  exact shape.resultType h.single h.noParams n

theorem DirectRecursorShape.motiveLevel {Γ b m minors} (h : DirectRecursorShape Γ b m minors)
    (single : b.members = [m]) (noParams : b.numParams = 0) (n : Names)
    (us : List ConLeche.Level) (φ : ConLeche.Name → Nat) (len : us.length = b.recFormals.length)
    {pre idx : List ConLeche.Expr} {rest body : ConLeche.Expr} {u : ConLeche.Level}
    (peel : ((m.recursor.translate n b.recFormals).type.instantiateLevelParams b.recFormals us).stripPis
      b.recPrefix = some (pre,rest))
    (tail : rest.stripPis 1 = some (idx,body)) (motive : ConLeche.motiveLevel? pre 0 body = some u) :
    u.eval φ = if b.large then ConLeche.Level.assign b.recFormals (lv φ us)
      ((declarationNames n b.recFormals).levelParam 0) else 0 := by
  let ns := declarationNames n b.recFormals
  obtain ⟨pos,ds,raw⟩ := h.resultType single noParams n
  refine motiveLevelFromShape n us φ len ?_ pos raw peel tail motive
  change unindexedMotiveAt (term ns id m.recursor.type) _ _
  rw [noParams,h.typeShape]
  cases flag : b.large <;>
    exact ⟨term ns id (directMajor b m),by simp [directMotive,term,level,flag,ns]⟩

theorem DirectMember.motiveLevel {roles ann Γ b m} (h : DirectMember roles ann Γ b m) (n : Names)
    (us : List ConLeche.Level) (φ : ConLeche.Name → Nat) (len : us.length = b.recFormals.length)
    {pre idx : List ConLeche.Expr} {rest body : ConLeche.Expr} {u : ConLeche.Level}
    (peel : ((m.recursor.translate n b.recFormals).type.instantiateLevelParams b.recFormals us).stripPis
      b.recPrefix = some (pre,rest))
    (tail : rest.stripPis 1 = some (idx,body)) (motive : ConLeche.motiveLevel? pre 0 body = some u) :
    u.eval φ = if b.large then ConLeche.Level.assign b.recFormals (lv φ us)
      ((declarationNames n b.recFormals).levelParam 0) else 0 := by
  obtain ⟨_,_,_,_,shape,_⟩ := h.shape
  exact shape.motiveLevel h.single h.noParams n us φ len peel tail motive

theorem DirectMember.declaredConstructor {roles ann Γ b member} {o : FormerOpening ann Γ b member}
    (h : DirectMember roles ann Γ b member) (n : Names)
    (shape : ∃ l, member.former.type = .sort l ∧ o.blockShape n = directBlock b member n l)
    (inj : Function.Injective n.constant) (j : Fin member.ctors.length)
    (closed : Closed b.numUniverses member.ctors[j].type) :
    Nonempty (ConstructorSyntax (o.blockShape n) 0 j) := by
  obtain ⟨l,minors,sort,_,⟨len,_,_⟩,ctors⟩ := h.shape
  obtain ⟨l',decl,eq⟩ := shape
  have eqLevel : l' = l := Expr.sort.inj (decl.symm.trans sort)
  subst l'
  have valid : j.val < minors.length := by rw [len]; exact j.isLt
  obtain ⟨field,form,_,_⟩ := (ctors j member.ctors[j] minors[j]
    (List.getElem?_eq_getElem j.isLt) (List.getElem?_eq_getElem valid)).shape
  rw [eq]
  exact form.constructorSyntax j.isLt h.noParams n inj closed

theorem zeroNotPositive {l : Level} (zero : Zero l) : ¬ Pos l := by
  induction zero with
  | lz_zero => intro pos; cases pos
  | lz_max _ _ _ _ ihL ihR =>
    intro pos
    cases pos with
    | lp_max_l _ _ h => exact ihL h
    | lp_max_r _ _ h => exact ihR h
  | lz_imax _ _ _ ih =>
    intro pos
    cases pos with
    | lp_imax _ _ h => exact ih h

theorem DirectMember.kShape {roles ann Γ b member} (h : DirectMember roles ann Γ b member)
    (yes : member.isK = true) :
    member.ctors.length ≤ 1 ∧ ∀ j (hj : j < member.ctors.length), member.ctors[j].numFields = 0 := by
  obtain ⟨l,minors,_,flags,⟨len,_,_⟩,ctors⟩ := h.shape
  rcases flags with ⟨_,_,noK⟩ | ⟨zero,size,k⟩
  · rw [noK] at yes; contradiction
  · have one : member.ctors.length = 1 := beq_iff_eq.mp (size.symm.trans (k.symm.trans yes))
    refine ⟨Nat.le_of_eq one,?_⟩
    intro j hj
    have valid : j < minors.length := by rw [len]; exact hj
    obtain ⟨field,form,_,_⟩ := (ctors j member.ctors[j] minors[j]
      (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem valid)).shape
    cases form with
    | nullary count _ => exact count
    | field _ _ _ _ _ _ _ _ pos _ =>
      exact (zeroNotPositive zero pos).elim

theorem DirectMember.majorType {roles ann Γ b member} (h : DirectMember roles ann Γ b member) (n : Names) :
    ∃ ds tail, (member.recursor.translate n b.recFormals).type.stripPis b.recPrefix = some (ds,.forallE
      (ConLeche.Expr.mkAppN (.const (n.constant member.former.index) ((familyFormals b.numUniverses).map .param))
        ((List.range b.numParams).map (fun i => .bvar (b.recPrefix-1-i)))) tail) := by
  obtain ⟨ds,read⟩ := h.recursorSpine n
  exact ⟨ds,_,by simpa [h.noParams,ConLeche.Expr.mkAppN] using read⟩

end VLean.Core.Families
