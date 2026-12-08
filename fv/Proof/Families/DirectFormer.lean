import Proof.Families.DirectRows

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem

theorem literalFormerFormation (Γ : Context) {t : Expr} {l : Level} (sort : t = .sort l) :
    HasSort Γ t (.succ l) :=
  sort.symm ▸ ⟨.sort (.succ l),Core.Recursive.baseFull (.check_sort l ⟨rfl,rfl⟩),Or.inl rfl⟩

/-- At a literal sort, the prepared former in the shared installer is
just the original declaration, at its own universe arguments. -/
theorem directFormerOpening {ann Γ b m l} (shape : m.former.type = .sort l) (np : b.numParams = 0)
    (cd : Closed b.numUniverses m.former.type) (n : Names) :
    ∃ o : FormerOpening ann Γ b m, o.params = [] ∧ o.blockShape n = directBlock b m n l := by
  have bounded : lpb l ≤ b.numUniverses := by
    have := cd.2.2
    rw [shape] at this
    exact this
  obtain ⟨w,inst,_,_⟩ := shiftLevelExists l b.numUniverses b.large.toNat bounded
  let o : FormerOpening ann Γ b m := ⟨w,w,[],[],.sort w,.sort w,np.symm,
    shape.symm ▸ .linst_sort _ _ _ rfl inst,.nil _ rfl,Or.inl rfl,Or.inl rfl⟩
  let ps := familyFormals b.numUniverses
  let F := term (declarationNames n ps) id m.former.type
  have atSort : F = .sort (level (declarationNames n ps) l) := by change term _ id _ = _; rw [shape]; rfl
  have defLv : F.allLevelParamsDefined ps = true := templateLevels n ps _
    (by simpa [ps,familyFormals] using cd.2.2)
  have read : term (declarationNames n b.recFormals) id (.sort w) = F := translatedShift b n id o.shift
  have visible : (ConLeche.formerResSort F).isSome = true := by rw [atSort]; rfl
  have ty : preparedFormer b n m.former.type [] w = F := by
    change formalTerm ps (if (ConLeche.formerResSort F).isSome then F else _) = _
    simpa only [visible,ite_true] using formalTerm_id ps F defLv
  have levelEq : preparedLevel b n w = level (declarationNames n ps) l := by
    rw [atSort] at read
    have eq := formalTerm_id ps F defLv
    rw [atSort] at eq
    change formalLevel ps (level (declarationNames n b.recFormals) w) = _
    have same := ConLeche.Expr.sort.inj read
    rw [same]
    exact ConLeche.Expr.sort.inj eq
  refine ⟨o,rfl,?_⟩
  change singleBlock b m n (preparedFormer b n m.former.type [] w) (preparedLevel b n w) = _
  rw [ty,levelEq]
  rfl

theorem installLiteralFormer {Γ : Context} {b : Block} {m : Member} {l : Level}
    (shape : m.former.type = .sort l) (np : b.numParams = 0) (ni : m.numIndices = 0)
    (cd : Closed b.numUniverses m.former.type) (n : Names)
    {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (model : EnvModel V E)
    (ag : Agreements Γ.1 Γ.2 n E)
    (fresh : E.find? (n.constant m.former.index) = none)
    (ordinary : ConLeche.reservedBasisNames.contains (n.constant m.former.index) = false)
    (literal : ConLeche.litGuardNames.contains (n.constant m.former.index) = false)
    (op : n.constant m.former.index ∉ ConLeche.natOpNames)
    (divmod : n.constant m.former.index ∉ ConLeche.natDivModNames)
    (off : OffBase E model.M) (cover : LfpCover model []) :
    let p := directBlock b m n l
    let cv := m.former.translate n p.lps
    let ci := ConLeche.ConstantInfo.indInfo cv (ConLeche.blockCapsAt p 0 b.recursive)
    let EF := E.consC ci
    ∃ mF : EnvModel V EF, AgreeOn E model.M mF.M ∧ OffBase EF mF.M ∧ LfpCover mF [cv.name] ∧
      mF.M cv.name = (BlockData.ofRun model.M p [[]]).formerLeaf 0 ∧
      EF.find? cv.name = some ci ∧ mF.lfpBlocks = model.lfpBlocks := by
  intro p cv ci EF
  apply installFormer (Γ := Γ) ⟨_,literalFormerFormation Γ shape⟩ cd p [[]] (Nat.zero_lt_succ 0)
    n cv rfl (by change (familyFormals _).length = _; simp [familyFormals]) rfl [] p.resSort
    _ (fun _ => rfl) model (fun _ => rfl)
    (agreementsAtFormals (Γ := Γ) ag p.lps) fresh ordinary literal op divmod off cover
  change cv.type.stripPis (b.numParams + m.numIndices) = _
  rw [np,ni]
  change ((term (declarationNames n p.lps) id m.former.type).stripPis 0) = _
  rw [shape]
  rfl

end VLean.Core.Families
