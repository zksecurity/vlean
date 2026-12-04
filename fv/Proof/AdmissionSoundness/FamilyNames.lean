import Proof.AdmissionSoundness.FamilyAssembly

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.AdmissionRules VLean.CoreSoundness

-- The generated recursor name is a function of its parent. The admission
-- row checks the suffix digest, irrespective of how either slot is renamed.
private theorem memberSuffix {s : Store} {j : Inputs s} {f : FamilyContext} {xs : List Publication}
    (row : Admission s j xs) (out : (⟨1,.free,.familyContext f⟩ : Publication) ∈ xs) :
    s.stored .slot f.ind ∧ s.stored .slot f.recursor ∧ (s.slot f.ind).kind = 4 ∧
      (s.slot f.recursor).kind = 6 ∧ (s.slot f.recursor).name =
      s.tagged .nameStr [3,114,101,99] [(s.slot f.ind).name] := by
  cases row <;> simp [MemberPublication.outputs] at out
  case adm_family =>
    expose_names
    subst f
    rw [‹family = _›]
    exact ⟨‹s.allStored .slot _› _ (by simp),‹s.allStored .slot _› _ (by simp),
      by assumption,by assumption,‹(s.slot r).name = nameStrHash›.trans ‹nameStrHash = _›⟩

private def owns (fs : List FamilyContext) (recursor parent : Nat) : Prop :=
  ∃ f ∈ fs, recursor = f.recursor.val ∧ parent = f.ind.val

-- Every public unpinned slot can be named by its identifier. Give
-- recursors the required "rec" suffix instead. Collision freedom here
-- concerns only the opened NAME_STR digests for members of these blocks.
theorem directFamilyNames {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (fs : List FamilyContext)
    (rows : ∀ f ∈ fs, ∃ xs, Admission s j xs ∧ (⟨1,.free,.familyContext f⟩ : Publication) ∈ xs)
    (pub : ∀ f ∈ fs, s.privateSlot f.ind = false ∧ s.privateSlot f.recursor = false)
    (separate : ∀ f ∈ fs, ∀ g ∈ fs, s.tagged .nameStr [3,114,101,99] [(s.slot f.ind).name] =
      s.tagged .nameStr [3,114,101,99] [(s.slot g.ind).name] → (s.slot f.ind).name = (s.slot g.ind).name) :
    ∃ n : Names, Function.Injective n.constant ∧ n.levelParam = slotNames.levelParam ∧
      (∀ i, (∀ f ∈ fs, f.recursor.val ≠ i) → n.constant i = .num .anonymous i) ∧
      (∀ f ∈ fs, n.constant f.recursor.val = (n.constant f.ind.val).str "rec") ∧
      ∀ i, n.constant i ∉ ConLeche.reservedBasisNames := by
  classical
  have data f (hf : f ∈ fs) : s.stored .slot f.ind ∧ s.stored .slot f.recursor ∧
      (s.slot f.ind).kind = 4 ∧ (s.slot f.recursor).kind = 6 ∧ (s.slot f.recursor).name =
      s.tagged .nameStr [3,114,101,99] [(s.slot f.ind).name] := by
    obtain ⟨_,row,h⟩ := rows f hf
    exact memberSuffix row h
  have parent {i x y : Nat} (hx : owns fs i x) (hy : owns fs i y) : x = y := by
    obtain ⟨f,hf,rfl,rfl⟩ := hx
    obtain ⟨g,hg,eq,rfl⟩ := hy
    have same : f.recursor = g.recursor := Fin.ext eq
    apply congrArg Fin.val
    apply v.publicNamesUnique _ _ (data f hf).1 (data g hg).1 (pub f hf).1 (pub g hg).1
    apply separate f hf g hg
    rw [← (data f hf).2.2.2.2,same,(data g hg).2.2.2.2]
  have child {x i j : Nat} (ha : owns fs i x) (hb : owns fs j x) : i = j := by
    obtain ⟨f,hf,rfl,rfl⟩ := ha
    obtain ⟨g,hg,rfl,eq⟩ := hb
    have same : f.ind = g.ind := Fin.ext eq
    apply congrArg Fin.val
    apply v.publicNamesUnique _ _ (data f hf).2.1 (data g hg).2.1 (pub f hf).2 (pub g hg).2
    rw [(data f hf).2.2.2.2,(data g hg).2.2.2.2,same]
  let nm := fun i => if h : ∃ k, owns fs i k then (ConLeche.Name.num .anonymous h.choose).str "rec"
      else ConLeche.Name.num .anonymous i
  have other i (h : ∀ f ∈ fs, f.recursor.val ≠ i) : nm i = .num .anonymous i := by
    have none : ¬∃ k, owns fs i k := by
      rintro ⟨_,f,hf,rfl,_⟩; exact h f hf rfl
    simp [nm,none]
  refine ⟨⟨nm,slotNames.levelParam⟩,?_,rfl,other,?_,?_⟩
  · intro a b eq
    change nm a = nm b at eq
    dsimp only [nm] at eq
    split at eq <;> split at eq <;> try contradiction
    · expose_names
      have same := (ConLeche.Name.num.inj (ConLeche.Name.str.inj eq).1).2
      exact child ‹∃ k, owns fs a k›.choose_spec (same.symm ▸ ‹∃ k, owns fs b k›.choose_spec)
    · exact (ConLeche.Name.num.inj eq).2
  · intro f hf
    have distinct (g : FamilyContext) (hg : g ∈ fs) : g.recursor.val ≠ f.ind.val := by
      intro eq
      have clash := (data g hg).2.2.2.1
      rw [show g.recursor = f.ind from Fin.ext eq,(data f hf).2.2.1] at clash
      exact (by decide : (4 : Cell) ≠ 6) clash
    change nm f.recursor.val = (nm f.ind.val).str "rec"
    rw [other _ distinct]
    have own : owns fs f.recursor.val f.ind.val := ⟨f,hf,rfl,rfl⟩
    have hit := Exists.intro _ own
    simp [nm,hit,parent (Exists.choose_spec hit) own]
  · intro i
    change nm i ∉ _
    dsimp only [nm]
    split <;> simp [ConLeche.reservedBasisNames,ConLeche.eqName,ConLeche.eqReflName,ConLeche.natName,
      ConLeche.natZeroName,ConLeche.natSuccName,ConLeche.emptyName,ConLeche.falseName,
      ConLeche.quotName,ConLeche.quotMkName,ConLeche.quotLiftName,ConLeche.quotIndName,ConLeche.quotSoundName]

end VLean.AdmissionSoundness
