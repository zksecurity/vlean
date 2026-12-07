import Proof.Families.MutualProjection

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- Pushing one table changes the table lookup only at its own structure. -/
theorem findTable_pushOne (F : ConLeche.Env) (t : ConLeche.ProjTable) (k : ConLeche.Name) :
    (F.pushDelta [] [t]).findTable? k =
      if t.structName = k ∧ (F.find? k).isSome then some t else F.findTable? k := by
  unfold ConLeche.Env.findTable? ConLeche.Env.pushDelta
  have same : ({ consts := [].reverse ++ F.consts, tables := [t].reverse ++ F.tables } : ConLeche.Env).find? k =
      F.find? k := rfl
  rw [same]
  by_cases present : (F.find? k).isSome = true
  · by_cases named : t.structName = k
    · simp [present,named]
    · simp [present,named]
  · simp [present]

private theorem formerNamesDiffer {b : Block} {n : Names}
    (distinct : (b.members.map fun member => n.constant member.former.index).Nodup)
    (i j : Fin b.members.length) (ne : i.val ≠ j.val) :
    n.constant b.members[i].former.index ≠ n.constant b.members[j].former.index := by
  intro eq
  have h := List.Nodup.getElem_inj distinct (i := i.val) (j := j.val)
    (hi := by rw [List.length_map]; exact i.isLt) (hj := by rw [List.length_map]; exact j.isLt)
  rw [List.getElem_map,List.getElem_map] at h
  exact ne (h.mp eq)

variable {V : Type _} [ConLeche.SetTheory V]

/-- Indexing the members through these keeps the statement of `MutualFamily.finishTables` from
re-running the `getElem` bound proofs at every occurrence, which costs gigabytes of memory. -/
abbrev tableMember (b : Block) (i : Fin b.members.length) : Member := b.members[i]

abbrev tableCtor (b : Block) (i : Fin b.members.length) (j : Fin (tableMember b i).ctors.length) : Constructor :=
  (tableMember b i).ctors[j]

set_option maxHeartbeats 1000000 in
/-- Install the projection table of every member with no indices and
exactly one constructor, member by member, leaving the constants, the
model, the recorded blocks and every other table unchanged. -/
theorem MutualFamily.finishTables {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (n : Names) (distinct : (b.members.map fun member => n.constant member.former.index).Nodup)
    (visible : ∀ (i : Fin b.members.length) u,
      ConLeche.formerResSort ((tableMember b i).former.translate n (familyFormals b.numUniverses)).type = some u →
      ∀ φ, u.eval φ = (family.shape n).resSort.eval φ)
    {E : ConLeche.Env} (m : EnvModel V E)
    (M : ConLeche.Name → List Nat → V) (isorts : List (List ConLeche.Level))
    (recorded : (BlockData.ofRun M (family.shape n) isorts).toLfp ∈ m.lfpBlocks)
    (cover : LfpCover m [])
    (found : ∀ i : Fin b.members.length, E.find? (n.constant (tableMember b i).former.index) = some
      (.indInfo ((tableMember b i).former.translate n (familyFormals b.numUniverses))
        (ConLeche.blockCapsAt (family.shape n) i b.recursive)))
    (constructor : ∀ (i : Fin b.members.length) (j : Fin (tableMember b i).ctors.length),
      E.find? (n.constant (tableCtor b i j).index) = some (.ctorInfo
        ((tableCtor b i j).toConstant.translate n (familyFormals b.numUniverses)) b.numParams
        (tableCtor b i j).numFields (n.constant (tableMember b i).former.index)))
    (plain : ∀ i : Fin b.members.length,
      ConLeche.reservedBasisNames.contains (n.constant (tableMember b i).former.index) = false)
    (plainCtor : ∀ (i : Fin b.members.length) (j : Fin (tableMember b i).ctors.length),
      ConLeche.reservedBasisNames.contains (n.constant (tableCtor b i j).index) = false)
    (formerLeaf : ∀ i : Fin b.members.length,
      m.M (n.constant (tableMember b i).former.index) = (BlockData.ofRun M (family.shape n) isorts).formerLeaf i)
    (ctorLeaf : ∀ (i : Fin b.members.length) (j : Fin (tableMember b i).ctors.length),
      m.M (n.constant (tableCtor b i j).index) = ctorLeafAt (BlockData.ofRun M (family.shape n) isorts) i j)
    (fitsPars : let d := BlockData.ofRun M (family.shape n) isorts
      ∀ (i : Fin b.members.length) ψ ts, FitsS (d.params ψ) ts → FitsS (d.pars i ψ) ts)
    (small : let d := BlockData.ofRun M (family.shape n) isorts
      (∃ η, d.w η ≠ 0) → ∀ φ ps, FitsS (d.params φ) ps → d.w φ = 0 →
        ∀ (i : Fin b.members.length) (j : Fin (tableMember b i).ctors.length),
          TeleIn 0 (d.fields φ i j ps (d.toLfp.holes φ ps (d.toLfp.carrier φ ps)))) :
    ∃ (F : ConLeche.Env) (out : EnvModel V F), F.consts = E.consts ∧ out.M = m.M ∧
      out.lfpBlocks = m.lfpBlocks ∧ LfpCover out [] ∧
      (∀ i : Fin b.members.length, (tableMember b i).numIndices = 0 → HasStructureTable n F b (tableMember b i)) ∧
      ∀ k, (∀ i : Fin b.members.length, k ≠ n.constant (tableMember b i).former.index) →
        F.findTable? k = E.findTable? k := by
  have lpsEq : (family.shape n).lps = familyFormals b.numUniverses := family.shape_lps n
  have step : ∀ k, k ≤ b.members.length → ∃ (F : ConLeche.Env) (out : EnvModel V F),
      F.consts = E.consts ∧ out.M = m.M ∧ out.lfpBlocks = m.lfpBlocks ∧ LfpCover out [] ∧
      (∀ i : Fin b.members.length, i.val < k → (tableMember b i).numIndices = 0 →
        HasStructureTable n F b (tableMember b i)) ∧
      ∀ name, (∀ i : Fin b.members.length, i.val < k → name ≠ n.constant (tableMember b i).former.index) →
        F.findTable? name = E.findTable? name := by
    intro k
    induction k with
    | zero => intro _; exact ⟨E,m,rfl,rfl,rfl,cover,fun i h => absurd h (Nat.not_lt_zero _),fun _ _ => rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨F,out,cs,same,blocks,cov,tables,others⟩ := ih (by omega)
      let i : Fin b.members.length := ⟨k,by omega⟩
      have findF (x : ConLeche.Name) : F.find? x = E.find? x := by
        simp only [ConLeche.Env.find?,cs]
      by_cases single : (tableMember b i).numIndices = 0 ∧ ∃ c, (tableMember b i).ctors = [c]
      · obtain ⟨indexFree,c,one⟩ := single
        have oneK : b.members[k].ctors = [c] := one
        have j0 : 0 < (tableMember b i).ctors.length := by
          change 0 < b.members[k].ctors.length; rw [oneK]; simp
        let j : Fin (tableMember b i).ctors.length := ⟨0,j0⟩
        have eq : (tableCtor b i j) = c := by
          change b.members[k].ctors[0]'(by rw [oneK]; simp) = c
          simp only [oneK,List.getElem_cons_zero]
        have hit := constructor i j
        have leaf := ctorLeaf i j
        have plainC := plainCtor i j
        rw [eq] at hit leaf plainC
        obtain ⟨t,_,parent,ctorName,lps,np,nf,bodies,out',same',blocks'⟩ :=
          family.installProjection n i indexFree one (visible i) out M isorts (blocks ▸ recorded)
            (by rw [findF]; exact found i) (by rw [findF]; exact hit) (plain i) plainC
            (by rw [same]; exact formerLeaf i) (by rw [same]; exact leaf) (fitsPars i)
            (fun nz φ ps fits zero => small nz φ ps fits zero i j)
        refine ⟨_,out',by simp [ConLeche.Env.pushDelta,cs],same'.trans same,blocks'.trans blocks,
          cov.ext blocks' (fun _ _ h => h) (fun _ _ _ h hn _ => ⟨h,hn⟩) (fun _ h => Or.inl h) (fun _ _ _ _ => rfl),?_,?_⟩
        · intro i' lt' indexFree' c' one'
          by_cases at_k : i'.val = k
          · obtain rfl : i' = i := Fin.ext at_k
            obtain rfl : c = c' := List.singleton_inj.mp (one.symm.trans one')
            refine ⟨t,?_,parent,ctorName,np,nf,lps.trans lpsEq,?_⟩
            · rw [findTable_pushOne,findF,found i]
              simp [parent]
            · rw [lpsEq] at bodies; exact bodies
          · obtain ⟨t',hit',rest⟩ := tables i' (by omega) indexFree' c' one'
            refine ⟨t',?_,rest⟩
            rw [findTable_pushOne,parent]
            have ne := formerNamesDiffer distinct i i' (by simp [i]; omega)
            simp only [Fin.getElem_fin] at ne hit' ⊢
            simp only [ne,false_and,ite_false]
            exact hit'
        · intro name away
          rw [findTable_pushOne,parent]
          have ne : n.constant (tableMember b i).former.index ≠ name := fun h => away i (by simp [i]) h.symm
          simp only [ne,false_and,ite_false]
          exact others name (fun i' lt' => away i' (by omega))
      · refine ⟨F,out,cs,same,blocks,cov,?_,?_⟩
        · intro i' lt' indexFree' c' one'
          by_cases at_k : i'.val = k
          · obtain rfl : i' = i := Fin.ext at_k
            exact False.elim (single ⟨indexFree',c',one'⟩)
          · exact tables i' (by omega) indexFree' c' one'
        · intro name away
          exact others name (fun i' lt' => away i' (by omega))
  obtain ⟨F,out,cs,same,blocks,cov,tables,others⟩ := step b.members.length (Nat.le_refl _)
  exact ⟨F,out,cs,same,blocks,cov,fun i => tables i i.isLt,fun k away => others k (fun i _ => away i)⟩

end VLean.Core.Families
