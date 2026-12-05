import Spec.Rules.Families.Direct
import Proof.Families.ExampleBinders
import Proof.Families.IndexedFrame
import Proof.Families.SingleEntries

set_option autoImplicit false
namespace VLean.Core.Families
open Core.Recursive (baseFull)

private theorem listLevelRead {xs : List Level} {i : Nat} {u : Level} (hit : xs[i]? = some u) :
    LGet xs i u := by
  have go : ∀ (ys : List Level) i, ys.reverse[i]? = some u → LGet ys.reverse i u := by
    intro ys
    induction ys with
    | nil => simp
    | cons a ys ih =>
      intro i hit
      rw [List.reverse_cons] at hit ⊢
      by_cases earlier : i < ys.reverse.length
      · rw [List.getElem?_append_left earlier] at hit
        exact .lget_prev _ _ _ _ (by simpa using earlier) (ih i hit)
      · have valid := (List.getElem?_eq_some_iff.mp hit).1
        rw [List.length_append,List.length_singleton] at valid
        have eq : i = ys.reverse.length := by omega
        subst i
        rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at hit
        obtain rfl := Option.some.inj hit
        exact .lget_last _ _ _ (by simp)
  exact (by simpa only [List.reverse_reverse] using go xs.reverse i (by rwa [List.reverse_reverse]))

theorem shiftLevelExists (l : Level) (n s : Nat) (bounded : lpb l ≤ n) :
    ∃ l', LInstL l (universes n s) l' ∧ positive l' = positive l ∧ l'.isZero = l.isZero := by
  induction l with
  | zero => exact ⟨_,.linstl_zero _,rfl,rfl⟩
  | param i =>
    have hit : (universes n s)[i]? = some (.param (s+i)) := by
      have lt : i < n := bounded
      simp [universes,lt]
    exact ⟨_,.linstl_param _ _ _ (listLevelRead hit),rfl,rfl⟩
  | succ a ih =>
    obtain ⟨u,h,_,_⟩ := ih bounded
    exact ⟨_,.linstl_succ _ _ _ h,rfl,rfl⟩
  | max a b ih kh =>
    obtain ⟨u,h,pu,zu⟩ := ih (Nat.max_le.mp bounded).1
    obtain ⟨v,k,pv,zv⟩ := kh (Nat.max_le.mp bounded).2
    exact ⟨_,.linstl_max _ _ _ _ _ h k,by simp [positive,pu,pv],by simp [Level.isZero,zu,zv]⟩
  | imax a b ih kh =>
    obtain ⟨u,h,_,_⟩ := ih (Nat.max_le.mp bounded).1
    obtain ⟨v,k,pv,zv⟩ := kh (Nat.max_le.mp bounded).2
    exact ⟨_,.linstl_imax _ _ _ _ _ h k,pv,zv⟩

/-- The empty direct rule requires no constructor judgments. Its literal
sort and fixed recursor shape instantiate the nonrecursive family proof. -/
theorem EmptyMember.toIndexed {roles Γ b m} (empty : EmptyMember roles Γ b m) (ann : Nat → Option Nat)
    (formerClosed : Closed b.numUniverses m.former.type) :
    IndexedMember roles ann Γ b m := by
  obtain ⟨l,atSort⟩ := empty.formerSort
  have bounded : lpb l ≤ b.numUniverses := by
    have := formerClosed.2.2
    rw [atSort] at this
    exact this
  obtain ⟨shifted,inst,_,_⟩ := shiftLevelExists l b.numUniverses b.large.toNat bounded
  have original : HasSort Γ (.sort l) (.succ l) :=
    ⟨.sort (.succ l),baseFull (.check_sort l ⟨rfl,rfl⟩),Or.inl rfl⟩
  refine ⟨empty.single,empty.nonrecursive,⟨_,atSort.symm ▸ original⟩,?_,?_⟩
  · rw [atSort]
    exact .occurs_leaf _ _ rfl
  let A := directMajor b m
  let M := directMotive b m
  let mot := Expr.fvar 0 M
  let major := Expr.fvar 1 A
  refine ⟨shifted,shifted,[],[],[],[],[],0,1,.sort shifted,.sort shifted,M,[],
    ?_,?_,by simp [empty.noConstructors],by simp [empty.noConstructors],?_,?_⟩
  · exact ⟨empty.noParams.symm,empty.noIndices.symm,rfl, atSort.symm ▸ .linst_sort _ _ _ rfl inst,
      .nil _ rfl,by simp,Or.inl rfl,Or.inl rfl⟩
  · refine ⟨?_,?_⟩ <;> simp [empty.large,empty.noK,empty.noConstructors]
  · simp [empty.noConstructors]
  · refine ⟨?_,?_,?_,empty.formed⟩
    · change LocalsAfter ([mot] ++ [major]) 0
      apply LocalsAfter.locals_after_snoc
      · simp [mot,Expr.fvb,arrayFvb]
      · simp [A,directMajor,Expr.fvb]
      · apply LocalsAfter.locals_after_snoc [] _ 0 0
        · exact Nat.le_refl _
        · simp [M,directMotive,directMajor,Expr.fvb]
        · exact .locals_after_nil _
    · change ClosePi Abs M [] M
      exact .close_pi_nil _ (by simp [M,directMotive,directMajor,Expr.lbr])
    · change ClosePi Abs (.app mot major) ([mot] ++ [major]) m.recursor.type
      rw [empty.shape]
      simp only [directResult,empty.noConstructors,List.length_nil,Nat.zero_add]
      have build := Example.closePis [major,mot] (.app mot major)
      simp [Example.closable,Example.close,Example.bind,Example.agrees,major,mot,A,M,
        directMajor,directMotive,directResult,Expr.lbr,Expr.fvb,empty.noConstructors] at build
      exact build

/-- The nonrecursive family and empty rules both supply the semantic
certificate used by the installer. No additional premises are imposed
on the empty rule. -/
theorem FamilyStep.indexedCertificate {roles ann Γ b out} (step : FamilyStep roles ann Γ b out) :
    ∃ member, IndexedMember roles ann (withColumns Γ b roles) b member ∧
      (b.entries.map (·.constant.index)).Nodup ∧
      (∀ e ∈ b.entries, Closed e.universes e.constant.type) ∧
      (∀ c ∈ member.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs) ∧
      out = published roles Γ b := by
  cases step with
  | nonrecursive m h indices _ _ types bodies => exact ⟨m,h,indices,types,bodies,rfl⟩
  | empty m h indices _ _ types =>
    exact ⟨m,h.toIndexed ann (types _ (formerEntry h.single)),indices,types,
      by simp [h.noConstructors],rfl⟩

end VLean.Core.Families
