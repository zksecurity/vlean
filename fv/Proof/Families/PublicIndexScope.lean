import Proof.Families.SharedPublicIndices

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission

private theorem Opens.localScope {ann Γ r p t xs ds z} (op : Opens ann Γ r p t xs ds z) :
    ∀ x ∈ xs, Core.TermScoped (fun _ => True) x := by
  induction op with
  | nil => simp
  | pi _ _ _ _ _ scope _ _ _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact scope
    · exact ih x hx

private theorem translatedLeafBound (n : Names) (t : Expr) (scope : Core.TermScoped (fun _ => True) t) :
    ∀ l ∈ (term n id t).fvarLeaves, l.1 < t.fvb := by
  induction t with
  | fvar d A ih =>
    intro l mem
    simp only [term,ConLeche.Expr.fvarLeaves,id_eq] at mem
    rcases List.mem_cons.mp mem with rfl | hm
    · exact Nat.lt_succ_self _
    · exact Nat.lt_trans (ih scope.2.2.2 l hm) (Nat.lt_succ_of_le scope.2.2.1)
  | app f a ihf iha | pi f a ihf iha | lam f a ihf iha =>
    intro l mem
    simp only [term,ConLeche.Expr.fvarLeaves,List.mem_append] at mem
    exact mem.elim (fun h => Nat.lt_of_lt_of_le (ihf scope.1 l h) (Nat.le_max_left _ _))
      (fun h => Nat.lt_of_lt_of_le (iha scope.2 l h) (Nat.le_max_right _ _))
  | letE A v b ihA ihv ihb =>
    intro l mem
    simp only [term,ConLeche.Expr.fvarLeaves,List.mem_append] at mem
    rcases mem with (h | h) | h
    · exact Nat.lt_of_lt_of_le (ihA scope.1 l h) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ihv scope.2.1 l h) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    · exact Nat.lt_of_lt_of_le (ihb scope.2.2 l h) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | proj _ _ e ih => simpa [term,ConLeche.Expr.fvarLeaves,Expr.fvb] using ih scope
  | _ => simp [term,ConLeche.Expr.fvarLeaves]

theorem publicIndicesAvoidHyps {ann Γ} {b : Block} {m : Member} {c : Constructor} (n : Names)
    {params pre fields ds resultIndices hyps : List Expr} {shifted : Expr}
    (shift : LInst c.type (universes b.numUniverses b.large.toNat) shifted)
    (telescope : Opens ann Γ true params.length shifted (params ++ fields) ds
      (apps (.const m.former.index (universes b.numUniverses b.large.toNat)) (params ++ resultIndices)))
    (closed : Closed b.numUniverses c.type) (paramsIn : ∀ x ∈ params, x ∈ pre)
    (order : LocalsAfter hyps (max (arrayFvb fields) (arrayFvb pre))) :
    ∀ a ∈ resultIndices, ∀ l ∈ (term (declarationNames n b.recFormals) id a).fvarLeaves,
      l.1 ∉ hyps.map localDepth := by
  refine SharedPublicIndices.absent (m := m) n shift telescope closed _ ?_
  intro x hx l hl bad
  obtain ⟨h,hh,eq⟩ := List.mem_map.mp bad
  have above := localsAfterDepth order hh
  have below := translatedLeafBound _ x (telescope.localScope x hx) l hl
  have bound : x.fvb ≤ max (arrayFvb fields) (arrayFvb pre) :=
    (List.mem_append.mp hx).elim
      (fun hp => Nat.le_trans (memberFvbBound (paramsIn x hp)) (Nat.le_max_right ..))
      (fun hf => Nat.le_trans (memberFvbBound hf) (Nat.le_max_left ..))
  omega

end VLean.Core.Families
