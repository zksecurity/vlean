import Proof.EndToEnd.Selection.Nested.Generated

/-! The class bounds of the generated terms, from the reading of the classes
and the computation of the generator's input. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested.Generated
open Core.Families.Nested.PublicCheck

theorem mapM_length {α β : Type} {f : α → Option β} :
    ∀ {as : List α} {bs : List β}, as.mapM f = some bs → bs.length = as.length
  | [], bs, run => by cases run; rfl
  | a :: as, bs, run => by
    rw [List.mapM_cons] at run
    obtain ⟨b, -, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨rest, more, run⟩ := Option.bind_eq_some_iff.mp run
    cases run
    simp [mapM_length more]

/-- Every recursor read eliminates one of the classes read. -/
theorem recCls_lt {nP : Nat} {count : ConLeche.Name → Nat} {recs : List ConLeche.RecShape}
    {rd : ConLeche.ClassRead} (read : ConLeche.classRead nP count recs = some rd) :
    ∀ c ∈ rd.recCls, c < rd.classes.length := by
  simp only [ConLeche.classRead, Option.bind_eq_bind, Option.bind_eq_some_iff] at read
  obtain ⟨rc, -, ⟨ps, body⟩, -, slots, -, heads, headsRead, eq⟩ := read
  cases eq
  refine mapM_all (fun r _ c eq => ?_) headsRead
  obtain ⟨⟨vars, concl⟩, -, eq⟩ := Option.bind_eq_some_iff.mp eq
  dsimp only at eq
  split at eq
  · unfold ConLeche.classOfMotiveVar at eq
    split at eq
    · have bound := (List.findIdx?_eq_some_iff_getElem.mp eq).1
      have same : ∀ s ∈ List.range slots.length,
          (match slots[s]? with | some (.motive _) => true | _ => false) =
            isMotive (slots.getD s default) := by
        intro s hs
        have lt := List.mem_range.mp hs
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]
        cases slots[s] <;> rfl
      have count := countP_range isMotive slots default _ (Nat.le_refl _)
      rw [List.take_length] at count
      rw [classes_length, ← count]
      exact Nat.lt_of_lt_of_eq bound (congrArg List.length (List.filter_congr same))
    · cases eq
  · cases eq

variable {fe : ConLeche.FEnv} {p : ConLeche.BlockShape} {params : List ConLeche.Expr}
  {rd : ConLeche.ClassRead} {data : List (List ConLeche.Expr)} {g : ConLeche.ClassGen}

/-- The computed generator input has one class per class read and per motive,
and its prefix is computed at the empty prefix. -/
theorem generator_bounds (run : pubGenWithData fe p params rd data = some g) :
    g.cls.length = rd.classes.length ∧
      (ConLeche.ClassRead.classes ⟨g.slots, []⟩).length = g.cls.length ∧
      ({ g with pre := [] } : ConLeche.ClassGen).prefixBinders = some g.pre := by
  obtain ⟨Ms, majors, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨cs, -, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨ts, -, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨pre, binders, run⟩ := Option.bind_eq_some_iff.mp run
  cases run
  have count := mapM_length majors
  exact ⟨count, count.symm, binders⟩

end VLean.EndToEnd.Selection.Nested.Generated

#print axioms VLean.EndToEnd.Selection.Nested.Generated.recCls_lt
#print axioms VLean.EndToEnd.Selection.Nested.Generated.generator_bounds
