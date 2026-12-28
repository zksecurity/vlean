import Proof.EndToEnd.Selection.Nested.Context
import ConLeche.Verify.EnvBound

/-! The generator input of a nested block and its literal majors over a view
which preserves the retained lookups. A class reads its family, and through
`targetCtorsOf` the constructors recorded by that family. Canonicalizing a
class key changes only its parameters, so it still names the same family. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested
open Core Core.Families Core.Families.Nested.PublicCheck

variable {Q : ConLeche.Name → Prop} {v v' : ConLeche.Env} {sh : ConLeche.BlockShape}
  {params : List ConLeche.Expr} {rd : ConLeche.ClassRead} {data : List (List ConLeche.Expr)}
  {gen : ConLeche.ClassGen} {k : ConLeche.ClassKey} {M : ConLeche.TargetMajor}

/-- The constructors recorded by a retained family are retained. -/
abbrev CtorsKept (Q : ConLeche.Name → Prop) (v : ConLeche.Env) : Prop :=
  ∀ i cv caps, Q i → v.find? i = some (.indInfo cv caps) → ∀ c ∈ caps.ctors, Q c

theorem fenv_find (view : ViewMoves Q v v') {i : ConLeche.Name} (kept : Q i) :
    (ConLeche.mkFEnv v').find? i = (ConLeche.mkFEnv v).find? i := by
  rw [ConLeche.mkFEnv_find?, ConLeche.mkFEnv_find?, view.find i kept]

private theorem filterMap_agree {α β : Type} {f g : α → Option β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.filterMap f = xs.filterMap g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h x (List.mem_cons_self ..),
      filterMap_agree fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem mapM_agree {α β : Type} {f g : α → Option β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.mapM f = xs.mapM g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.mapM_cons, List.mapM_cons, h x (List.mem_cons_self ..),
      mapM_agree fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem mapM_forall {α β : Type} {f : α → Option β} {P : β → Prop} :
    ∀ {xs : List α} {ys : List β}, (∀ x ∈ xs, ∀ y, f x = some y → P y) →
      xs.mapM f = some ys → ∀ y ∈ ys, P y
  | [], ys, _, run => by
    cases run
    simp
  | x :: xs, ys, h, run => by
    rw [List.mapM_cons] at run
    obtain ⟨z, hz, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨zs, hzs, run⟩ := Option.bind_eq_some_iff.mp run
    cases run
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h x (List.mem_cons_self ..) _ hz
    · exact mapM_forall (fun a ha => h a (List.mem_cons_of_mem _ ha)) hzs y hy

theorem targetCtors_agree (view : ViewMoves Q v v') (ctors : CtorsKept Q v)
    {i : ConLeche.Name} (kept : Q i) :
    ConLeche.targetCtorsOf (ConLeche.mkFEnv v') i = ConLeche.targetCtorsOf (ConLeche.mkFEnv v) i := by
  unfold ConLeche.targetCtorsOf ConLeche.nestContainer
  dsimp only
  rw [fenv_find view kept]
  split
  · next cv caps stored =>
    rw [ConLeche.mkFEnv_find?] at stored
    rw [filterMap_agree fun c hc => congrArg (Option.bind · (ConLeche.nestCtorEntry i))
      (fenv_find view (ctors i cv caps kept stored c hc))]
  · rfl

/-- A constructor read by `targetCtorsOf` is a stored constant at a name
recorded by the family. -/
theorem targetCtors_stored {i : ConLeche.Name} {np : Nat}
    {cs : List (ConLeche.ConstantVal × Nat)}
    (read : ConLeche.targetCtorsOf (ConLeche.mkFEnv v) i = some (np, cs)) :
    ∃ cv caps, v.find? i = some (.indInfo cv caps) ∧
      ∀ c ∈ cs, ∃ ci, c.1.name ∈ caps.ctors ∧ v.find? c.1.name = some ci ∧
        ci.toConstantVal = c.1 := by
  unfold ConLeche.targetCtorsOf ConLeche.nestContainer at read
  dsimp only at read
  split at read
  · next cv caps stored =>
    rw [ConLeche.mkFEnv_find?] at stored
    refine ⟨cv, caps, stored, fun c hc => ?_⟩
    have entry : ∃ e ∈ caps.ctors.filterMap (fun n =>
        ((ConLeche.mkFEnv v).find? n).bind (ConLeche.nestCtorEntry i)), (e.1, e.2.2) = c := by
      split at read
      · cases read
        cases hc
      · cases read
        exact List.mem_map.mp hc
    obtain ⟨e, mem, rfl⟩ := entry
    obtain ⟨n, listed, eq⟩ := List.mem_filterMap.mp mem
    obtain ⟨ci, found, eq⟩ := Option.bind_eq_some_iff.mp eq
    rw [ConLeche.mkFEnv_find?] at found
    have named : ci.name = n := by
      simpa using List.find?_some (show v.consts.find? (·.name == n) = some ci from found)
    have same : ci.toConstantVal = e.1 := by
      unfold ConLeche.nestCtorEntry at eq
      split at eq
      · split at eq
        · split at eq
          · split at eq
            · cases eq
              rfl
            · cases eq
          · cases eq
        · cases eq
      · cases eq
    have name : e.1.name = n := by
      rw [← same]
      exact named
    exact ⟨ci, name ▸ listed, name ▸ found, same⟩
  · cases read

/-! ## The generator input -/

private theorem former_agree (view : ViewMoves Q v v') {i : ConLeche.Name} (kept : Q i) :
    pubOutsideFormer (ConLeche.mkFEnv v') i = pubOutsideFormer (ConLeche.mkFEnv v) i := by
  funext us
  unfold pubOutsideFormer
  rw [fenv_find view kept]

private theorem pubMajor_agree (view : ViewMoves Q v v') (ctors : CtorsKept Q v)
    (kept : Q k.ind) :
    pubMajor (ConLeche.mkFEnv v') sh params k = pubMajor (ConLeche.mkFEnv v) sh params k := by
  unfold pubMajor pubOutsideIdx
  rw [targetCtors_agree view ctors kept, former_agree view kept]

/-- A computed major has the family of its key. -/
theorem pubMajor_ind {fe : ConLeche.FEnv} (run : pubMajor fe sh params k = some M) :
    M.ind = k.ind := by
  unfold pubMajor at run
  split at run
  · obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
    split at run <;> cases run
    rfl
  · split at run
    · cases run
    · obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
      dsimp only at run
      split at run
      · obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
        cases run
        rfl
      · cases run

/-- The checked key only has its parameters moved. -/
theorem classKey_ind {nP : Nat} {key : ConLeche.ClassKey}
    (run : (ConLeche.classKeyOf (m := Except ConLeche.CheckError) nP params k).toOption = some key) :
    key.ind = k.ind := by
  unfold ConLeche.classKeyOf at run
  dsimp only at run
  split at run <;> cases run
  rfl

private theorem formerTy_agree (view : ViewMoves Q v v') (kept : Q M.ind) :
    pubFormerTy (ConLeche.mkFEnv v') sh M = pubFormerTy (ConLeche.mkFEnv v) sh M := by
  unfold pubFormerTy
  rw [former_agree view kept]

/-- The class majors agree, since every class key names a retained family. -/
theorem pubMajors_agree (view : ViewMoves Q v v') (ctors : CtorsKept Q v)
    (keys : ∀ key ∈ rd.classes, Q key.ind) :
    pubMajors (ConLeche.mkFEnv v') sh params rd = pubMajors (ConLeche.mkFEnv v) sh params rd := by
  refine mapM_agree fun key mem => ?_
  cases eq : (ConLeche.classKeyOf (m := Except ConLeche.CheckError) sh.nP params key).toOption with
  | none => rfl
  | some canon => exact pubMajor_agree view ctors (classKey_ind eq ▸ keys key mem)

/-- Every computed major names a retained family. -/
theorem pubMajors_kept {fe : ConLeche.FEnv} {Ms : List ConLeche.TargetMajor}
    (keys : ∀ key ∈ rd.classes, Q key.ind) (run : pubMajors fe sh params rd = some Ms) :
    ∀ M ∈ Ms, Q M.ind := by
  refine mapM_forall (fun key mem M eq => ?_) run
  obtain ⟨canon, checked, eq⟩ := Option.bind_eq_some_iff.mp eq
  rw [pubMajor_ind eq, classKey_ind checked]
  exact keys key mem

/-- **The generator input is the same over the moved view.** -/
theorem generator_move (view : ViewMoves Q v v')
    (ctors : ∀ i cv caps, Q i → v.find? i = some (.indInfo cv caps) → ∀ c ∈ caps.ctors, Q c)
    (keys : ∀ key ∈ rd.classes, Q key.ind)
    (run : pubGenWithData (ConLeche.mkFEnv v) sh params rd data = some gen) :
    pubGenWithData (ConLeche.mkFEnv v') sh params rd data = some gen := by
  rw [← run]
  unfold pubGenWithData
  rw [pubMajors_agree view ctors keys]
  cases majors : pubMajors (ConLeche.mkFEnv v) sh params rd with
  | none => rfl
  | some Ms =>
    have types : Ms.mapM (pubFormerTy (ConLeche.mkFEnv v') sh) =
        Ms.mapM (pubFormerTy (ConLeche.mkFEnv v) sh) :=
      mapM_agree fun M mem => formerTy_agree view (pubMajors_kept keys majors M mem)
    simp only [Option.bind_eq_bind, Option.bind_some, types]

/-! ## The literal majors -/

/-- **A literal major resolves to the same family over the moved view.** -/
theorem major_move (view : ViewMoves Q v v')
    (ctors : ∀ i cv caps, Q i → v.find? i = some (.indInfo cv caps) → ∀ c ∈ caps.ctors, Q c)
    (key : Q k.ind) (h : MajorLiteral (ConLeche.mkFEnv v) sh params k M) :
    MajorLiteral (ConLeche.mkFEnv v') sh params k M := by
  cases h with
  | member I us args t m member atMember levels parameters =>
    exact .member I us args t m member atMember levels parameters
  | outside I us args np cs cv caps ty s notMember notQuot constructors arity scope nested stored
      literal inst sort sameLevel =>
    exact .outside I us args np cs cv caps ty s notMember notQuot
      ((targetCtors_agree view ctors key).trans constructors) arity scope nested
      ((fenv_find view key).trans stored) literal inst sort sameLevel

/-- **The terms of a literal major are retained**: its family, its parameters
and, for an outside family, its constructors with their types. -/
theorem major_fits (view : ViewMoves Q v v')
    (ctors : ∀ i cv caps, Q i → v.find? i = some (.indInfo cv caps) → ∀ c ∈ caps.ctors, Q c)
    (key : Q k.ind) (args : ∀ x ∈ k.ds, Fits Q x) (pfvs : ∀ x ∈ params, Fits Q x)
    (h : MajorLiteral (ConLeche.mkFEnv v) sh params k M) :
    Q M.ind ∧ (∀ x ∈ M.ds, Fits Q x) ∧
      (M.member = none → ∀ c ∈ M.ctors, Q c.1.name ∧ Fits Q c.1.type) := by
  cases h with
  | member => exact ⟨key, fun x hx => pfvs x (List.mem_of_mem_take hx), nofun⟩
  | outside I us as np cs cv caps ty s notMember notQuot constructors =>
    refine ⟨key, fun x hx => args x (List.mem_of_mem_take hx), fun _ c hc => ?_⟩
    obtain ⟨cv', caps', stored, all⟩ := targetCtors_stored constructors
    obtain ⟨ci, listed, found, same⟩ := all c hc
    have kept := ctors I cv' caps' key stored _ listed
    exact ⟨kept, same ▸ view.type _ ci kept found⟩

end VLean.EndToEnd.Selection.Nested

#print axioms VLean.EndToEnd.Selection.Nested.generator_move
#print axioms VLean.EndToEnd.Selection.Nested.major_move
#print axioms VLean.EndToEnd.Selection.Nested.major_fits
