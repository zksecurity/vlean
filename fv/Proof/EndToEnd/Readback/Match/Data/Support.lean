import Proof.K.History.Closure
import Proof.K.History.Reuse.Declared

/-! The references in the stored types of a block of an admitted history.

`Closure.TermsKept` counts the constants of a published term but not the owners
of its projections. The names in a public record depend on both. The checks of
an ordinary step type each owner. The inference rules of a nested step have no
case for a projection, so the types of a nested block have none.

`block_support` states the result for the formers and the constructors: each
type is in the universe bound of the block and refers only to entries of the
history. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Match
open Core Core.Admission Core.Families TermAdmission
open Core.Families.Nested (PublicBlock SourceGroup)
open Core.Families.Nested.PublicCheck
open K.History.Closure (Receives)
open K.History.Reuse (Presents)
open FamilySoundness.NestedPublicSourceCertificate (Lookup lookup_sources lookup_formerView)

/-! ### A nested step -/

/-- The constants of a public term with no projection outside the annotations of
its free variables. -/
private def Plain (Q : ConLeche.Name → Prop) : ConLeche.Expr → Prop
  | .const c _ => Q c
  | .proj _ _ _ => False
  | .app a b | .lam a b | .forallE a b => Plain Q a ∧ Plain Q b
  | .letE t v b => Plain Q t ∧ Plain Q v ∧ Plain Q b
  | .bvar _ | .fvar _ _ | .sort _ | .lit _ => True

private theorem plain_before {Q : ConLeche.Name → Prop} {x b : ConLeche.Expr} {k : Nat}
    (h : Plain Q (b.instantiate1 x k)) : Plain Q b := by
  induction b generalizing k <;> simp_all [ConLeche.Expr.instantiate1, Plain] <;> grind

/-- An inferred term names only constants of the view, and it has no projection. -/
private theorem plain_of_infer {source : Environment} {stage : Context} {ps : List ConLeche.Name}
    {view : ConLeche.Env} {d : Nat} {e ty : ConLeche.Expr} (h : InferAt source stage ps view d e ty) :
    Plain (fun c => (view.find? c).isSome = true) e := by
  induction h with
  | const _ c us ci stored _ => simp [Plain, stored]
  | app _ _ _ _ _ _ _ _ _ _ _ first second => exact ⟨first, second⟩
  | pi _ _ _ _ _ _ _ _ _ _ _ first second => exact ⟨first, plain_before second⟩
  | lam _ _ _ _ _ _ _ _ _ first second => exact ⟨first, plain_before second⟩
  | letE _ _ _ _ _ _ _ _ _ _ _ _ _ first second third => exact ⟨first, second, plain_before third⟩
  | _ => trivial

private theorem references_of_plain {Q : ConLeche.Name → Prop} {P : Nat → Prop}
    (sub : ∀ i, Q (indexNames.constant i) → P i) (ps : List ConLeche.Name) {e : Expr}
    (closed : e.fvb = 0) (h : Plain Q (encode ps e)) : References P e := by
  induction e <;>
    simp_all [encode, CoreSoundness.term, Plain, References, Expr.fvb, CoreSoundness.declarationNames]

private theorem inferred_references {S : Nat → Prop} {source : Environment} {bundle : StageBundle}
    {ps : List ConLeche.Name} {d : Nat} {e : Expr} {ty : ConLeche.Expr}
    (typed : bundle.infer source d (encode ps e) ty) (view : Lookup bundle.stage bundle.view)
    (sub : ∀ i, HasType bundle.stage i → S i) (closed : e.fvb = 0) : References S e :=
  references_of_plain (Q := fun c => (bundle.view.find? c).isSome = true)
    (fun i hit => by
      obtain ⟨ci, found⟩ := Option.isSome_iff_exists.mp hit
      exact sub i (view i ci found)) ps closed (plain_of_infer typed)

/-! ### Both kinds of steps -/

theorem former_entry {B : Core.Families.Block} {m : Member} {i : Nat} (hit : B.members[i]? = some m) :
    (⟨m.former, .former i, B.numUniverses⟩ : Entry) ∈ B.formers :=
  List.mem_map.mpr ⟨(m, i), List.mk_mem_zipIdx_iff_getElem?.mpr hit, rfl⟩

theorem ctor_entry {B : Core.Families.Block} {m : Member} {c : Constructor} {i j : Nat}
    (hit : B.members[i]? = some m) (at_ : m.ctors[j]? = some c) :
    (⟨c.toConstant, .ctor i j, B.numUniverses⟩ : Entry) ∈ B.constructors :=
  List.mem_flatMap.mpr ⟨(m, i), List.mk_mem_zipIdx_iff_getElem?.mpr hit,
    List.mem_map.mpr ⟨(c, j), List.mk_mem_zipIdx_iff_getElem?.mpr at_, rfl⟩⟩

/-- The types of the formers and the constructors are in the universe bound of
the block, and their references are in `S`. -/
structure Support (S : Nat → Prop) (B : Core.Families.Block) : Prop where
  former : ∀ m ∈ B.members, exprLpb m.former.type ≤ B.numUniverses ∧ References S m.former.type
  ctor : ∀ m ∈ B.members, ∀ c ∈ m.ctors, exprLpb c.type ≤ B.numUniverses ∧ References S c.type

theorem Support.mono {S S' : Nat → Prop} {B : Core.Families.Block} (sub : ∀ i, S i → S' i) (h : Support S B) :
    Support S' B :=
  ⟨fun m mem => (h.former m mem).imp_right (references_mono sub),
    fun m mem c hc => (h.ctor m mem c hc).imp_right (references_mono sub)⟩

variable {roles : Roles} {ann : Nat → Option Nat} {before after : Context} {S : Nat → Prop}

theorem nested_support {groups : List SourceGroup} {p : PublicBlock} {src : Sources before groups}
    {w : RelaxedWitness} (cert : RelaxedCertificate roles ann groups before p src w after)
    (h : Receives S before p.original) : Support S p.original where
  former := by
    intro m mem
    obtain ⟨i, hit⟩ := List.mem_iff_getElem?.mp mem
    have bound := cert.bounds.1 _ (List.mem_append_left _ (former_entry hit))
    obtain ⟨u, typed⟩ := cert.formersTyped _ (List.mem_map_of_mem mem)
    exact ⟨bound.2.2, inferred_references typed (lookup_sources src) h.prior bound.2.1⟩
  ctor := by
    intro m mem c hc
    obtain ⟨i, hit⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hc
    have bound := cert.bounds.1 _ (List.mem_append_right _ (ctor_entry hit hj))
    obtain ⟨u, typed⟩ := (cert.ctors _ (List.mem_map_of_mem mem) _ (List.mem_map_of_mem hc)).typed
    refine ⟨bound.2.2, inferred_references typed (lookup_formerView roles src p) ?_ bound.2.1⟩
    rintro i ⟨u, t, q, old | ⟨e, he, rfl, _, _⟩⟩
    · exact h.prior i ⟨u, t, q, old⟩
    · exact h.entries e (List.mem_append_left _ (List.mem_append_left _ he))

section Ordinary
variable {B : Core.Families.Block} (h : Receives S before B)
include h

private theorem former_references {m : Member}
    (formed : ∃ u, HasSort (withColumns before B roles) m.former.type u)
    (closed : m.former.type.fvb = 0) : References S m.former.type := by
  obtain ⟨_, _, check, _⟩ := formed
  exact closedCheckReferences (Γ := withColumns before B roles) h.prior check closed

private theorem ctor_references {t : Expr}
    (formed : ∃ u, HasSort (withTypes (withColumns before B roles) B roles B.formers) t u)
    (closed : t.fvb = 0) : References S t := by
  obtain ⟨_, _, check, _⟩ := formed
  exact closedCheckReferences
    (h.stage fun e mem => List.mem_append_left _ (List.mem_append_left _ mem)) check closed

private theorem direct_references {ΓR : Context} {m : Member} {l : Level} {j : Nat} {c : Constructor}
    {minor : Expr} (step : DirectConstructor ann (withColumns before B roles) ΓR B m l j c minor)
    (mem : m ∈ B.members) : References S c.type := by
  obtain ⟨_, read, _, _⟩ := step.shape
  cases read with
  | nullary _ shape => exact shape ▸ h.former mem
  | field domain shifted _ shape closed _ formed =>
    obtain ⟨_, ⟨_, check, _⟩, _⟩ := formed
    exact shape ▸ ⟨closedCheckReferences (Γ := withColumns before B roles) h.prior check closed.1,
      h.former mem⟩

theorem family_support (step : FamilyStep roles ann before B after) : Support S B := by
  have bounds : ∀ e ∈ B.entries, Families.Closed e.universes e.constant.type := by
    cases step <;> assumption
  have formerBound {m : Member} (mem : m ∈ B.members) :
      exprLpb m.former.type ≤ B.numUniverses := by
    obtain ⟨i, hit⟩ := List.mem_iff_getElem?.mp mem
    exact (bounds _ (List.mem_append_left _ (List.mem_append_left _ (former_entry hit)))).2.2
  have ctorBound {m : Member} {c : Constructor} (mem : m ∈ B.members) (hc : c ∈ m.ctors) :
      exprLpb c.type ≤ B.numUniverses := by
    obtain ⟨i, hit⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hc
    exact (bounds _ (List.mem_append_left _ (List.mem_append_right _ (ctor_entry hit hj)))).2.2
  have formerClosed {m : Member} (mem : m ∈ B.members) := K.History.Closure.formerClosed bounds mem
  have ctorClosed {m : Member} {c : Constructor} (mem : m ∈ B.members) (hc : c ∈ m.ctors) :=
    K.History.Closure.ctorClosed bounds mem hc
  suffices refs : ∀ m ∈ B.members, References S m.former.type ∧ ∀ c ∈ m.ctors, References S c.type from
    ⟨fun m mem => ⟨formerBound mem, (refs m mem).1⟩,
      fun m mem c hc => ⟨ctorBound mem hc, (refs m mem).2 c hc⟩⟩
  have only {m : Member} (single : B.members = [m])
      (one : m ∈ B.members → References S m.former.type ∧ ∀ c ∈ m.ctors, References S c.type) :
      ∀ m ∈ B.members, References S m.former.type ∧ ∀ c ∈ m.ctors, References S c.type := by
    have mem := one (single ▸ List.mem_singleton_self m)
    rw [single]
    intro x hx
    exact List.mem_singleton.mp hx ▸ mem
  cases step with
  | nonrecursive m family =>
    refine only family.single fun mem => ⟨former_references h family.formed (formerClosed mem), ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, minorCount, flagCount, rows, _⟩ := family.shape
    intro c hc
    obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp hc
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    exact ctor_references h (rows j c _ _ at_ (List.getElem?_eq_getElem (by omega))
      (List.getElem?_eq_getElem (by omega))).formed (ctorClosed mem hc)
  | recursive m family =>
    refine only family.single fun mem => ⟨former_references h family.formed (formerClosed mem), ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, minorCount, flagCount, recCount, _, rows, _⟩ :=
      family.shape
    intro c hc
    obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp hc
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    exact ctor_references h (rows j c _ _ _ at_ (List.getElem?_eq_getElem (by omega))
      (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by omega))).formed (ctorClosed mem hc)
  | «mutual» L family =>
    intro m mem
    refine ⟨former_references h (family.formed m mem) (formerClosed mem), fun c hc => ?_⟩
    obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨j, atc⟩ := List.mem_iff_getElem?.mp hc
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    have ltc := (List.getElem?_eq_some_iff.mp atc).1
    have checked := family.members i m _ at_
      (List.getElem?_eq_getElem (by rw [family.memberCount]; exact lt))
    exact ctor_references h (checked.ctors j c _ atc
      (List.getElem?_eq_getElem (by rw [checked.ctorCount]; exact ltc))).formed (ctorClosed mem hc)
  | empty m family =>
    obtain ⟨_, sort⟩ := family.formerSort
    exact only family.single fun _ => ⟨sort ▸ trivial, by simp [family.noConstructors]⟩
  | direct m family =>
    obtain ⟨_, minorTypes, sort, _, shape, rows⟩ := family.shape
    refine only family.single fun mem => ⟨sort ▸ trivial, fun c hc => ?_⟩
    obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp hc
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    exact direct_references h (rows j c _ at_
      (List.getElem?_eq_getElem (by rw [shape.minorCount]; exact lt))) mem
  | directRecursive m family =>
    obtain ⟨_, minorTypes, flags, sort, _, shape, flagCount, _, rows⟩ := family.shape
    refine only family.single fun mem => ⟨sort ▸ trivial, fun c hc => ?_⟩
    obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp hc
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    have row := rows j c _ _ at_ (List.getElem?_eq_getElem (by rw [shape.minorCount]; exact lt))
      (List.getElem?_eq_getElem (by rw [flagCount]; exact lt))
    generalize flags[j]'_ = recursive at row
    cases row with
    | ordinary step => exact direct_references h step mem
    | recursive _ type => exact type ▸ ⟨h.former mem, h.former mem⟩

end Ordinary

/-- The formers and the constructors of a block of the history. For an ordinary
family, `p` has no auxiliary recursors. -/
theorem block_support {ds : List Declaration} {Γ : Context} {p : PublicBlock} {d : Declaration}
    (reaches : Admits ds Γ) (here : Presents p d) (mem : d ∈ ds) :
    Support (fun i => ∃ n, (i, n) ∈ historyEntries ds) p.original := by
  have grow {prior : List Declaration} {head : Declaration}
      (old : Support (fun i => ∃ n, (i, n) ∈ historyEntries prior) p.original) :
      Support (fun i => ∃ n, (i, n) ∈ historyEntries (head :: prior)) p.original :=
    old.mono fun _ ⟨n, hit⟩ => ⟨n, List.mem_append_right _ hit⟩
  have receives {prior : List Declaration} {before : Context} (previous : Admits prior before)
      (entries : ∀ e ∈ p.original.entries, (e.constant.index, e.constant.name) ∈ d.constants) :
      Receives (fun i => ∃ n, (i, n) ∈ historyEntries (d :: prior)) before p.original :=
    ⟨fun i typed => ((typeInHistory previous i).mp typed).imp fun _ => List.mem_append_right _,
      fun e he => ⟨_, List.mem_append_left _ (entries e he)⟩⟩
  induction reaches with
  | empty => contradiction
  | point _ _ _ ih | quotient _ _ _ ih =>
    exact grow (ih ((List.mem_cons.mp mem).resolve_left (by rintro rfl; cases here)))
  | family previous _ _ _ step ih =>
    rcases List.mem_cons.mp mem with rfl | old
    · cases here
      exact family_support (receives previous fun e he => List.mem_map.mpr ⟨e, he, rfl⟩) step
    · exact grow (ih old)
  | nested previous _ _ step ih =>
    rcases List.mem_cons.mp mem with rfl | old
    · cases here
      exact nested_support step (receives previous fun e he => List.mem_map.mpr
        ⟨e.constant, List.mem_append_left _ (List.mem_map_of_mem he), rfl⟩)
    · exact grow (ih old)

end VLean.EndToEnd.Match

#print axioms VLean.EndToEnd.Match.block_support
