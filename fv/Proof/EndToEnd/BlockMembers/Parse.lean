import Proof.EndToEnd.Encoder
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open ConLeche
open private BlockShape.members rawRecursor piArity from Proof.EndToEnd.Encoder.Declaration

namespace BlockMembers

def typeRecords (records : List ConstantInfo) : List ConstantInfo :=
  records.filter fun | .indInfo .. => true | _ => false

def ctorRecords (records : List ConstantInfo) : List ConstantInfo :=
  records.filter fun | .ctorInfo .. => true | _ => false

def recRecords (records : List ConstantInfo) : List ConstantInfo :=
  records.filter fun | .recInfo .. => true | _ => false

def formers (types : List ConstantInfo) : List Member :=
  types.zipIdx.map fun (t, i) => ⟨0, i, 0, t⟩

def ctorsOf (ctors : List ConstantInfo) (name : Name) : List ConstantInfo :=
  ctors.filter fun
    | .ctorInfo _ _ _ parent => parent == name
    | _ => false

def ctorMembers (ctors : List ConstantInfo) (t : Member) : List Member :=
  (ctorsOf ctors t.cv.name).zipIdx.map fun (c, j) => ⟨1, t.i, j, c⟩

private def parseCtor (params : Nat) (cv : ConstantVal) (i : Nat)
    (entry : ConstantInfo × Nat) : Option Member := do
  let (c, j) := entry
  let .ctorInfo cc p f _ := c | none
  guard (cc.levelParams == cv.levelParams && p == params && p + f == piArity cc.type)
  return ⟨1, i, j, c⟩

private def parseCtors (ctors : List ConstantInfo) (first : ConstantInfo) (params : Nat)
    (t : Member) : Option (List Member) := do
  let .indInfo cv caps := t.record | none
  guard (caps = ({} : IndCaps) && cv.levelParams == first.toConstantVal.levelParams)
  (ctorsOf ctors cv.name).zipIdx.mapM (parseCtor params cv t.i)

def originalName (t : Member) : Name := t.cv.name.str "rec"
def extraName (first : ConstantInfo) (j : Nat) : Name :=
  first.name.str ("rec_" ++ toString (j + 1))

theorem guard_of_success {p : Prop} [Decidable p] {x : Unit}
    (h : (guard p : Option Unit) = some x) : p := by
  by_contra hn
  simp [guard, hn, failure] at h

theorem eq_map_of_mapM {α β γ : Type} {xs : List α} {ys : List β}
    {f : α → Option β} {g : β → γ} {k : α → γ}
    (run : xs.mapM f = some ys)
    (spec : ∀ a b, f a = some b → g b = k a) :
    ys.map g = xs.map k := by
  induction xs generalizing ys with
  | nil => simpa [pure] using congrArg (Option.map (List.map g)) run.symm
  | cons a xs ih =>
    rw [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨b, hb, run⟩ := run
    rw [Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨bs, ht, out⟩ := run
    cases out
    simp [spec a b hb, ih ht]

theorem mem_of_mapM {α β : Type} {xs : List α} {ys : List β}
    {f : α → Option β} (run : xs.mapM f = some ys) {y : β} (hy : y ∈ ys) :
    ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil => have eq : [] = ys := Option.some.inj run; subst ys; cases hy
  | cons a xs ih =>
    rw [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨b, hb, run⟩ := run
    rw [Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨bs, ht, out⟩ := run
    cases out
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨a, by simp, hb⟩
    · obtain ⟨x, hx, hr⟩ := ih ht hy
      exact ⟨x, by simp [hx], hr⟩

private theorem eq_of_mapM {α β : Type} {xs : List α} {ys : List β}
    {f : α → Option β} {k : α → β} (run : xs.mapM f = some ys)
    (spec : ∀ a b, f a = some b → b = k a) : ys = xs.map k := by
  simpa using eq_map_of_mapM (g := id) run spec

private theorem parseCtor_eq {params : Nat} {cv : ConstantVal} {i : Nat}
    (a : ConstantInfo × Nat) (m : Member)
    (h : parseCtor params cv i a = some m) : m = ⟨1, i, a.2, a.1⟩ := by
  obtain ⟨c, j⟩ := a
  cases c <;> simp [parseCtor, Option.bind_eq_some_iff, pure] at h
  exact h.2.symm

private theorem parseCtors_eq {ctors : List ConstantInfo} {first : ConstantInfo} {params : Nat}
    (t : Member) (ms : List Member) (h : parseCtors ctors first params t = some ms) :
    ms = ctorMembers ctors t := by
  obtain ⟨role, i, j, r⟩ := t
  cases r <;> simp [parseCtors, Option.bind_eq_some_iff] at h
  exact eq_of_mapM h.2 (parseCtor_eq · · ·)

theorem rawRecursor_spec {recs : List ConstantInfo} {i : Nat} {name : Name} {m : Member}
    (h : rawRecursor recs i name = some m) :
    m.record ∈ recs ∧ m.cv.name = name ∧ m.fields = [2, i, 0] := by
  unfold rawRecursor at h
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  cases r <;> simp [pure] at h
  subst m
  have hn := List.find?_some hr
  exact ⟨List.mem_of_find?_eq_some hr, beq_iff_eq.mp hn, rfl⟩

/-- The parts of a successful parse used to identify its members. -/
theorem inspect_eq {records : List ConstantInfo} {params : Nat} {b : BlockShape}
    (run : inspectBlock records params = some b) :
    let types := typeRecords records
    let ctors := ctorRecords records
    let recs := recRecords records
    (records.map ConstantInfo.name).Nodup ∧
    records.length = types.length + ctors.length + recs.length ∧
    types.length ≤ recs.length ∧
    b.formers = formers types ∧
    b.constructors = (formers types).map (ctorMembers ctors) ∧
    b.constructors.flatten.length = ctors.length ∧
    ∃ first originals extra,
      types.head? = some first ∧
      (formers types).mapM (fun t => rawRecursor recs t.i (originalName t)) = some originals ∧
      (List.range (recs.length - types.length)).mapM
        (fun j => rawRecursor recs (types.length + j) (extraName first j)) = some extra ∧
      b.recursors = originals ++ extra := by
  unfold inspectBlock at run
  obtain ⟨first, hfirst, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, hnames, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, hsize, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, hle, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨cs, hctors, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, hcount, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨originals, ho, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨extra, he, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, _, out⟩ := Option.bind_eq_some_iff.mp run
  change some _ = some b at out
  cases out
  change (formers (typeRecords records)).mapM (parseCtors (ctorRecords records) first params) =
    some cs at hctors
  exact ⟨of_decide_eq_true (guard_of_success hnames), beq_iff_eq.mp (guard_of_success hsize),
    guard_of_success hle, rfl, eq_of_mapM hctors parseCtors_eq,
    beq_iff_eq.mp (guard_of_success hcount), first, originals, extra, hfirst, ho, he, rfl⟩

end BlockMembers
end VLean.EndToEnd.Encoder
