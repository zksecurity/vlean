import Proof.EndToEnd.Selection.Pins.Declaration
import Proof.EndToEnd.Selection.Pins.Rename
import Proof.EndToEnd.Selection.Pins.Inspect

/-! Similar blocks have equal member addresses.

A submitted family can use other names for the level parameters than its pin.
The codes write a parameter as its position, so the two blocks have the same
code when the code of the pin is good. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder.Pin
open ConLeche
open private BlockShape.members BlockShape.numIndices from Proof.EndToEnd.Encoder.Declaration

section Lists
variable {α β γ : Type} {R : α → β → Prop} {xs : List α} {ys : List β}

private theorem map_eq {f : α → γ} {g : β → γ} (h : List.Forall₂ R xs ys)
    (same : ∀ x y, R x y → f x = g y) : xs.map f = ys.map g := by
  induction h with
  | nil => rfl
  | cons here _ ih => simp only [List.map_cons, same _ _ here, ih]

/-- Lists of codes agree when the codes agree at each good position. -/
private theorem map_eq_of_good {f : α → Code} {g : β → Code} (h : List.Forall₂ R xs ys)
    (same : ∀ x y, R x y → (g y).good = true → f x = g y)
    (ok : (ys.map g).all Code.good = true) : xs.map f = ys.map g := by
  induction h with
  | nil => rfl
  | cons here _ ih =>
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at ok
    rw [List.map_cons, List.map_cons, same _ _ here ok.1, ih ok.2]

private theorem flatMap_eq_of_good {f : α → List Code} {g : β → List Code}
    (h : List.Forall₂ R xs ys)
    (same : ∀ x y, R x y → (g y).all Code.good = true → f x = g y)
    (ok : (ys.flatMap g).all Code.good = true) : xs.flatMap f = ys.flatMap g := by
  induction h with
  | nil => rfl
  | cons here _ ih =>
    simp only [List.flatMap_cons, List.all_append, Bool.and_eq_true] at ok
    rw [List.flatMap_cons, List.flatMap_cons, same _ _ here ok.1, ih ok.2]

private theorem forall₂_zip {α' β' : Type} {S : α' → β' → Prop} (h : List.Forall₂ R xs ys)
    {xs' : List α'} {ys' : List β'} (h' : List.Forall₂ S xs' ys') :
    List.Forall₂ (fun p q => R p.1 q.1 ∧ S p.2 q.2) (xs.zip xs') (ys.zip ys') := by
  induction h generalizing xs' ys' with
  | nil => exact .nil
  | cons here _ ih =>
    cases h' with
    | nil => exact .nil
    | cons here' rest => exact .cons ⟨here, here'⟩ (ih rest)

private theorem getElem?_eq {f : α → γ} {g : β → γ} (h : List.Forall₂ R xs ys)
    (same : ∀ x y, R x y → f x = g y) (i : Nat) : xs[i]?.map f = ys[i]?.map g := by
  rw [← List.getElem?_map, ← List.getElem?_map, map_eq h same]

end Lists

variable {a b : BlockShape} {m m' : Member}

/-! ## Members -/

theorem MemberMatch.fields (h : MemberMatch m m') : m.fields = m'.fields := by
  simp only [Member.fields, h.1, h.2.1, h.2.2.1]

theorem copy_nodup {c p : ConstantInfo} (h : pinCopyOk c p = true) :
    c.toConstantVal.levelParams.Nodup :=
  nodup_of_nameNodup (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

/-- The type of a copy has the code of the type of its pin. -/
theorem MemberMatch.type_eq (h : MemberMatch m m') {local_ : Local} {self : SelfTypes}
    (ok : (type local_ self m'.cv).good = true) :
    type local_ self m.cv = type local_ self m'.cv :=
  (congrArg (type local_ self) (copy_cv h.2.2.2)).trans
    (type_atLps (copy_nodup h.2.2.2) h.arity ok)

/-! ## Blocks -/

/-- Similar blocks list matching members in the same order. -/
theorem Similar.members (sim : Similar a b) :
    List.Forall₂ MemberMatch (BlockShape.members a) (BlockShape.members b) :=
  List.rel_append (List.rel_append sim.formers (List.rel_flatten sim.constructors)) sim.recursors

theorem Similar.arity_eq (sim : Similar a b) : arity a = arity b := by
  have heads := getElem?_eq sim.formers (fun _ _ h => h.arity) 0
  unfold arity
  rw [List.head?_eq_getElem?, List.head?_eq_getElem?]
  exact congrArg (Option.getD · 0) heads

theorem Similar.selfTypes_eq (sim : Similar a b) : selfTypes a = selfTypes b := by
  unfold selfTypes
  rw [sim.arity_eq]
  exact map_eq sim.formers fun _ _ h => by rw [h.name, h.2.1]

theorem Similar.relative_eq (sim : Similar a b) : relative a = relative b :=
  map_eq sim.members fun _ _ h => by rw [h.name, h.fields]

theorem Similar.numIndices_eq (sim : Similar a b) (i : Nat) :
    BlockShape.numIndices a i = BlockShape.numIndices b i := by
  let count : ConstantInfo → Option Nat
    | .recInfo _ major pre _ _ => some (major - pre)
    | _ => none
  have unfolds (s : BlockShape) :
      BlockShape.numIndices s i = (s.recursors[i]?.map fun r => count r.record).join := by
    unfold BlockShape.numIndices
    cases s.recursors[i]? with
    | none => rfl
    | some r => obtain ⟨_, _, _, r⟩ := r; cases r <;> rfl
  rw [unfolds, unfolds, getElem?_eq sim.recursors fun _ _ h =>
    copy_invariant count (fun _ _ _ _ => rfl) (fun r _ => by cases r <;> rfl) h.2.2.2]

theorem Similar.constructorCount_eq (sim : Similar a b) (i : Nat) :
    (a.constructors[i]?.getD []).length = (b.constructors[i]?.getD []).length := by
  have counts := getElem?_eq sim.constructors (fun _ _ h => h.length_eq) i
  cases ha : a.constructors[i]? <;> cases hb : b.constructors[i]? <;> simp_all

/-! ## The structural description -/

theorem spec_eq {self : SelfTypes} {cs cs' : List Member} (h : MemberMatch m m')
    (ctors : List.Forall₂ MemberMatch cs cs') (ok : (spec self m' cs').good = true) :
    spec self m cs = spec self m' cs' := by
  unfold spec at ok ⊢
  simp only [obj_good, List.all_append, List.all_cons, List.all_nil, Bool.and_eq_true] at ok
  rw [ctors.length_eq, h.name, h.type_eq ok.1.2.1,
    flatMap_eq_of_good ctors (fun c c' h ok => ?_) ok.2]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true] at ok
  rw [h.name, h.type_eq ok.2.1]

theorem Similar.structural_eq (sim : Similar a b) (ok : (structural b).good = true) :
    structural a = structural b := by
  have pairs := forall₂_zip sim.formers sim.constructors
  have specs := map_eq_of_good (f := fun p => spec (selfTypes b) p.1 p.2)
    (g := fun p => spec (selfTypes b) p.1 p.2) pairs (fun _ _ h ok => spec_eq h.1 h.2 ok)
    (by simpa only [structural, obj_good] using ok)
  simp only [structural, sim.selfTypes_eq, sim.arity_eq, sim.params, specs]

/-! ## The interface -/

theorem info_eq (sim : Similar a b) (h : MemberMatch m m') (ok : (info b m').good = true) :
    info a m = info b m' := by
  have type_ : (type (relative b) [] m'.cv).good = true := by
    unfold info at ok
    dsimp only at ok
    split at ok <;> simp_all [Code.good]
  have type_eq := h.type_eq type_
  have nodup := copy_nodup h.2.2.2
  have name := h.name
  have arity := h.arity
  have index := h.2.1
  have cases_ := copy_cases h.2.2.2
  obtain ⟨_, i, _, c⟩ := m
  obtain ⟨_, i', _, p⟩ := m'
  cases index
  simp only [Member.cv] at type_eq name arity nodup ok cases_
  simp only [info, Member.cv, sim.relative_eq, type_eq, name, arity, sim.params, sim.minors,
    sim.isRec, sim.numIndices_eq, sim.constructorCount_eq, sim.recursors.length_eq] at ok ⊢
  rcases cases_ with ⟨_, _, _, _, rfl, rfl, _⟩ | eq
  · rfl
  · cases p with
    | recInfo cv major pre k rules =>
      generalize c.toConstantVal.levelParams = ps at *
      subst eq
      simp only [ConstantInfo.atLps, List.length_map, List.map_map, obj_good, List.all_append,
        Bool.and_eq_true] at ok ⊢
      congr 2
      refine List.map_congr_left fun r mem => ?_
      have good : (rule (relative b) cv.levelParams r).good = true :=
        List.all_eq_true.mp ok.2 _ (List.mem_map_of_mem mem)
      simp only [rule, obj_good, List.all_cons, List.all_nil, Bool.and_eq_true] at good
      simp only [Function.comp, rule]
      rw [expr_atLps nodup arity good.2.1]
    | _ => rw [eq]; rfl

theorem Similar.interface_eq (sim : Similar a b) (ok : (interface b).good = true) :
    interface a = interface b := by
  unfold interface at ok ⊢
  rw [obj_good] at ok
  rw [sim.members.length_eq, map_eq_of_good sim.members (fun m m' h ok => ?_) ok]
  simp only [obj_good, List.all_cons, List.all_nil, Bool.and_true] at ok
  rw [h.fields, info_eq sim h ok]

/-! ## Addresses -/

theorem Similar.bound_eq (sim : Similar a b) (ok : (bound b).good = true) : bound a = bound b := by
  simp only [bound, obj_good, List.all_cons, List.all_nil, Bool.and_eq_true] at ok
  simp only [bound, sim.structural_eq ok.1, sim.interface_eq ok.2.1]

/-- A member of a block has the address of the matching member of a similar block. -/
theorem Similar.member_eq (sim : Similar a b) (same : MemberMatch m m')
    (ok : (member b m').good = true) : member a m = member b m' := by
  simp only [member, obj_good, List.all_cons, List.all_nil, Bool.and_true] at ok
  rw [member, member, same.fields, sim.bound_eq ok]

end VLean.EndToEnd.Encoder.Pin

#print axioms VLean.EndToEnd.Encoder.Pin.Similar.members
#print axioms VLean.EndToEnd.Encoder.Pin.Similar.member_eq
