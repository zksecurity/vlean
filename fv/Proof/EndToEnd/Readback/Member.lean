import Proof.EndToEnd.Readback.Address

/-! The first payload block in each member's interface is its name.
The rest depends on the type of declaration and the recursor rules. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open Swirl
open K.Expressions (blocks blocks_of_absorb)
open private build_bind_iff Preserves preserves_nameHash preserves_termHash preserves_mapM
  preserves_liftOption preserves_require preserves_forIn preserves_bind preserves_pure
  preserves_recRuleHash from Proof.EndToEnd.EncodingSchedule

private def HasFirst (name : Ref) (program : Build Ref) : Prop :=
  ∀ {s f : Schedule} {i : Ref} {log : J0.Log} {ds : Array Digest},
    ¬J0.Bad log → s.WellFormed → program.run s = some (i, f) → Logged log ds f →
    Logged log ds s ∧ (blocks log (digestAt ds i))[1]? = some (digestAt ds name)

private theorem hasFirst_bind {α : Type} {x : Build α} {next : α → Build Ref} {n : Ref}
    (first : Preserves x) (rest : ∀ a, HasFirst n (next a)) : HasFirst n (x >>= next) := by
  intro s f i log ds good wf run h
  obtain ⟨a, mid, step, tail⟩ := build_bind_iff.mp run
  obtain ⟨well, ext⟩ := first wf step
  obtain ⟨atMid, read⟩ := rest a good well tail h
  exact ⟨atMid.restrict wf ext, read⟩

private theorem hasFirst_failure {n : Ref} : HasFirst n failure := by
  intro s f i log ds good wf run
  cases run

private theorem hasFirst_object {tag : Nat} {xs : List Nat} {n : Ref} {rest : List Ref} :
    HasFirst n (object tag xs (n :: rest)) := by
  intro s f i log ds good _ built h
  obtain ⟨start, opened⟩ := h.object built
  exact ⟨start, by rw [blocks_of_absorb good opened]; rfl⟩

variable {log : J0.Log} {s f : Schedule} {ds : Array Digest} {i : Ref}
    {addresses : Addresses} {b : BlockShape} {m : Member}

private theorem HasFirst_apply {n : Ref} {prog : Build Ref} (step : HasFirst n prog)
    (good : ¬J0.Bad log) (wf : s.WellFormed)
    (built : prog.run s = some (i, f)) (h : Logged log ds f) :
    Logged log ds s ∧ (blocks log (digestAt ds i))[1]? = some (digestAt ds n) :=
  step good wf built h

theorem memberInfo_name (good : ¬J0.Bad log) (wf : s.WellFormed)
    (built : (memberInfo b addresses m).run s = some (i, f)) (h : Logged log ds f) :
    Logged log ds s ∧
      nameAt log ((blocks log (digestAt ds i))[1]?.getD []) = m.cv.name := by
  unfold memberInfo at built
  obtain ⟨n, mid, nameRun, tail⟩ := build_bind_iff.mp built
  have well := (preserves_nameHash _ wf nameRun).1
  suffices later : Logged log ds mid ∧ (blocks log (digestAt ds i))[1]? = some (digestAt ds n) by
    obtain ⟨before, read⟩ := read_name good nameRun later.1
    exact ⟨before, by rw [later.2, Option.getD_some, read.eq]⟩
  refine HasFirst_apply (n := n) ?_ good well tail h
  apply hasFirst_bind (preserves_termHash _ _)
  intro
  split
  all_goals
    repeat first
      | apply hasFirst_failure
      | apply hasFirst_object
      | apply hasFirst_bind (preserves_liftOption _); intro _
      | split
  · apply hasFirst_bind
    · apply preserves_forIn
      intro rule state
      apply preserves_bind (preserves_liftOption _)
      intro hit
      apply preserves_bind (preserves_liftOption _)
      rintro ⟨ctor, fields⟩
      exact preserves_bind (preserves_require _) fun _ => preserves_pure _
    · intro
      apply hasFirst_bind (preserves_mapM _ (fun _ _ => preserves_recRuleHash _ _ _))
      intro
      apply hasFirst_object
  · apply hasFirst_bind (preserves_mapM _ (fun _ _ => preserves_recRuleHash _ _ _))
    intro
    apply hasFirst_object

end VLean.EndToEnd.Encoder

namespace VLean.EndToEnd.Encoder
open Swirl
open J0.Encoding (unpack)
open K.Expressions (blocks blocks_of_absorb)
open private preimage limbs from Proof.EndToEnd.Encoder.Term
open private build_bind_iff Preserves preserves_mapM preserves_memberInfo preserves_bind
  preserves_object from Proof.EndToEnd.EncodingSchedule

def Member.stamp (m : Member) : J0.Digest :=
  ofNat m.role :: ofNat m.i :: ofNat m.j :: List.replicate 4 0

def Member.Fits (m : Member) : Prop := (m.stamp.take 3).map Fin.val = m.fields

variable {log : J0.Log} {s f : Schedule} {ds : Array Digest} {i : Ref}
    {addresses : Addresses} {b : BlockShape} {m : Member}

/-- The object of a member holds its coordinates after the given words. A public
address has the scope and the version there, and the other objects have nothing. -/
theorem stamped {tag : Nat} (words : List Nat) {refs : List Ref} (good : ¬J0.Bad log)
    (built : (object tag (words ++ m.fields) refs).run s = some (i, f)) (h : Logged log ds f) :
    Logged log ds s ∧ m.Fits ∧
      blocks log (digestAt ds i) =
        unpack (limbs (tag :: (words ++ m.fields))) :: refs.map (digestAt ds) := by
  obtain ⟨before, opened⟩ := h.object built
  refine ⟨before, ?_, ?_⟩
  · obtain ⟨_, _, step, _⟩ := build_bind_iff.mp built
    simp only [objectPreimage, preimage] at step
    obtain ⟨_, _, _, run⟩ := build_bind_iff.mp step
    obtain ⟨_, _, check, _⟩ := build_bind_iff.mp run
    have ok := (Bool.and_eq_true_iff.mp (built_require check).1).2
    have scalar : ∀ n ∈ m.fields, (ofNat n).val = n := by
      intro n hn
      have smallN : n < 2 ^ 30 :=
        of_decide_eq_true (List.all_eq_true.mp ok n (List.mem_append_right _ hn))
      exact Nat.mod_eq_of_lt (by omega : n < 2013265921)
    change [(ofNat m.role).val, (ofNat m.i).val, (ofNat m.j).val] = m.fields
    rw [scalar _ (by simp [Member.fields]), scalar _ (by simp [Member.fields]),
      scalar _ (by simp [Member.fields])]
    rfl
  · rw [blocks_of_absorb good opened]

/-- All interface items retain their source order. The tag is separate
from the three fields shared with the public member address. -/
structure Item (log : J0.Log) (m : Member) (item : J0.Digest) : Prop where
  fits : m.Fits
  fields : ((blocks log item).headD []).tail = m.stamp
  name : nameAt log ((blocks log ((blocks log item)[1]?.getD []))[1]?.getD []) = m.cv.name

theorem member_item (good : ¬J0.Bad log) (wf : s.WellFormed)
    (built : (memberInfo b addresses m >>= fun info => object 59 m.fields [info]).run s =
      some (i, f)) (h : Logged log ds f) :
    Item log m (digestAt ds i) := by
  obtain ⟨info, _, made, emitted⟩ := build_bind_iff.mp built
  obtain ⟨mid, fits, result⟩ := stamped [] good emitted h
  have named := (memberInfo_name good wf made mid).2
  exact ⟨fits, by rw [result]; rfl, by rw [result]; exact named⟩

theorem mapM_logged {α β γ : Type} {xs : List α} {ys : List β} {make : α → Build β}
    {view : β → γ} {P : α → γ → Prop} (wf : s.WellFormed)
    (preserve : ∀ x, Preserves (make x))
    (each : ∀ {x y t u}, t.WellFormed → (make x).run t = some (y, u) →
      Logged log ds u → P x (view y))
    (built : (xs.mapM make).run s = some (ys, f)) (h : Logged log ds f) :
    List.Forall₂ P xs (ys.map view) := by
  induction xs generalizing s ys with
  | nil =>
    have eq : (([] : List β), s) = (ys, f) := Option.some.inj built
    obtain ⟨rfl, _⟩ := Prod.mk.inj eq
    exact .nil
  | cons x xs ih =>
    rw [List.mapM_cons] at built
    obtain ⟨y, mid, step, rest⟩ := build_bind_iff.mp built
    obtain ⟨tail, last, more, done⟩ := build_bind_iff.mp rest
    have eq : (y :: tail, last) = (ys, f) := Option.some.inj done
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    have well := (preserve x wf step).1
    have ext := (preserves_mapM xs (fun x _ => preserve x) well more).2
    exact .cons (each wf step (h.restrict well ext)) (ih well more)

theorem Item.find {members : List Member} {items : List J0.Digest}
    (paired : List.Forall₂ (Item log) members items)
    (distinct : (members.map Member.fields).Nodup) (mem : m ∈ members)
    (fits : m.Fits) :
    ∃ item, items.find? (fun x => ((blocks log x).headD []).tail == m.stamp) = some item ∧
      Item log m item := by
  induction paired with
  | nil => contradiction
  | @cons n item ns items link tail ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨item, by simp only [List.find?_cons, link.fields, beq_self_eq_true], link⟩
    have ne : n.stamp ≠ m.stamp := by
      intro same
      apply fresh
      have eq := congrArg (fun s : J0.Digest => (s.take 3).map Fin.val) same
      have eq' : n.fields = m.fields := link.fits.symm.trans (eq.trans fits)
      exact List.mem_map.mpr ⟨m, rest, eq'.symm⟩
    simpa only [List.find?_cons, link.fields, beq_eq_false_iff_ne.mpr ne] using ih nodup rest

end VLean.EndToEnd.Encoder
