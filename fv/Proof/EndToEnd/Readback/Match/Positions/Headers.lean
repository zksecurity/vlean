import Proof.EndToEnd.Readback.Match.Positions

/-! The counts of an encoded block, from the runs of `memberInfo`.

`BlockReading` keeps the run that made each interface. The last object of
this run is the header with the counts, so `Counted` is not an assumption
about the submitted records. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open Swirl
open ConLeche (ConstantInfo)
open BlockMembers
open private build_bind_iff from Proof.EndToEnd.EncodingSchedule
open private BlockShape.members rawRecursor recRuleHash from Proof.EndToEnd.Encoder.Declaration
variable {log : J0.Log} {ds : Array Digest} {b : BlockShape} {scope : Addresses} {r : MemberRow}

private theorem length_of_mapM {α β : Type} {xs : List α} {ys : List β} {make : α → Build β}
    {s f : Schedule} (built : (xs.mapM make).run s = some (ys, f)) : ys.length = xs.length := by
  induction xs generalizing s ys with
  | nil =>
    have eq : (([] : List β), s) = (ys, f) := Option.some.inj built
    obtain ⟨rfl, _⟩ := Prod.mk.inj eq
    rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at built
    obtain ⟨y, _, _, rest⟩ := build_bind_iff.mp built
    obtain ⟨tail, last, more, done⟩ := build_bind_iff.mp rest
    have eq : (y :: tail, last) = (ys, f) := Option.some.inj done
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    rw [List.length_cons, List.length_cons, ih more]

private theorem former_count {s f : Schedule} (run : InfoRun log ds b scope r.member r.info s f)
    (rec_ : ∃ cv caps, r.member.record = .indInfo cv caps) : FormerCount log ds b r := by
  obtain ⟨cv, caps, eq⟩ := rec_
  have built := run.run
  unfold memberInfo at built
  obtain ⟨n, _, _, built⟩ := build_bind_iff.mp built
  obtain ⟨t, _, _, built⟩ := build_bind_iff.mp built
  simp only [eq] at built
  obtain ⟨idx, _, _, built⟩ := build_bind_iff.mp built
  obtain ⟨cs, _, group, built⟩ := build_bind_iff.mp built
  have found := (built_option group).1
  have small := object_small built
  refine ⟨_, _, _, _, _, _, (run.after.object built).2, ?_⟩
  intro cs' other
  cases found.symm.trans other
  exact small _ (by simp)

private theorem recursor_count {s f : Schedule} (run : InfoRun log ds b scope r.member r.info s f)
    (rec_ : ∃ cv major pre k rules, r.member.record = .recInfo cv major pre k rules) :
    RecursorCount log ds b r := by
  obtain ⟨cv, major, pre, k, rules, eq⟩ := rec_
  have size : r.member.ruleCount = rules.length := by unfold Member.ruleCount; rw [eq]
  have built := run.run
  unfold memberInfo at built
  obtain ⟨n, _, _, built⟩ := build_bind_iff.mp built
  obtain ⟨t, _, _, built⟩ := build_bind_iff.mp built
  simp only [eq] at built
  have last : ∀ {s : Schedule}, (do
      let rhs ← rules.mapM (recRuleHash ⟨scope, []⟩ r.member.cv.levelParams)
      object 70 [r.member.cv.levelParams.length, b.params, major - pre, b.recursors.length, b.minors,
        k.toNat, rules.length] ([n, t] ++ rhs) : Build Ref).run s = some (r.info, f) →
      RecursorCount log ds b r := by
    intro s built
    obtain ⟨rhs, _, made, built⟩ := build_bind_iff.mp built
    have small := object_small built
    exact ⟨_, _, _, _, _, _, _, _, _, rhs.map (digestAt ds), (run.after.object built).2,
      small _ (by simp), small _ (by simp), by rw [List.length_map, length_of_mapM made, size]⟩
  split at built
  · obtain ⟨_, _, _, built⟩ := build_bind_iff.mp built
    exact last built
  · exact last built

/-- The interfaces of an encoded block have the counts of the inspected block. -/
theorem BlockReading.counted {records : List ConstantInfo} {params : Nat} {addresses table : Addresses}
    {rows : List MemberRow} {specs : List Ref} {sr ir block : Ref}
    (inspected : inspectBlock records params = some b)
    (h : BlockReading log ds addresses b table rows specs sr ir block) : Counted log ds b rows := by
  obtain ⟨_, _, _, hf, _, _, first, originals, extra, _, ho, he, hr⟩ := inspect_eq inspected
  constructor
  · intro r mem role
    obtain ⟨_, _, run⟩ := (h.opened r mem).info
    refine former_count run ?_
    cases h.numbered.holds (h.members ▸ List.mem_map_of_mem mem) with
    | former _ _ found =>
      have among := List.mem_map_of_mem (f := Member.record) (List.mem_of_getElem? found)
      rw [hf, map_former_record] at among
      have kind := (List.mem_filter.mp among).2
      cases eq : r.member.record <;> simp [eq] at kind ⊢
    | ctor other => omega
    | recursor other => omega
  · intro r mem role
    obtain ⟨_, _, run⟩ := (h.opened r mem).info
    refine recursor_count run ?_
    cases h.numbered.holds (h.members ▸ List.mem_map_of_mem mem) with
    | former other => omega
    | ctor other => omega
    | recursor _ _ found =>
      have among := List.mem_of_getElem? found
      rw [hr] at among
      have kind : r.member.record ∈ recRecords records := by
        rcases List.mem_append.mp among with among | among
        · obtain ⟨_, _, step⟩ := mem_of_mapM ho among
          exact (rawRecursor_spec step).1
        · obtain ⟨_, _, step⟩ := mem_of_mapM he among
          exact (rawRecursor_spec step).1
      have kind := (List.mem_filter.mp kind).2
      cases eq : r.member.record <;> simp [eq] at kind ⊢

end VLean.EndToEnd.Encoder

#print axioms VLean.EndToEnd.Encoder.BlockReading.counted
