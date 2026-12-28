import Proof.EndToEnd.Selection.Pins.Code
import Proof.EndToEnd.Selection.Pins.Inspect.Record
import Proof.EndToEnd.Readback.Match.Positions.Counts

/-! The inspection of a submitted family that matches a pin.

The match compares the order of the formers and constructors only. It finds a
recursor by its name, and the submitted recursors can stand anywhere in the
family. The parser also selects the recursors by their names, so the two
inspected blocks have the same members at the same positions. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder.Pin
open ConLeche
open BlockMembers
open private rawRecursor recursiveDomain from Proof.EndToEnd.Encoder.Declaration

/-- Two members at the same position, of which the first copies the second. -/
def MemberMatch (m m' : Member) : Prop :=
  m.role = m'.role ∧ m.i = m'.i ∧ m.j = m'.j ∧ pinCopyOk m.record m'.record = true

theorem MemberMatch.name {m m' : Member} (h : MemberMatch m m') : m.cv.name = m'.cv.name :=
  copy_name h.2.2.2

theorem MemberMatch.arity {m m' : Member} (h : MemberMatch m m') :
    m.cv.levelParams.length = m'.cv.levelParams.length :=
  copy_arity h.2.2.2

/-- Two inspected blocks with matching members at all positions. -/
structure Similar (a b : BlockShape) : Prop where
  params : a.params = b.params
  minors : a.minors = b.minors
  isRec : a.isRec = b.isRec
  formers : List.Forall₂ MemberMatch a.formers b.formers
  constructors : List.Forall₂ (List.Forall₂ MemberMatch) a.constructors b.constructors
  recursors : List.Forall₂ MemberMatch a.recursors b.recursors

section Lists
variable {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}

private theorem forall₂_of_map {f : α → γ} {g : β → γ} :
    ∀ {xs : List α} {ys : List β}, xs.map f = ys.map g →
      (∀ x ∈ xs, ∀ y ∈ ys, f x = g y → R x y) → List.Forall₂ R xs ys
  | [], [], _, _ => .nil
  | [], _ :: _, eq, _ => nomatch eq
  | _ :: _, [], eq, _ => nomatch eq
  | x :: xs, y :: ys, eq, h => by
    obtain ⟨here, rest⟩ := List.cons.inj eq
    exact .cons (h x (by simp) y (by simp) here) (forall₂_of_map rest fun x hx y hy =>
      h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))

private theorem forall₂_filter {p : α → Bool} {q : β → Bool} (same : ∀ x y, R x y → p x = q y)
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) :
    List.Forall₂ R (xs.filter p) (ys.filter q) := by
  induction h with
  | nil => exact .nil
  | cons here _ ih =>
    simp only [List.filter_cons, same _ _ here]
    split
    · exact .cons here ih
    · exact ih

private theorem forall₂_map {f : α → γ} {g : β → δ} (step : ∀ x y, R x y → S (f x) (g y))
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) :
    List.Forall₂ S (xs.map f) (ys.map g) := by
  induction h with
  | nil => exact .nil
  | cons here _ ih => exact .cons (step _ _ here) ih

private theorem forall₂_zipIdx {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) (n : Nat) :
    List.Forall₂ (fun x y => R x.1 y.1 ∧ x.2 = y.2) (xs.zipIdx n) (ys.zipIdx n) := by
  induction h generalizing n with
  | nil => exact .nil
  | cons here _ ih => exact .cons ⟨here, rfl⟩ (ih _)

private theorem forall₂_mapM {f : α → Option γ} {g : β → Option δ}
    (step : ∀ x y a b, R x y → f x = some a → g y = some b → S a b)
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) :
    ∀ {as : List γ} {bs : List δ}, xs.mapM f = some as → ys.mapM g = some bs →
      List.Forall₂ S as bs := by
  induction h with
  | nil =>
    intro as bs ha hb
    cases (Option.some.inj ha : [] = as)
    cases (Option.some.inj hb : [] = bs)
    exact .nil
  | cons here _ ih =>
    intro as bs ha hb
    rw [List.mapM_cons] at ha hb
    obtain ⟨a, fa, ha⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨as, ra, ha⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨b, fb, hb⟩ := Option.bind_eq_some_iff.mp hb
    obtain ⟨bs, rb, hb⟩ := Option.bind_eq_some_iff.mp hb
    cases ha
    cases hb
    exact .cons (step _ _ _ _ here fa fb) (ih ra rb)

private theorem forall₂_any {p : α → Bool} {q : β → Bool} (same : ∀ x y, R x y → p x = q y)
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) : xs.any p = ys.any q := by
  induction h with
  | nil => rfl
  | cons here _ ih => simp only [List.any_cons, same _ _ here, ih]

private theorem forall₂_map_eq {f : α → γ} {g : β → γ} (same : ∀ x y, R x y → f x = g y)
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) : xs.map f = ys.map g := by
  induction h with
  | nil => rfl
  | cons here _ ih => simp only [List.map_cons, same _ _ here, ih]

end Lists

/-- The counts of the block and its use of the family in the fields. -/
private theorem inspect_flags {records : List ConstantInfo} {params : Nat} {b : BlockShape}
    (run : inspectBlock records params = some b) :
    b.params = params ∧
      b.isRec = (decide (b.formers.length < b.recursors.length) ||
        (ctorRecords records).any fun c =>
          recursiveDomain ((typeRecords records).map ConstantInfo.name) c.toConstantVal.type) := by
  unfold inspectBlock at run
  obtain ⟨first, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨originals, ho, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨extra, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, _, out⟩ := Option.bind_eq_some_iff.mp run
  change some _ = some b at out
  cases out
  have count := congrArg List.length
    (eq_map_of_mapM (g := fun _ => ()) (k := fun _ => ()) ho fun _ _ _ => rfl)
  simp only [List.length_map] at count
  refine ⟨rfl, congrArg₂ or ?_ rfl⟩
  rw [List.length_append, count]
  cases extra <;> simp

section Match
variable {actual expected : List ConstantInfo}

/-- The records of the family that are not recursors, by the test of the match. -/
private def others (records : List ConstantInfo) : List ConstantInfo :=
  records.filter fun c => !(match c with | .recInfo .. => true | _ => false)

private theorem typeRecords_others (records : List ConstantInfo) :
    typeRecords (others records) = typeRecords records := by
  unfold typeRecords others
  rw [List.filter_filter]
  congr 1
  funext c
  cases c <;> rfl

private theorem ctorRecords_others (records : List ConstantInfo) :
    ctorRecords (others records) = ctorRecords records := by
  unfold ctorRecords others
  rw [List.filter_filter]
  congr 1
  funext c
  cases c <;> rfl

/-- In a matched family, a record copies the pin of the same name. -/
private theorem copies (matches_ : matchesFamily actual expected = true)
    (nodup : (actual.map ConstantInfo.name).Nodup) :
    ∀ c ∈ actual, ∀ p ∈ expected, c.name = p.name → pinCopyOk c p = true := by
  intro c hc p hp same
  obtain ⟨c', found, copy⟩ := (Option.any_eq_true _ _).mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp matches_).2 p hp)
  have name : c'.name = p.name := by simpa using List.find?_some found
  cases List.inj_on_of_nodup_map nodup hc (List.mem_of_find?_eq_some found) (same.trans name.symm)
  exact copy

private theorem others_match (matches_ : matchesFamily actual expected = true)
    (nodup : (actual.map ConstantInfo.name).Nodup) :
    List.Forall₂ (fun c p => pinCopyOk c p = true) (others actual) (others expected) := by
  have names : (others actual).map ConstantInfo.name = (others expected).map ConstantInfo.name :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp matches_).1).2
  exact forall₂_of_map names fun c hc p hp =>
    copies matches_ nodup c (List.mem_of_mem_filter hc) p (List.mem_of_mem_filter hp)

private theorem types_match (matches_ : matchesFamily actual expected = true)
    (nodup : (actual.map ConstantInfo.name).Nodup) :
    List.Forall₂ (fun c p => pinCopyOk c p = true) (typeRecords actual) (typeRecords expected) := by
  rw [← typeRecords_others actual, ← typeRecords_others expected]
  refine forall₂_filter (fun c p h => ?_) (others_match matches_ nodup)
  exact copy_invariant (fun | .indInfo .. => true | _ => false) (fun _ _ _ _ => rfl)
    (fun r _ => by cases r <;> rfl) h

private theorem ctors_match (matches_ : matchesFamily actual expected = true)
    (nodup : (actual.map ConstantInfo.name).Nodup) :
    List.Forall₂ (fun c p => pinCopyOk c p = true) (ctorRecords actual) (ctorRecords expected) := by
  rw [← ctorRecords_others actual, ← ctorRecords_others expected]
  refine forall₂_filter (fun c p h => ?_) (others_match matches_ nodup)
  exact copy_invariant (fun | .ctorInfo .. => true | _ => false) (fun _ _ _ _ => rfl)
    (fun r _ => by cases r <;> rfl) h

private theorem formers_match {types types' : List ConstantInfo}
    (h : List.Forall₂ (fun c p => pinCopyOk c p = true) types types') :
    List.Forall₂ MemberMatch (formers types) (formers types') :=
  forall₂_map (fun _ _ h => ⟨rfl, h.2, rfl, h.1⟩) (forall₂_zipIdx h 0)

private theorem ctorsOf_match {ctors ctors' : List ConstantInfo}
    (h : List.Forall₂ (fun c p => pinCopyOk c p = true) ctors ctors') (n : Name) :
    List.Forall₂ (fun c p => pinCopyOk c p = true) (ctorsOf ctors n) (ctorsOf ctors' n) := by
  refine forall₂_filter (fun c p h => ?_) h
  exact copy_invariant (fun | .ctorInfo _ _ _ parent => parent == n | _ => false)
    (fun _ _ _ _ => rfl) (fun r _ => by cases r <;> rfl) h

private theorem group_match {ctors ctors' : List ConstantInfo}
    (h : List.Forall₂ (fun c p => pinCopyOk c p = true) ctors ctors') {t t' : Member}
    (former : MemberMatch t t') :
    List.Forall₂ MemberMatch (ctorMembers ctors t) (ctorMembers ctors' t') := by
  unfold ctorMembers
  rw [former.name]
  exact forall₂_map (fun _ _ h => ⟨rfl, former.2.1, h.2, h.1⟩)
    (forall₂_zipIdx (ctorsOf_match h _) 0)

private theorem rawRecursor_match {recs recs' : List ConstantInfo} {i : Nat} {n : Name}
    {m m' : Member}
    (copy : ∀ c ∈ recs, ∀ p ∈ recs', c.name = p.name → pinCopyOk c p = true)
    (got : rawRecursor recs i n = some m) (want : rawRecursor recs' i n = some m') :
    MemberMatch m m' := by
  obtain ⟨mem, name, fields⟩ := rawRecursor_spec got
  obtain ⟨mem', name', fields'⟩ := rawRecursor_spec want
  have same : m.fields = m'.fields := fields.trans fields'.symm
  simp only [Member.fields, List.cons.injEq, and_true] at same
  exact ⟨same.1, same.2.1, same.2.2, copy _ mem _ mem' (name.trans name'.symm)⟩

private theorem ruleCount_match {m m' : Member} (h : MemberMatch m m') :
    m.ruleCount = m'.ruleCount :=
  copy_invariant (fun | .recInfo _ _ _ _ rules => rules.length | _ => 0) (fun _ _ _ _ => rfl)
    (fun r _ => by cases r <;> simp [ConstantInfo.atLps]) h.2.2.2

/-- The blocks of a submitted family and of the pin that it matches have the same
counts and matching members. The two families can list the recursors in
different orders and at different places. -/
theorem inspect_matched {np : Nat} {a b : BlockShape}
    (matches_ : matchesFamily actual expected = true)
    (got : inspectBlock actual np = some a) (want : inspectBlock expected np = some b) :
    Similar a b := by
  obtain ⟨nodup, size, _, hf, hc, _, first, originals, extra, head, ho, he, hr⟩ := inspect_eq got
  obtain ⟨_, size', _, hf', hc', _, first', originals', extra', head', ho', he', hr'⟩ :=
    inspect_eq want
  have types := types_match matches_ nodup
  have ctors := ctors_match matches_ nodup
  have members := formers_match types
  have total : actual.length = expected.length :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp matches_).1).1
  have typeCount := types.length_eq
  have ctorCount := ctors.length_eq
  have recCount : (recRecords actual).length = (recRecords expected).length := by omega
  have firsts : first.name = first'.name := by
    have eq := congrArg List.head? (forall₂_map_eq (fun _ _ h => copy_name h) types)
    rw [List.head?_map, List.head?_map, head, head'] at eq
    exact Option.some.inj eq
  have copy : ∀ c ∈ recRecords actual, ∀ p ∈ recRecords expected,
      c.name = p.name → pinCopyOk c p = true := fun c hc p hp =>
    copies matches_ nodup c (List.mem_of_mem_filter hc) p (List.mem_of_mem_filter hp)
  have formers : List.Forall₂ MemberMatch a.formers b.formers := by rw [hf, hf']; exact members
  have recursors : List.Forall₂ MemberMatch a.recursors b.recursors := by
    rw [hr, hr']
    refine List.rel_append (forall₂_mapM (fun t t' m m' h got want => ?_) members ho ho') ?_
    · rw [originalName, h.name, h.2.1] at got
      exact rawRecursor_match copy got want
    · rw [recCount, typeCount] at he
      refine forall₂_mapM (R := Eq) (fun i j m m' h got want => ?_)
        (List.forall₂_eq_eq_eq ▸ rfl) he he'
      subst h
      rw [extraName, firsts] at got
      exact rawRecursor_match copy got want
  obtain ⟨params, isRec⟩ := inspect_flags got
  obtain ⟨params', isRec'⟩ := inspect_flags want
  refine ⟨params.trans params'.symm, ?_, ?_, formers, ?_, recursors⟩
  · rw [inspectBlock_minors got, inspectBlock_minors want,
      forall₂_map_eq (fun _ _ h => ruleCount_match h) recursors]
  · rw [isRec, isRec', formers.length_eq, recursors.length_eq,
      forall₂_map_eq (fun _ _ h => copy_name h) types]
    exact congrArg (or _) (forall₂_any (fun _ _ h => copy_recursiveDomain _ h) ctors)
  · rw [hc, hc']
    exact forall₂_map (fun _ _ h => group_match ctors h) members

end Match
end VLean.EndToEnd.Encoder.Pin

#print axioms VLean.EndToEnd.Encoder.Pin.MemberMatch.name
#print axioms VLean.EndToEnd.Encoder.Pin.MemberMatch.arity
#print axioms VLean.EndToEnd.Encoder.Pin.inspect_matched
