import Proof.J0.AddressHeader
import Proof.EndToEnd.Encoder
import Proof.EndToEnd.EncodingExecution
import Batteries.Tactic.OpenPrivate

/-! Successful schedule construction preserves backward references. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder

open private preimage limbs packed from Proof.EndToEnd.Encoder.Term
open private recRuleHash from Proof.EndToEnd.Encoder.Declaration
open private resolveClaim encodeDeclaration from Proof.EndToEnd.Encoder

private theorem build_bind_iff {α β : Type} {x : Build α} {next : α → Build β}
    {start finish : Schedule} {out : β} :
    (x >>= next).run start = some (out, finish) ↔
      ∃ a mid, x.run start = some (a, mid) ∧ (next a).run mid = some (out, finish) := by
  rw [StateT.run_bind]
  change Option.bind (x.run start) (fun pair => (next pair.1).run pair.2) = _ ↔ _
  rw [Option.bind_eq_some_iff, Prod.exists]

/-- Subsequent builds keep the same objects at all previously assigned
positions. This lets a final execution certify any earlier part of the build. -/
def Schedule.Extends (after before : Schedule) : Prop :=
  before.reversed.reverse <+: after.reversed.reverse

theorem Schedule.Extends.trans {s t u : Schedule} (later : u.Extends t) (earlier : t.Extends s) :
    u.Extends s := List.IsPrefix.trans earlier later

private theorem append_extends {s : Schedule} {step : Preimage} :
    (Schedule.mk (s.size + 1) (step :: s.reversed)).Extends s :=
  ⟨[step], (List.reverse_cons ..).symm⟩

private def Ensures {α : Type} (x : Build α) (post : α → Schedule → Prop) : Prop :=
  ∀ {start finish out}, start.WellFormed → x.run start = some (out, finish) →
    post out finish ∧ finish.Extends start

private abbrev Preserves {α : Type} (x : Build α) : Prop :=
  Ensures x (fun _ s => s.WellFormed)

private theorem preserves_bind {α β : Type} {x : Build α} {next : α → Build β}
    (first : Preserves x) (rest : ∀ a, Preserves (next a)) :
    Preserves (x >>= next) := by
  intro start finish out wf h
  obtain ⟨a, mid, step, tail⟩ := build_bind_iff.mp h
  obtain ⟨w, a1⟩ := first wf step
  obtain ⟨w, a2⟩ := rest a w tail
  exact ⟨w, a2.trans a1⟩

private theorem preserves_pure {α : Type} (a : α) : Preserves (pure a : Build α) := by
  intro start finish out wf h
  have eq : some (a, start) = some (out, finish) := h
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  exact ⟨wf, List.prefix_refl _⟩

private theorem preserves_failure {α : Type} : Preserves (failure : Build α) := by
  intro start finish out _ h
  change none = some (out, finish) at h
  contradiction

private theorem preserves_liftOption {α : Type} (x : Option α) : Preserves (liftOption x) := by
  cases x with
  | none => exact preserves_failure
  | some a => exact preserves_pure a

private theorem preserves_require (ok : Bool) : Preserves (require ok) := by
  cases ok
  · exact preserves_failure
  · exact preserves_pure ()

private theorem preserves_mapM {α β : Type} {f : α → Build β} (xs : List α)
    (each : ∀ a ∈ xs, Preserves (f a)) : Preserves (xs.mapM f) := by
  induction xs with
  | nil => exact preserves_pure _
  | cons a xs ih =>
    rw [List.mapM_cons]
    exact preserves_bind (each a (List.mem_cons_self ..)) fun _ =>
      preserves_bind (ih fun b hb => each b (List.mem_cons_of_mem _ hb)) fun _ => preserves_pure _

private theorem preserves_foldlM {α β : Type} {f : β → α → Build β} (xs : List α)
    (each : ∀ b a, Preserves (f b a)) (initial : β) : Preserves (xs.foldlM f initial) := by
  induction xs generalizing initial with
  | nil => exact preserves_pure _
  | cons a xs ih =>
    rw [List.foldlM_cons]
    exact preserves_bind (each initial a) ih

private theorem preserves_forIn {α β : Type} {f : α → β → Build (ForInStep β)}
    (xs : List α) (each : ∀ a b, Preserves (f a b)) (initial : β) :
    Preserves (ForIn.forIn xs initial f) := by
  induction xs generalizing initial with
  | nil => exact preserves_pure _
  | cons a xs ih =>
    rw [List.forIn_cons]
    apply preserves_bind (each a initial)
    intro step
    cases step with
    | done b => exact preserves_pure b
    | yield b => exact ih b

private theorem empty_wellFormed : ({} : Schedule).WellFormed := by
  constructor
  · rfl
  · simp

private theorem append_wellFormed {s : Schedule} {step : Preimage}
    (wf : s.WellFormed) (bounds : step.Backward s.size) :
    (Schedule.mk (s.size + 1) (step :: s.reversed)).WellFormed := by
  refine ⟨by simp [wf.1], ?_⟩
  intro i item hit
  simp only [List.reverse_cons] at hit
  by_cases earlier : i < s.size
  · rw [List.getElem?_append_left (by simpa [← wf.1] using earlier)] at hit
    intro ref mem
    exact wf.2 i item hit ref mem
  · have atEnd : i = s.size := by
      have hi := (List.getElem?_eq_some_iff.mp hit).1
      simp only [List.length_append, List.length_reverse, List.length_singleton, ← wf.1] at hi
      omega
    subst i
    rw [List.getElem?_append_right (by simp [wf.1]), List.length_reverse, ← wf.1, Nat.sub_self]
      at hit
    have same : step = item := Option.some.inj hit
    exact same ▸ bounds

private theorem append_run (step : Preimage) (s : Schedule) :
    (appendObject step).run s = some (s.size, ⟨s.size + 1, step :: s.reversed⟩) := rfl

private theorem preimage_run {tag : Nat} {fields : List Nat} {payload : List Payload}
    {s finish : Schedule} {step : Preimage}
    (h : (preimage tag fields payload).run s = some (step, finish)) :
    step = ⟨limbs (tag :: fields), payload⟩ ∧ finish = s ∧ step.Backward s.size := by
  simp only [preimage] at h
  obtain ⟨state, mid, getRun, h⟩ := build_bind_iff.mp h
  have eq : some (s, s) = some (state, mid) := getRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  simp only [require] at h
  split at h
  · obtain ⟨_, mid, pureRun, h⟩ := build_bind_iff.mp h
    have eq : some ((), s) = some ((), mid) := pureRun
    have same := (Prod.mk.inj (Option.some.inj eq)).2
    subst mid
    split at h
    · rename_i allRefs
      obtain ⟨_, mid, pureRun, h⟩ := build_bind_iff.mp h
      have eq : some ((), s) = some ((), mid) := pureRun
      have same := (Prod.mk.inj (Option.some.inj eq)).2
      subst mid
      have eq : some (⟨limbs (tag :: fields), payload⟩, s) = some (step, finish) := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
      exact ⟨rfl, rfl, fun i hi => of_decide_eq_true (List.all_eq_true.mp allRefs _ hi)⟩
    · obtain ⟨_, _, step, _⟩ := build_bind_iff.mp h
      cases step
  · obtain ⟨_, _, step, _⟩ := build_bind_iff.mp h
    cases step

private theorem preserves_emit {tag : Nat} {fields : List Nat} {payload : List Payload} :
    Preserves (preimage tag fields payload >>= appendObject) := by
  intro start finish ref wf h
  obtain ⟨step, mid, created, appended⟩ := build_bind_iff.mp h
  obtain ⟨_, rfl, bounds⟩ := preimage_run created
  rw [append_run] at appended
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj appended)
  exact ⟨append_wellFormed wf bounds, append_extends⟩

private theorem preserves_object (tag : Nat) (fields refs : List Nat) :
    Preserves (object tag fields refs) := preserves_emit

private theorem preserves_packed (tag : Nat) (fields refs : List Nat) :
    Preserves (packed tag fields refs) := preserves_emit

private theorem preserves_nameHash (n : ConLeche.Name) : Preserves (nameHash n) := by
  induction n with
  | anonymous => exact preserves_object 32 [] []
  | str p s ih =>
    rw [nameHash]
    exact preserves_bind ih fun _ => preserves_packed _ _ _
  | num p n ih =>
    rw [nameHash]
    exact preserves_bind ih fun _ => preserves_packed _ _ _

private theorem preserves_levelHash (params : List ConLeche.Name) (level : ConLeche.Level) :
    Preserves (levelHash params level) := by
  induction level <;> rw [levelHash]
  all_goals first
    | apply preserves_object
    | apply preserves_bind (preserves_liftOption _) ; intro; apply preserves_object
    | apply preserves_bind (by assumption); intro _
      first
      | apply preserves_object
      | apply preserves_bind (by assumption); intro; apply preserves_object

private theorem preserves_levelList (params : List ConLeche.Name) (levels : List ConLeche.Level) :
    Preserves (levelList params levels) :=
  preserves_bind (preserves_mapM levels fun level _ => preserves_levelHash params level)
    fun _ => preserves_object _ _ _

private theorem preserves_exprHash (mode : TermMode) (params : List ConLeche.Name)
    (depth : Nat) (e : ConLeche.Expr) : Preserves (exprHash mode params depth e) := by
  induction e generalizing depth
  case lit literal => cases literal <;> rw [exprHash] <;> apply preserves_packed
  all_goals rw [exprHash]
  all_goals
    repeat first
      | apply preserves_failure
      | apply preserves_object
      | apply preserves_bind (preserves_require _); intro _
      | apply preserves_bind (preserves_liftOption _); intro _
      | apply preserves_bind (preserves_levelHash _ _); intro _
      | apply preserves_bind (preserves_levelList _ _); intro _
      | apply preserves_bind (by apply_assumption); intro _
      | split

private theorem preserves_termHash (mode : TermMode) (cv : ConLeche.ConstantVal) :
    Preserves (termHash mode cv) :=
  preserves_bind (preserves_require _) fun _ => preserves_exprHash _ _ _ _

private theorem preserves_theoremHashes (addresses : Addresses) (cv : ConLeche.ConstantVal) :
    Preserves (theoremHashes addresses cv) := by
  unfold theoremHashes
  repeat first
    | apply preserves_bind (preserves_nameHash _); intro _
    | apply preserves_bind (preserves_termHash _ _); intro _
    | apply preserves_bind (preserves_object _ _ _); intro _
    | apply preserves_pure

private theorem ensures_axiomPreimage (addresses : Addresses) (cv : ConLeche.ConstantVal) :
    Ensures (axiomPreimage addresses cv) (fun result s =>
      s.WellFormed ∧ result.2.Backward s.size) := by
  intro start finish out wf h
  obtain ⟨_, mid, n, h⟩ := build_bind_iff.mp h
  obtain ⟨_, before, t, h⟩ := build_bind_iff.mp h
  obtain ⟨_, after, image, h⟩ := build_bind_iff.mp h
  have eq : some ((_, _), after) = some (out, finish) := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  obtain ⟨_, rfl, bounds⟩ := preimage_run image
  obtain ⟨w, extName⟩ := preserves_nameHash _ wf n
  obtain ⟨w, extType⟩ := preserves_termHash _ _ w t
  exact ⟨⟨w, bounds⟩, extType.trans extName⟩

private theorem preserves_simpleHashes (addresses : Addresses) (decl : ConLeche.Declaration) :
    Preserves (simpleHashes addresses decl) := by
  cases decl <;> rw [simpleHashes]
  case axiomDecl cv =>
    intro start finish out wf h
    obtain ⟨⟨ty, step⟩, before, built, h⟩ := build_bind_iff.mp h
    obtain ⟨⟨wf, bounds⟩, ext⟩ := ensures_axiomPreimage addresses cv wf built
    obtain ⟨_, mid, appended, h⟩ := build_bind_iff.mp h
    rw [append_run] at appended
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj appended)
    obtain ⟨wf, finalExt⟩ := preserves_bind (preserves_object _ _ _) (fun _ => preserves_pure _)
      (append_wellFormed wf bounds) h
    exact ⟨wf, finalExt.trans (append_extends.trans ext)⟩
  all_goals
    repeat first
      | apply preserves_failure
      | apply preserves_theoremHashes
      | apply preserves_bind (preserves_require _); intro _
      | apply preserves_bind (preserves_liftOption _); intro _
      | apply preserves_bind (preserves_nameHash _); intro _
      | apply preserves_bind (preserves_termHash _ _); intro _
      | apply preserves_bind (preserves_object _ _ _); intro _
      | apply preserves_bind (preserves_mapM _ (fun _ _ => preserves_exprHash _ _ _ _)); intro _
      | apply preserves_pure

private theorem preserves_recRuleHash (mode : TermMode) (params : List ConLeche.Name)
    (rule : ConLeche.RecRule) : Preserves (recRuleHash mode params rule) := by
  unfold recRuleHash
  repeat first
    | apply preserves_bind (preserves_liftOption _); intro _
    | apply preserves_bind (preserves_exprHash _ _ _ _); intro _
    | apply preserves_object

private theorem preserves_memberInfo (b : BlockShape) (addresses : Addresses) (m : Member) :
    Preserves (memberInfo b addresses m) := by
  unfold memberInfo
  apply preserves_bind (preserves_nameHash _)
  intro
  apply preserves_bind (preserves_termHash _ _)
  intro
  split
  all_goals
    repeat first
      | apply preserves_failure
      | apply preserves_object
      | apply preserves_bind (preserves_liftOption _); intro _
      | split
  · apply preserves_bind
    · apply preserves_forIn
      intro rule state
      apply preserves_bind (preserves_liftOption _)
      intro hit
      apply preserves_bind (preserves_liftOption _)
      rintro ⟨ctor, fields⟩
      exact preserves_bind (preserves_require _) fun _ => preserves_pure _
    · intro
      apply preserves_bind (preserves_mapM _ (fun _ _ => preserves_recRuleHash _ _ _))
      intro
      apply preserves_object
  · apply preserves_bind (preserves_mapM _ (fun _ _ => preserves_recRuleHash _ _ _))
    intro
    apply preserves_object

private theorem preserves_blockAddresses (addresses : Addresses) (b : BlockShape) :
    Preserves (blockAddresses addresses b) := by
  unfold blockAddresses
  apply preserves_bind (preserves_liftOption _)
  intro first
  apply preserves_bind
  · apply preserves_mapM
    rintro ⟨m, cs⟩ _
    apply preserves_bind (preserves_nameHash _)
    intro n
    apply preserves_bind (preserves_termHash _ _)
    intro t
    apply preserves_bind
    · apply preserves_mapM
      intro c _
      apply preserves_bind (preserves_nameHash _)
      intro cn
      apply preserves_bind (preserves_termHash _ _)
      intro ct
      apply preserves_pure
    · intro ctors
      apply preserves_object
  intro specs
  apply preserves_bind (preserves_object _ _ _)
  intro structureRoot
  apply preserves_bind
  · apply preserves_mapM
    intro m _
    exact preserves_bind (preserves_object _ _ _) fun _ => preserves_pure _
  intro relative
  apply preserves_bind
  · apply preserves_mapM
    intro m _
    exact preserves_bind (preserves_memberInfo _ _ _) fun _ => preserves_object _ _ _
  intro items
  apply preserves_bind (preserves_object _ _ _)
  intro interfaceRoot
  apply preserves_bind (preserves_object _ _ _)
  intro block
  apply preserves_mapM
  intro m _
  exact preserves_bind (preserves_object _ _ _) fun _ => preserves_pure _

private theorem preserves_encodeDeclaration (addresses : Addresses) (decl : ConLeche.Declaration) :
    Preserves (encodeDeclaration addresses decl) := by
  cases decl <;> rw [encodeDeclaration]
  all_goals
    repeat first
      | apply preserves_bind (preserves_liftOption _); intro _
      | apply preserves_bind (preserves_blockAddresses _ _); intro _
      | apply preserves_bind (preserves_simpleHashes _ _); rintro ⟨a, info⟩
      | apply preserves_pure

/-- A successful claim program has resolved the structural context, encoded
that order, and run the target build from the resulting addresses. -/
theorem claimProgram_resolvedBuild {claim : Claim} {a i : Ref} {schedule : Schedule}
    (h : claimProgram claim = some ((a, i), schedule)) :
    ∃ (order : List ConLeche.Declaration) (addresses : Addresses) (beforeTarget : Schedule),
      resolveClaim claim = some order ∧
      (order.foldlM encodeDeclaration []).run {} = some (addresses, beforeTarget) ∧
      (theoremHashes addresses claim.target).run beforeTarget = some ((a, i), schedule) := by
  unfold claimProgram at h
  obtain ⟨order, resolved, run⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨addresses, before, built, target⟩ := build_bind_iff.mp run
  exact ⟨order, addresses, before, resolved, built, target⟩

/-- All objects emitted by a successful claim build refer only to earlier
entries, even when the context contains a mutual inductive block. -/
theorem claimProgram_wellFormed {claim : Claim} {a i : Ref} {schedule : Schedule}
    (h : claimProgram claim = some ((a, i), schedule)) : schedule.WellFormed := by
  obtain ⟨order, addresses, _, _, built, target⟩ := claimProgram_resolvedBuild h
  exact (preserves_theoremHashes addresses claim.target
    (preserves_foldlM order preserves_encodeDeclaration [] empty_wellFormed built).1 target).1

/-- The header of a theorem interface includes the universe arity. -/
def theoremHeader (tag arity : Nat) : Digest :=
  #v[Swirl.ofNat tag, Swirl.ofNat arity, 0, 0, 0, 0, 0, 0]

private theorem theoremHeader_eq (tag arity : Nat) : limbs [tag, arity] = theoremHeader tag arity := by
  apply Vector.ext
  intro i hi
  interval_cases i <;> rfl

/-- The header of a theorem address has the scope and version before the arity. -/
def theoremAddressHeader (arity : Nat) : Digest := #address![50, Swirl.ofNat arity, 0, 0]

private theorem theoremAddressHeader_eq (arity : Nat) :
    limbs (50 :: (addressFields ++ [arity])) = theoremAddressHeader arity := by
  apply Vector.ext
  intro i hi
  interval_cases i <;> rfl

private theorem object_run {tag : Nat} {fields : List Nat} {refs : List Ref}
    {start finish : Schedule}
    {out : Ref} (h : (object tag fields refs).run start = some (out, finish)) :
    out = start.size ∧
    finish = ⟨start.size + 1, ⟨limbs (tag :: fields), refs.map .ref⟩ :: start.reversed⟩ ∧
    ∀ r ∈ refs, r < start.size := by
  obtain ⟨step, mid, built, appended⟩ := build_bind_iff.mp h
  obtain ⟨rfl, rfl, bounds⟩ := preimage_run built
  rw [append_run] at appended
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj appended)
  exact ⟨rfl, rfl, fun r hr => bounds r (List.mem_map_of_mem hr)⟩

/-- Invert the actual target build. Its two final entries use the name and
closed type references returned by the preceding builds. -/
theorem theoremHashes_suffix {addresses : Addresses} {cv : ConLeche.ConstantVal}
    {start schedule : Schedule} {a i : Ref}
    (h : (theoremHashes addresses cv).run start = some ((a, i), schedule)) :
    ∃ (n t : Ref) (afterName afterType : Schedule),
      (nameHash cv.name).run start = some (n, afterName) ∧
      (termHash ⟨addresses, []⟩ cv).run afterName = some (t, afterType) ∧
      n < a ∧ t < a ∧ a = afterType.size ∧ i = a + 1 ∧
      schedule = ⟨i + 1,
        ⟨theoremHeader 66 cv.levelParams.length, [.ref t]⟩ ::
        ⟨theoremAddressHeader cv.levelParams.length, [.ref n, .ref t]⟩ :: afterType.reversed⟩ := by
  obtain ⟨n, afterName, nameRun, h⟩ := build_bind_iff.mp h
  obtain ⟨t, afterType, typeRun, h⟩ := build_bind_iff.mp h
  obtain ⟨address, afterAddress, addressRun, h⟩ := build_bind_iff.mp h
  obtain ⟨info, afterInfo, infoRun, h⟩ := build_bind_iff.mp h
  have eq : some ((address, info), afterInfo) = some ((a, i), schedule) := h
  obtain ⟨same, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  obtain ⟨rfl, rfl, bounds⟩ := object_run addressRun
  obtain ⟨rfl, rfl, _⟩ := object_run infoRun
  exact ⟨n, t, afterName, afterType, nameRun, typeRun,
    bounds n (by simp), bounds t (by simp), rfl, rfl,
    by rw [← theoremHeader_eq, ← theoremAddressHeader_eq]; rfl⟩

/-- The final address and interface are the last two objects, and both
references in the address payload have entries in the same schedule. -/
theorem claimProgram_theoremEntries {claim : Claim} {a i : Ref} {schedule : Schedule}
    (h : claimProgram claim = some ((a, i), schedule)) :
    ∃ (n t : Ref) (nameStep typeStep : Preimage),
      n < a ∧ t < a ∧ i = a + 1 ∧ schedule.size = i + 1 ∧
      schedule.reversed.reverse[n]? = some nameStep ∧
      schedule.reversed.reverse[t]? = some typeStep ∧
      schedule.reversed.reverse[a]? =
        some ⟨theoremAddressHeader claim.target.levelParams.length, [.ref n, .ref t]⟩ ∧
      schedule.reversed.reverse[i]? =
        some ⟨theoremHeader 66 claim.target.levelParams.length, [.ref t]⟩ := by
  obtain ⟨order, addresses, before, _, built, target⟩ := claimProgram_resolvedBuild h
  have wfBefore := preserves_foldlM order preserves_encodeDeclaration [] empty_wellFormed built
  obtain ⟨n, t, afterName, afterType, nameRun, typeRun, hn, ht, rfl, rfl, rfl⟩ :=
    theoremHashes_suffix target
  have wfType := (preserves_termHash _ _ (preserves_nameHash _ wfBefore.1 nameRun).1 typeRun).1
  let addressStep : Preimage := ⟨theoremAddressHeader claim.target.levelParams.length, [.ref n, .ref t]⟩
  let infoStep : Preimage := ⟨theoremHeader 66 claim.target.levelParams.length, [.ref t]⟩
  have hit (r : Nat) (hr : r < afterType.size) :
      ∃ step, (afterType.reversed.reverse ++ [addressStep, infoStep])[r]? = some step := by
    have hr' : r < afterType.reversed.reverse.length := by simpa [← wfType.1] using hr
    rw [List.getElem?_append_left hr']
    exact ⟨_, List.getElem?_eq_some_iff.mpr ⟨hr', rfl⟩⟩
  obtain ⟨nameStep, nameHit⟩ := hit n hn
  obtain ⟨typeStep, typeHit⟩ := hit t ht
  simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
  refine ⟨n, t, nameStep, typeStep, hn, ht, trivial, trivial, nameHit, typeHit, ?_, ?_⟩
  · rw [List.getElem?_append_right (by simp [wfType.1]), List.length_reverse, ← wfType.1,
      Nat.sub_self]
    rfl
  · rw [List.getElem?_append_right (by simp [← wfType.1]), List.length_reverse, ← wfType.1]
    simp

end VLean.EndToEnd.Encoder
