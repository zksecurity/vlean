import Proof.EndToEnd.Readback.Reserved.Points.Closure
import Proof.K.History.Schedule

/-! Every declaration of the closure is recognized by the history.

`canonical` recognizes a name only when its declaration passes the reserved
check, also for a name that is not protected. Such a check refers to further
declarations, so the names must be known on the whole closure. The proof goes by
induction on the history: the points pass by the check of their setup nodes, the
quotient members pass always, and the blocks are left as premises. -/

set_option autoImplicit false
namespace VLean.EndToEnd.ReservedPoints
open Swirl K J0 Core.Admission TermAdmission
open Core.Families (Context)
open K.History (Assignment Admitted)
open K.Point (Binding)
open Pins (headAt head_limbs)

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context} {q : Point} {n : Nat} {c : ConLeche.Name}

/-- The assignment gives every address of the closure its name. -/
def Labels (arena : Nat → Vector F 8) (ids : Assignment) : Prop :=
  ∀ n name, (n, name) ∈ closure → ids.name (ids.slot (arena n).toList) = name

/-- The history recognizes the name of every address of the closure that it declares. -/
def Recognized (arena : Nat → Vector F 8) (ids : Assignment) (ds : List Declaration) : Prop :=
  ∀ n name, (n, name) ∈ closure →
    (∃ k, (ids.slot (arena n).toList, k) ∈ historyEntries ds) →
      canonical ds (ids.slot (arena n).toList) = some name

/-- The declaration owns the slot of an address of the closure. -/
def Owns (arena : Nat → Vector F 8) (ids : Assignment) (d : Declaration) : Prop :=
  ∃ n name k, (n, name) ∈ closure ∧ (ids.slot (arena n).toList, k) ∈ d.constants

/-- The premises about blocks. An ordinary block with an address of the closure
matches its reserved record, once the history before it recognizes the closure.
No nested block has such an address. Blocks with a protected name are excluded,
since their admission already proves both facts.

The first premise also depends on the names of the constructors in the block.
Five of them have no address in the setup graph and are missing from `closure`:
`Or.inl`, `Or.inr`, `And.intro`, `True.intro` and `ByteArray.IsValidUTF8.intro`. -/
structure Blocks (arena : Nat → Vector F 8) (ids : Assignment) (ds : List Declaration) : Prop where
  family : ∀ {prior : List Declaration} {b : Core.Families.Block},
    (Declaration.family b :: prior) <:+ ds → Recognized arena ids prior →
      Owns arena ids (.family b) →
        (∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames) →
          Reserved.blockMatches (canonical prior) b = true
  nested : ∀ {p n c k}, Declaration.nested p ∈ ds → (n, c) ∈ closure →
    c ∉ Reserved.protectedNames → (ids.slot (arena n).toList, k) ∉ (Declaration.nested p).constants

theorem Mentions.mono {P Q : Nat → Prop} (inc : ∀ i, P i → Q i) (h : Mentions P q) : Mentions Q q :=
  ⟨references_mono inc h.1, fun e mem => references_mono inc (h.2 e mem)⟩

private theorem references_and {P Q : Nat → Prop} {e : VLean.Expr} (p : References P e)
    (q : References Q e) : References (fun i => P i ∧ Q i) e := by
  induction e <;> simp_all [References]

theorem Mentions.and {P Q : Nat → Prop} (p : Mentions P q) (h : Mentions Q q) :
    Mentions (fun i => P i ∧ Q i) q :=
  ⟨references_and p.1 h.1, fun e mem => references_and (p.2 e mem) (h.2 e mem)⟩

/-- A point bound to an entry of the table passes the reserved check of the entry. -/
theorem matches_of_entry (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    {slot : J0.Digest → Nat} {name : Nat → ConLeche.Name} {names : NameTable}
    (labels : ∀ i c, (i, c) ∈ names → name (slot (arena i).toList) = c)
    (checked : checkEntry names (n, q.name) = true)
    (binding : Binding log (Judgment.references log slot) (arena n).toList q) :
    Mentions (Listed arena slot names) q ∧
      ∀ h : Reserved.History, Mentions (fun i => h i = some (name i)) q →
        Reserved.pointMatches h q = true := by
  unfold checkEntry at checked
  split at checked
  case h_2 => cases checked
  case h_1 h tail found =>
    -- A package address does not open to the header of a point.
    have apart {t s : Nat} (head : headAt h = some (t, s)) (package : t = 54 ∨ t = 56) : False := by
      obtain ⟨tag, _⟩ := head_limbs replay head
      obtain ⟨_, _, _, _, opened, _⟩ := binding.fields
      have same := (Expressions.blocks_of_absorb good opened).symm.trans
        (opening_blocks replay good found)
      have first : _ = (arena h).toList := (List.cons.inj same).1
      rw [← first] at tag
      change (K.Point.tag q.value).val = t at tag
      cases value : q.value <;> rw [value] at tag <;> rcases package with rfl | rfl <;>
        exact absurd tag (by simp only [K.Point.tag]; decide)
    split at checked
    · next head => exact (apart head (.inl rfl)).elim
    · next head => exact (apart head (.inr rfl)).elim
    · exact matches_of_check replay good labels checked binding

theorem closure_entry (mem : (n, c) ∈ closure) : checkEntry closure (n, c) = true :=
  List.all_eq_true.mp closure_checked _ mem

private theorem point_references {Q : Point → Prop} {before after : Context} {p : Point}
    (step : PointStep Q before p after) : Mentions (HasType before) p := by
  cases step with
  | admit _ _ closed _ formed body _ =>
    refine ⟨closedCheckReferences (fun _ h => h) formed.choose_spec.1 closed.1, fun e mem => ?_⟩
    have published : p.value.body? = some e := by
      cases value : p.value <;> rw [value] at mem <;>
        simp_all [K.Point.bodies, PointValue.body?]
    obtain ⟨ce, _, check, _⟩ := body e published
    exact closedCheckReferences (fun _ h => h) check ce.1

/-- Recognition of the closure turns published references into recognized ones. -/
theorem Recognized.mentions (known : Recognized arena ids ds) (labels : Labels arena ids)
    (reaches : Admits ds Γ) (listed : Mentions (Listed arena ids.slot closure) q)
    (typed : Mentions (HasType Γ) q) :
    Mentions (fun i => canonical ds i = some (ids.name i)) q := by
  refine (listed.and typed).mono ?_
  rintro _ ⟨⟨n, c, mem, rfl⟩, present⟩
  rw [labels n c mem]
  exact known n c mem ((typeInHistory reaches _).mp present)

theorem Recognized.nil : Recognized arena ids [] := by
  rintro n c _ ⟨k, mem⟩
  simp [historyEntries] at mem

/-- One more declaration that passes its own check. -/
private theorem Recognized.cons {prior : List Declaration} {d : Declaration}
    (known : Recognized arena ids prior) (labels : Labels arena ids)
    (ok : Owns arena ids d → (match d with
      | .point p => Reserved.pointMatchesWithAutoParam (nestedBlocks prior) (canonical prior) p
      | .quotient _ => true
      | .family b => Reserved.blockMatches (canonical prior) b
      | .nested _ => false) = true)
    (named : ∀ {i k}, (i, k) ∈ d.constants → ids.name i = k) : Recognized arena ids (d :: prior) := by
  rintro n c mem ⟨k, present⟩
  rw [canonical.eq_def]
  dsimp only
  cases found : d.constants.lookup (ids.slot (arena n).toList) with
  | some m =>
    obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp found
    have owned : (ids.slot (arena n).toList, m) ∈ d.constants := by rw [eq]; simp
    dsimp only
    have value : some m = some c := congrArg some ((named owned).symm.trans (labels n c mem))
    have pass := ok ⟨n, c, m, mem, owned⟩
    cases d <;> exact (ite_eq_left pass).trans value
  | none =>
    refine known n c mem ⟨k, ?_⟩
    rcases List.mem_append.mp (show _ ∈ d.constants ++ historyEntries prior from present) with own | old
    · exact absurd rfl (bne_iff_ne.mp (List.lookup_eq_none_iff.mp found _ own))
    · exact old

/-- **The history recognizes the whole closure**, given the premises about blocks. -/
theorem recognized (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    (labels : Labels arena ids) (reaches : Admits ds Γ)
    (recorded : K.Point.Recorded log (Judgment.references log ids.slot) ids.name ds)
    (blocks : Blocks arena ids ds) : Recognized arena ids ds := by
  have tail {d : Declaration} {prior : List Declaration}
      (recorded : K.Point.Recorded log (Judgment.references log ids.slot) ids.name (d :: prior))
      (blocks : Blocks arena ids (d :: prior)) :
      K.Point.Recorded log (Judgment.references log ids.slot) ids.name prior ∧
        Blocks arena ids prior ∧ ∀ {i k}, (i, k) ∈ d.constants → ids.name i = k :=
    ⟨⟨fun mem => recorded.named (List.mem_append_right _ mem),
        fun mem => recorded.bound (List.mem_cons_of_mem _ mem)⟩,
      ⟨fun inc => blocks.family (inc.trans (List.suffix_cons _ _)),
        fun mem => blocks.nested (List.mem_cons_of_mem _ mem)⟩,
      fun mem => recorded.named (List.mem_append_left _ mem)⟩
  induction reaches with
  | empty => exact .nil
  | @point prior before after d previous _ step ih =>
    obtain ⟨older, rest, named⟩ := tail recorded blocks
    have known := ih older rest
    refine known.cons labels ?_ named
    rintro ⟨n, c, k, mem, own⟩
    obtain ⟨index, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp own)
    obtain ⟨address, binding⟩ := recorded.bound List.mem_cons_self
    obtain rfl := ids.distinct (index.trans binding.index)
    have name : d.name = c := (named (List.mem_singleton.mpr rfl)).symm.trans
      ((congrArg ids.name index.symm).trans (labels n c mem))
    obtain ⟨listed, passes⟩ := matches_of_entry replay good labels
      (name ▸ closure_entry mem) binding
    dsimp only
    rw [Reserved.pointMatchesWithAutoParam,
      passes _ (known.mentions labels previous listed (point_references step)), Bool.true_or]
  | quotient previous _ _ ih =>
    obtain ⟨older, rest, named⟩ := tail recorded blocks
    exact (ih older rest).cons labels (fun _ => rfl) named
  | @family _ _ _ b previous _ _ authentic _ ih =>
    obtain ⟨older, rest, named⟩ := tail recorded blocks
    have known := ih older rest
    refine known.cons labels (fun own => ?_) named
    by_cases lock : ∃ e ∈ b.entries, e.constant.name ∈ Reserved.protectedNames
    · obtain ⟨e, mem, lock⟩ := lock
      exact authentic e mem lock
    · exact blocks.family (List.suffix_refl _) known own fun e mem h => lock ⟨e, mem, h⟩
  | nested previous _ unprotected _ ih =>
    obtain ⟨older, rest, named⟩ := tail recorded blocks
    refine (ih older rest).cons labels ?_ named
    rintro ⟨n, c, k, mem, own⟩
    refine (blocks.nested List.mem_cons_self mem (fun lock => ?_) own).elim
    obtain ⟨e, inside, eq⟩ := List.mem_map.mp own
    obtain ⟨_, rfl⟩ := Prod.mk.inj eq
    rw [← labels n c mem, named own] at lock
    exact unprotected e inside lock

/-- **A new point at any address of the closure passes the reserved check**,
when the history is admitted and the point only refers to published slots. -/
theorem closure_matches (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    (labels : Labels arena ids) (ok : Admitted ids log ds Γ) (blocks : Blocks arena ids ds)
    (mem : (n, q.name) ∈ closure)
    (binding : Binding log (Judgment.references log ids.slot) (arena n).toList q)
    (typed : Mentions (HasType Γ) q) : Reserved.pointMatches (canonical ds) q = true := by
  obtain ⟨listed, passes⟩ := matches_of_entry replay good labels (closure_entry mem) binding
  exact passes _ ((recognized replay good labels ok.reaches ok.recorded blocks).mentions labels
    ok.reaches listed typed)

end VLean.EndToEnd.ReservedPoints
