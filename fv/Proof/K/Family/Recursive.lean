import Proof.K.Family.Recursive.Fold

/-! Every unit request on `FamilyHyps` (bus 69) is a fold of
docs/rules.md §9.3 over the fields of one constructor. The four rows of AIR
215 give the rules family-hyps-nil, plain, rec and erased, and the rows of
the helper relations are read from the same batch. See `Premises` for what
the caller supplies. -/

set_option autoImplicit false
namespace VLean.K.Family.Recursive
open Swirl Core Core.Families Expressions
open Judgment.Application (Store)
open Nested.Occur (bit)

/-- The checks of the exported key that the recursive fields rely on. -/
structure Checks (key : OracleCircuit) : Prop where
  rows : checkInventory key = true
  members : Nested.Occur.checkIndMember key = true
  levelParams : Nested.HeaderRest.checkLevelParams key = true
  spine : Spine.checkInventory key = true
  abstraction : Abstraction.checkInventory key = true
  concat : Judgment.Stuck.checkConcat key = true
  apps : Judgment.Quotient.checkApps key = true
  get : Arrays.checkGet key = true
  expressions : Expressions.checkInventory key = true
  levels : Levels.checkAir key = true
  arrays : Arrays.checkInventory key = true
  judgments : JudgmentRouting.checkInventory key = true
  ranks : Ranks.checkProviderInventory key = true

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {b : Block} {annotations : Nat → Option Nat}

theorem Checks.helpers (checks : Checks key) (store : Store key params pvs heights traces events d)
    (tests : Nested.Occur.SlotTests params events d) : Helpers d traces events :=
  have occurs : ReadsOccurs d traces events := readsOccurs store checks.rows checks.members tests
  have application : ReadsApplication d traces events :=
    readsApplication store checks.rows checks.get checks.spine occurs
  have abs : Judgment.Binders.ReadsAbs d traces events :=
    Abstraction.readsAbs store checks.abstraction
  { occurs
    application
    uniform := readsUniform store checks.rows occurs application
    order := readsOrder store checks.rows
    independent := readsClear store checks.rows occurs
    closePi := readsClosePi store checks.rows abs
    closeLam := readsCloseLam store checks.rows abs
    clear := readsClearLocals store checks.rows
    concat := Judgment.Stuck.readsConcat store checks.concat
    apps := Judgment.Quotient.readsApps store checks.apps }

/-- What the caller supplies for a request with the given family key and
rank. The arrays name the block, and recorded slot and target requests
carry the corresponding counts. Smaller telescopes and judgments are
interpreted in the staged context. -/
structure Premises (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders)
    (annotations : Nat → Option Nat) (Γ : Context) (b : Block)
    (block recs ps levels pre motives : F) (rank : Nat) : Prop where
  keyed : Keyed d traces b block recs levels
  universes : CountsUniverses d events b
  indices : CountsIndices events b block recs ps levels pre motives
  telescopes : ReadsTelescope annotations Γ d traces events rank
  below : Point.Below key params pvs traces events (d.reading traces) Γ rank

/-- A unit request on `FamilyHyps`. -/
abbrev FoldRequest (events : List Event) (block recs ps levels pre motives least fields domains hyps
    calls recursive flag rank : F) : Prop :=
  ((69, [block, recs, ps, levels, pre, motives, least, fields, domains, hyps, calls, recursive,
    flag, rank]), (1 : F)) ∈ events

variable {block recs ps levels pre motives least fields domains hyps calls recursive flag rank : F}

/-- The fold and the invariant of its separation tests. -/
theorem folds (checks : Checks key) (batch : Batch key params pvs heights traces events)
    (agrees : d.Agrees traces events) (reader : d.readLevels = Arrays.readLevels traces)
    (tests : Nested.Occur.SlotTests params events d)
    (premises : Premises key params pvs traces events d annotations Γ b block recs ps levels pre
      motives rank.val)
    (sent : FoldRequest events block recs ps levels pre motives least fields domains hyps calls
      recursive flag rank) :
    Folds annotations Γ d traces b ps pre motives least fields domains hyps calls recursive flag :=
  have store : Store key params pvs heights traces events d :=
    ⟨batch, checks.expressions, checks.arrays, agrees⟩
  folds_of_request store (checks.helpers store tests)
    (Judgment.Routing.of_batch batch checks.judgments checks.ranks) checks.rows premises.keyed
    (readsTarget store reader checks.rows checks.get checks.apps checks.levels checks.levelParams
      premises.keyed premises.universes premises.indices) premises.telescopes premises.below sent

/-- A `FamilyHyps` request gives the field fold of a mutual block, and the
separation of docs/rules.md §9.3 when the constructor row's requests for the
order of the fields and for the result indices are read as well. -/
theorem mutual_fields (checks : Checks key) (batch : Batch key params pvs heights traces events)
    (agrees : d.Agrees traces events) (reader : d.readLevels = Arrays.readLevels traces)
    (tests : Nested.Occur.SlotTests params events d)
    (premises : Premises key params pvs traces events d annotations Γ b block recs ps levels pre
      motives rank.val)
    (sent : FoldRequest events block recs ps levels pre motives least fields domains hyps calls
      recursive flag rank) :
    ∃ walked v, flag = bit v ∧
      MutualFields annotations Γ b (Arrays.readArray d traces ps) (Arrays.readArray d traces pre)
        (Arrays.readArray d traces motives) least.val (Arrays.readArray d traces fields)
        (Arrays.readArray d traces domains) (Arrays.readArray d traces hyps)
        (Arrays.readArray d traces calls) walked (Arrays.readArray d traces recursive) v ∧
      ∀ {depth indices : F}, ((64, [fields, depth]), (1 : F)) ∈ events →
        ((164, [recursive, indices]), (1 : F)) ∈ events ∨
          Arrays.readArray d traces recursive = [] ∨ Arrays.readArray d traces indices = [] →
        RecursiveSeparation (Arrays.readArray d traces fields) walked
          (Arrays.readArray d traces recursive) (Arrays.readArray d traces indices) := by
  obtain ⟨walked, v, flagEq, fold, separated⟩ :=
    folds checks batch agrees reader tests premises sent
  have store : Store key params pvs heights traces events d :=
    ⟨batch, checks.expressions, checks.arrays, agrees⟩
  refine ⟨walked, v, flagEq, fold, fun ordered result => ?_⟩
  refine separated.separation (readsOrder store checks.rows ordered) ?_
  rcases result with request | none | none
  · exact readsClearLocals store checks.rows request
  · rw [none]
    exact fun _ _ mem => (List.not_mem_nil mem).elim
  · rw [none]
    exact fun _ _ _ _ mem => (List.not_mem_nil mem).elim

/-- The fold of a block with one member is the fold of the single relation. -/
theorem single_fold {m : Member} {ps pre : List VLean.Expr} {motive : VLean.Expr} {least : Nat}
    {fields domains hyps calls walked recursive : List VLean.Expr} {v : Bool}
    (single : b.members = [m])
    (fold : MutualFields annotations Γ b ps pre [motive] least fields domains hyps calls walked
      recursive v) :
    RecursiveFields annotations Γ b m ps least motive (apps (recursorHead b m) pre) fields domains
      hyps calls walked recursive v := by
  have heads : blockHeads b = [recursiveFamily b m] := by rw [blockHeads, single]; rfl
  have viewed {domain terminal cursor : VLean.Expr} {args ds : List VLean.Expr}
      (view : MutualFieldView annotations Γ b ps least domain terminal args ds cursor) :
      RecursiveFieldView annotations Γ b m ps least domain terminal args ds cursor :=
    ⟨heads ▸ view.occurs, heads ▸ view.uniform, view.order, view.opens, view.reduces,
      heads ▸ view.independentDomains⟩
  induction fold with
  | nil => exact .nil
  | plain _ _ _ _ _ _ _ _ _ _ absent ih => exact .plain _ _ _ _ _ _ _ _ _ ih (heads ▸ absent)
  | erased _ _ _ _ _ _ _ _ _ _ _ _ _ _ view absent ih =>
    exact .erased _ _ _ _ _ _ _ _ _ _ _ _ _ ih (viewed view) (heads ▸ absent)
  | recursive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t target motive' _ view member motiveAt shape result
      hyp recur ih =>
    rw [single] at member
    cases t with
    | succ t => simp at member
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at member motiveAt
      subst member motiveAt
      exact .recursive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih (viewed view) shape
        (heads ▸ result) hyp recur

/-- A `FamilyHyps` request for a block with one member and one motive. -/
theorem recursive_fields (checks : Checks key) (batch : Batch key params pvs heights traces events)
    (agrees : d.Agrees traces events) (reader : d.readLevels = Arrays.readLevels traces)
    (tests : Nested.Occur.SlotTests params events d)
    (premises : Premises key params pvs traces events d annotations Γ b block recs ps levels pre
      motives rank.val)
    {m : Member} {motive : VLean.Expr} (single : b.members = [m])
    (oneMotive : Arrays.readArray d traces motives = [motive])
    (sent : FoldRequest events block recs ps levels pre motives least fields domains hyps calls
      recursive flag rank) :
    ∃ walked v, flag = bit v ∧
      RecursiveFields annotations Γ b m (Arrays.readArray d traces ps) least.val motive
        (apps (recursorHead b m) (Arrays.readArray d traces pre)) (Arrays.readArray d traces fields)
        (Arrays.readArray d traces domains) (Arrays.readArray d traces hyps)
        (Arrays.readArray d traces calls) walked (Arrays.readArray d traces recursive) v := by
  obtain ⟨walked, v, flagEq, fold, _⟩ :=
    mutual_fields checks batch agrees reader tests premises sent
  rw [oneMotive] at fold
  exact ⟨walked, v, flagEq, single_fold single fold⟩

/-- Strict positivity of one field domain. Either the block does not occur,
or the domain opens to a terminal whose argument domains are free of the
block, and the terminal is free of it too or is a member applied to the
parameters and to block-free indices. -/
def Positive (annotations : Nat → Option Nat) (Γ : Context) (b : Block) (ps : List VLean.Expr)
    (domain : VLean.Expr) : Prop :=
  Occurs domain (blockHeads b) false ∨
    ∃ args ds cursor terminal, Opens annotations Γ false 0 domain args ds cursor ∧
      Reduces Γ cursor terminal ∧ (∀ a ∈ ds, Occurs a (blockHeads b) false) ∧
      Uniform domain (blockHeads b) ps (universes b.numUniverses b.large.toNat) ∧
      (Occurs terminal (blockHeads b) false ∨
        ∃ t target, b.members[t]? = some target ∧
          IndApp terminal (blockHeads b) t (universes b.numUniverses b.large.toNat) ps
            target.numIndices)

theorem positive_of_fold {ps pre motives : List VLean.Expr} {least : Nat}
    {fields domains hyps calls walked recursive : List VLean.Expr} {v : Bool}
    (fold : MutualFields annotations Γ b ps pre motives least fields domains hyps calls walked
      recursive v) : ∀ domain ∈ domains, Positive annotations Γ b ps domain := by
  induction fold with
  | nil => simp
  | plain _ _ _ _ _ _ _ _ _ _ absent ih =>
    intro domain mem
    rcases List.mem_append.mp mem with old | new
    · exact ih domain old
    · rw [List.mem_singleton] at new
      exact .inl (new ▸ absent)
  | erased _ _ _ _ _ _ args ds _ _ terminal cursor _ _ view absent ih =>
    intro domain mem
    rcases List.mem_append.mp mem with old | new
    · exact ih domain old
    · rw [List.mem_singleton] at new
      subst new
      exact .inr ⟨args, ds, cursor, terminal, view.opens, view.reduces, view.independentDomains,
        view.uniform, .inl absent⟩
  | recursive _ _ _ _ _ _ args ds _ _ _ terminal cursor _ _ _ _ t target _ _ view member _ _ result
      _ _ ih =>
    intro domain mem
    rcases List.mem_append.mp mem with old | new
    · exact ih domain old
    · rw [List.mem_singleton] at new
      subst new
      exact .inr ⟨args, ds, cursor, terminal, view.opens, view.reduces, view.independentDomains,
        view.uniform, .inr ⟨t, target, member, result⟩⟩

/-- Every field domain in a `FamilyHyps` request is strictly positive. -/
theorem strict_positivity (checks : Checks key) (batch : Batch key params pvs heights traces events)
    (agrees : d.Agrees traces events) (reader : d.readLevels = Arrays.readLevels traces)
    (tests : Nested.Occur.SlotTests params events d)
    (premises : Premises key params pvs traces events d annotations Γ b block recs ps levels pre
      motives rank.val)
    (sent : FoldRequest events block recs ps levels pre motives least fields domains hyps calls
      recursive flag rank) :
    ∀ domain ∈ Arrays.readArray d traces domains,
      Positive annotations Γ b (Arrays.readArray d traces ps) domain :=
  let ⟨_, _, _, fold, _⟩ := mutual_fields checks batch agrees reader tests premises sent
  positive_of_fold fold

end VLean.K.Family.Recursive

#print axioms VLean.K.Family.Recursive.mutual_fields
#print axioms VLean.K.Family.Recursive.recursive_fields
#print axioms VLean.K.Family.Recursive.strict_positivity
