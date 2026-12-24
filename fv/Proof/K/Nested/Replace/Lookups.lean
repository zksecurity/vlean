import Proof.K.Nested.Replace.Read
import Proof.K.Nested.Levels
import Spec.Rules.InductiveStructural

set_option autoImplicit false
namespace VLean.K.Nested.Replace
open Swirl Expressions CoreSoundness
open Judgment.Application (Store)
open Judgment.Normal (Active)
open LevelNorm (Member eq need)
open Shift (readTerm readTerms TakeReads)
open Apps (exprRecord)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- Name projection for the constants stored in a names array. The default
is unused in the prefix and entry of a hit, and in the whole array of a
member miss, by the IndMember and Get premises. -/
def entryName (names : Names) : VLean.Expr → ConLeche.Name
  | .const slot _ => names.constant slot
  | _ => .anonymous

noncomputable abbrev readNames (names : Names) (d : Decoders) (traces : List (Option Trace)) (xs : F) :=
  (Arrays.readArray d traces xs).map (entryName names)

/-- The only IndMember reads used here have result zero. Their meaning is
the existing Spec relation on the decoded array and decoded constant slot. -/
def MemberReads (events : List Event) (d : Decoders) (traces : List (Option Trace)) : Prop :=
  ∀ {slot xs : F}, ((46, [slot, xs, 0]), (1 : F)) ∈ events →
    Core.IndMember (d.slot slot) (Arrays.readArray d traces xs) false

/-- The membership premise admits a unit request with an empty decoded
array. Both name maps can at the same time be injective. -/
theorem memberReads_satisfiable (d : Decoders) :
    ∃ (names : Names) (events : List Event),
      Function.Injective names.constant ∧ Function.Injective names.levelParam ∧
        ((46, [1, 2, 0]), (1 : F)) ∈ events ∧ MemberReads events d [] := by
  let name := ConLeche.Name.num .anonymous
  have inj : Function.Injective name := fun _ _ h => (ConLeche.Name.num.inj h).2
  refine ⟨⟨name, name⟩, [((46, [1, 2, 0]), 1)], inj, inj, by decide, ?_⟩
  intro slot xs _
  have noRow : ¬ ∃ a, Arrays.Kind.expr.HasRow [] xs a := by
    rintro ⟨a, trace, j, fields, row, _⟩
    have := row.traceAt
    simp at this
  have empty : Arrays.readArray d [] xs = [] := by
    rw [Arrays.readArray, Arrays.Kind.read, Arrays.Kind.rowAt, dite_eq_right noRow]
    simp [show cell (#[] : Array F) 7 ≠ 1 by decide]
  rw [empty]
  exact .ind_member_nil _

private theorem absent_of_member (names : Names) (injective : Function.Injective names.constant)
    {slot : Nat} {xs : List VLean.Expr} {bit : Bool}
    (member : Core.IndMember slot xs bit) (off : bit = false) :
    names.constant slot ∉ xs.map (entryName names) := by
  induction member with
  | ind_member_nil => simp
  | ind_member_snoc entry us p b prev ih =>
    have off' := Bool.or_eq_false_iff.mp off
    have ne : names.constant slot ≠ names.constant entry := by
      intro eq
      have := injective eq
      simp [this] at off'
    rw [List.map_append, List.mem_append, List.map_singleton, List.mem_singleton]
    exact fun h => h.elim (ih off'.2) ne

theorem member_miss (names : Names) (injective : Function.Injective names.constant)
    {events : List Event} {d : Decoders} {traces : List (Option Trace)}
    (members : MemberReads events d traces)
    {slot xs : F} (sent : ((46, [slot, xs, 0]), (1 : F)) ∈ events) :
    (readNames names d traces xs).findIdx? (· == names.constant (d.slot slot)) = none := by
  rw [List.findIdx?_eq_none_iff]
  intro name mem
  have absent := absent_of_member names injective (members sent) rfl
  by_cases same : name = names.constant (d.slot slot)
  · exact (absent (same ▸ mem)).elim
  · simp [same]

private theorem findIdx_of_prefix {xs : List ConLeche.Name} {name : ConLeche.Name} {n : Nat}
    (entry : xs[n]? = some name) (absent : name ∉ xs.take n) :
    xs.findIdx? (· == name) = some n := by
  obtain ⟨inside, hit⟩ := List.getElem?_eq_some_iff.mp entry
  refine List.findIdx?_eq_some_iff_getElem.mpr ⟨inside, by simp [hit], ?_⟩
  intro i before
  have len : i < (xs.take n).length := by simp; omega
  have mem := List.getElem_mem (l := xs.take n) len
  rw [List.getElem_take] at mem
  by_cases same : xs[i] = name
  · exact (absent (same ▸ mem)).elim
  · simp [same]

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {m : Member}

local notation "atC" => cell r.cur

theorem lookup (store : Store key params pvs heights traces events d)
    (get : Arrays.checkGet key = true)
    {xs i x : F} (sent : ((8, [xs, i, x]), (1 : F)) ∈ events) :
    (Arrays.readArray d traces xs)[i.val]? = some (readExpr d traces x) :=
  lookupExpr (Arrays.get store.batch store.arrays get sent (readExpr d traces))

theorem first_member (store : Store key params pvs heights traces events d)
    (get : Arrays.checkGet key = true) (take : TakeReads events (Arrays.readArray d traces))
    (members : MemberReads events d traces)
    (names : Names) (injective : Function.Injective names.constant)
    (live : Active params events m r) {slot xs i entry pre : Nat}
    (reads : ∀ it ∈ findReads m.selector slot xs i entry pre, it ∈ m.reads)
    (tag : eq m.selector (entry+1) (k 3) ∈ m.zeros)
    (name : eq m.selector (entry+2) (c slot) ∈ m.zeros) :
    (readNames names d traces (atC xs)).findIdx? (· == names.constant (d.slot (atC slot))) =
      some (atC i).val := by
  obtain ⟨row, value, ht, hx, _, _⟩ := Apps.expr_at store live (start := entry)
    (reads _ (by simp [findReads]))
  have hit := lookup store get (live.request (message := [c xs, c i, c entry])
    (reads _ (by simp [findReads])))
  have prefixRead : ((197, [atC xs, atC i, atC pre]), (1 : F)) ∈ events :=
    live.request (message := [c xs, c i, c pre]) (reads _ (by simp [findReads]))
  have missing : ((46, [atC slot, atC pre, 0]), (1 : F)) ∈ events :=
    live.request (message := [c slot, c pre, k 0]) (reads _ (by simp [findReads]))
  have absent := absent_of_member names injective (members missing) rfl
  rw [take prefixRead, List.map_take] at absent
  apply findIdx_of_prefix _ absent
  simp only [total] at hit
  simp [List.getElem?_map, hit, value, construct, ht, hx, live.column tag, live.column name,
    total, entryName]

theorem array_length (store : Store key params pvs heights traces events d)
    (live : Active params events m r) {start : Nat}
    (mem : Apps.arrayRecord m.selector start ∈ m.reads) :
    (Arrays.readArray d traces (atC start)).length = (atC (start+4)).val ∧
      (atC (start+4)).val < 2 ^ 28 := by
  have view := Arrays.view (b := .expr) (id := atC start) (len := atC (start+4))
    store.batch store.arrays (live.record (bus := 5) (start := start) (width := 7) mem)
  exact ⟨by simpa [Arrays.readArray] using view.length, view.bound⟩

private theorem level_injective (names : Names) (inj : Function.Injective names.levelParam) :
    Function.Injective (level names) := by
  intro u v h
  induction u generalizing v with
  | zero => cases v <;> simp [level] at h; rfl
  | param i =>
    cases v <;> simp [level] at h
    exact congrArg Level.param (inj h)
  | succ u ih =>
    cases v <;> simp [level] at h
    exact congrArg Level.succ (ih h)
  | max u w ihu ihw =>
    cases v <;> simp [level] at h
    exact congrArg₂ Level.max (ihu h.1) (ihw h.2)
  | imax u w ihu ihw =>
    cases v <;> simp [level] at h
    exact congrArg₂ Level.imax (ihu h.1) (ihw h.2)

/-- A structural inequality from bus 218 persists under injective universe
parameter naming and the production level-array reading. -/
theorem levels_ne (store : Store key params pvs heights traces events d)
    (levelStore : K.Levels.checkAir key = true)
    (clNeq : Levels.checkClNeq key = true) (lConcat : Levels.checkLConcat key = true)
    (neq : Levels.checkNpLvNeqA key = true) (decoder : d.readLevels = Arrays.readLevels traces)
    (names : Names) (inj : Function.Injective names.levelParam)
    {u v : F} (sent : ((218, [u, v]), (1 : F)) ∈ events) :
    readLevels names d u ≠ readLevels names d v := by
  intro same
  apply Levels.npLvNeqA_of_request store.batch levelStore store.arrays clNeq lConcat neq sent
  apply List.map_injective_iff.mpr (level_injective names inj)
  simpa only [readLevels, decoder] using same

end VLean.K.Nested.Replace
