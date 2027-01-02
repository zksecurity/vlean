import Proof.J0.AddressHeader
import Proof.EndToEnd.Readback.Permissions.Names.Families
import Proof.K.Slot.FamilyIds.Address
import Spec.TermAdmission.Translation

/-! The members of each permission family as committed by its schedule.

The address of a member opens to an interface, which has the header of the
pinned record and a digest of its type. The type refers to the members of the
family by their coordinates. The schedule is compared by evaluation, with the
universe parameters of the records at their public positional names. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Permissions
open Swirl Encoder CoreSoundness
open ConLeche (Name ConstantInfo ConstantVal)
open K.Slot.FamilyIds (Exposes Item Coords Before)
open TermAdmission (universeNames)
open private rowOk Run.row lookup_at from Proof.EndToEnd.Readback.Permissions.Names.Families
open private build_bind_iff from Proof.EndToEnd.EncodingSchedule

/-- The header of an interface has the data of the record. -/
def Fits (header : J0.Digest) : ConstantInfo → Prop
  | .indInfo cv _ => ∃ u np ni flag : F, header = [68, u, np, ni, 1, flag, 0, 0] ∧
      u.val = cv.levelParams.length
  | .ctorInfo cv np nf _ => ∃ u a b : F, header = [69, u, a, b, 0, 0, 0, 0] ∧
      u.val = cv.levelParams.length ∧ a.val = np ∧ b.val = nf
  | .recInfo cv major pre _ _ => ∃ u np ni motives minors k n : F,
      header = [70, u, np, ni, motives, minors, k, n] ∧ u.val = cv.levelParams.length ∧
      np.val + motives.val + minors.val = pre ∧ pre + ni.val = major
  | _ => False

/-- The record at the public names of its universe parameters. -/
def positional (cv : ConstantVal) : ConstantVal := cv.atLps (universeNames cv.levelParams.length)

/-- A digest of the type of the record, for any slots at which the relative
references to the members of the family have their names. -/
def TypeOf (log : J0.Log) (members : List (F × Name)) (digest : J0.Digest) (cv : ConstantVal) : Prop :=
  ∀ (slot : J0.Digest → Nat) (names : Names),
    (∀ e ∈ members, ∀ d, J0.Absorb log J0.zero [[60, e.1, 0, 0, 0, 0, 0, 0]] d →
      names.constant (slot d) = e.2) →
    ∃ x, K.Expressions.Reads log (K.Judgment.references log slot) digest x ∧
      term (declarationNames names (universeNames cv.levelParams.length)) id x = (positional cv).type

/-- The address opens under the bound root to an interface of this record. -/
structure Commits (log : J0.Log) (bound : J0.Digest) (members : List (F × Name)) (role : F)
    (addr : J0.Digest) (pin : ConstantInfo) : Prop where
  own : J0.Absorb log J0.zero [address![54, role, 0, 0], bound] addr
  reading : ∃ info header name type rest, Exposes log addr info ∧
    J0.Absorb log J0.zero (header :: name :: type :: rest) info ∧ Fits header pin ∧
    TypeOf log members type pin.toConstantVal

/-- One bound root with a single former has the three records of a family. -/
structure Committed (log : J0.Log) (bound type ctor recursor : J0.Digest)
    (t c : Name) (pins : ConstantInfo × ConstantInfo × ConstantInfo) : Prop where
  root : ∃ root interfaces spec, ∃ u np : F,
    J0.Absorb log J0.zero [[58, 0, 0, 0, 0, 0, 0, 0], root, interfaces] bound ∧
    J0.Absorb log J0.zero [[52, u, np, 1, 0, 0, 0, 0], spec] root
  former : Commits log bound [(0, t), (1, c), (2, t.str "rec")] 0 type pins.1
  ctor : Commits log bound [(0, t), (1, c), (2, t.str "rec")] 1 ctor pins.2.1
  recursor : Commits log bound [(0, t), (1, c), (2, t.str "rec")] 2 recursor pins.2.2

variable {log : J0.Log} {p : Permission} {d : Digest} {ds : Array Digest}

/-- The schedule before a position. -/
private def upto (p : Permission) (k : Nat) : Schedule := ⟨k, ((steps p).take k).reverse⟩

private theorem upto_logged (run : Run log p d ds) {k : Nat} (le : k ≤ (steps p).length) :
    Logged log ds (upto p k) := by
  refine ⟨by simp [upto, le], fun i e hit => run.step ?_⟩
  rw [upto, List.reverse_reverse] at hit
  rw [List.getElem?_take] at hit
  split at hit
  · exact hit
  · cases hit

private instance : DecidableEq Payload
  | .immediate a, .immediate b => decidable_of_iff (a = b) (by simp)
  | .ref i, .ref j => decidable_of_iff (i = j) (by simp)
  | .immediate _, .ref _ => .isFalse nofun
  | .ref _, .immediate _ => .isFalse nofun

private instance : DecidableEq Preimage := fun a b =>
  decidable_of_iff (a.header = b.header ∧ a.payload = b.payload)
    (by cases a; cases b; simp)

private instance : DecidableEq Schedule := fun a b =>
  decidable_of_iff (a.size = b.size ∧ a.reversed = b.reversed)
    (by cases a; cases b; simp)

private instance (x y : Coords) : Decidable (Before x y) := by unfold Before; infer_instance

/-- The entries of one member, in the order in which they are executed. The
hash of its name ends at `name`, and the hash of its type at `type`. -/
private structure Node where
  relative : Nat
  name : Nat
  type : Nat
  info : Nat
  item : Nat
  address : Nat
  header : J0.Digest
  rest : List Nat

private structure Layout where
  root : Nat
  interfaces : Nat
  bound : Nat
  spec : Nat
  dims : F × F
  former : Node
  ctor : Node
  recursor : Node

/-- The relative table of the family, with the arities of its records. -/
private def Layout.table (l : Layout) (t c : Name) (us : Nat × Nat × Nat) : Addresses := [
  (t, ⟨l.former.relative, us.1, none, none⟩), (c, ⟨l.ctor.relative, us.2.1, none, none⟩),
  (t.str "rec", ⟨l.recursor.relative, us.2.2, none, none⟩)]

private def nodeOk (p : Permission) (bound : Nat) (table : Addresses) (role : F) (n : Name) (x : Node)
    (cv : ConstantVal) : Bool :=
  decide (((Permissions.table p).lookup n).map (·.digest) = some x.address) &&
  rowOk p x.address address![54, role, 0, 0] [bound] &&
  rowOk p x.relative [60, role, 0, 0, 0, 0, 0, 0] [] &&
  rowOk p x.item [59, role, 0, 0, 0, 0, 0, 0] [x.info] &&
  rowOk p x.info x.header (x.name :: x.type :: x.rest) &&
  decide (x.type + 1 ≤ (steps p).length) &&
  decide ((termHash ⟨table, []⟩ (positional cv)).run (upto p (x.name + 1)) =
    some (x.type, upto p (x.type + 1)))

private def layoutOk (p : Permission) (t c : Name) (l : Layout)
    (pins : ConstantVal × ConstantVal × ConstantVal) : Bool :=
  let table := l.table t c (pins.1.levelParams.length, pins.2.1.levelParams.length,
    pins.2.2.levelParams.length)
  rowOk p l.bound [58, 0, 0, 0, 0, 0, 0, 0] [l.root, l.interfaces] &&
  rowOk p l.root [52, l.dims.1, l.dims.2, 1, 0, 0, 0, 0] [l.spec] &&
  rowOk p l.interfaces [61, 3, 0, 0, 0, 0, 0, 0] [l.former.item, l.ctor.item, l.recursor.item] &&
  nodeOk p l.bound table 0 t l.former pins.1 &&
  nodeOk p l.bound table 1 c l.ctor pins.2.1 &&
  nodeOk p l.bound table 2 (t.str "rec") l.recursor pins.2.2

private def eqLayout : Layout := {
  root := 29, interfaces := 153, bound := 154, spec := 28, dims := (1, 2)
  former := ⟨30, 34, 43, 44, 45, 155, [68, 1, 2, 1, 1, 0, 0, 0], []⟩
  ctor := ⟨31, 48, 62, 63, 64, 156, [69, 1, 2, 0, 0, 0, 0, 0], []⟩
  recursor := ⟨32, 67, 116, 151, 152, 157, [70, 2, 2, 1, 1, 1, 1, 1], [150]⟩ }

private def iffLayout : Layout := {
  root := 192, interfaces := 336, bound := 337, spec := 191, dims := (0, 2)
  former := ⟨193, 197, 205, 206, 207, 338, [68, 0, 2, 0, 1, 0, 0, 0], []⟩
  ctor := ⟨194, 210, 230, 231, 232, 339, [69, 0, 2, 2, 0, 0, 0, 0], []⟩
  recursor := ⟨195, 235, 282, 334, 335, 340, [70, 1, 2, 0, 1, 1, 0, 1], [333]⟩ }

private def nonemptyLayout : Layout := {
  root := 21, interfaces := 117, bound := 118, spec := 20, dims := (1, 1)
  former := ⟨22, 26, 31, 32, 33, 119, [68, 1, 1, 0, 1, 0, 0, 0], []⟩
  ctor := ⟨23, 36, 46, 47, 48, 120, [69, 1, 1, 1, 0, 0, 0, 0], []⟩
  recursor := ⟨24, 51, 84, 115, 116, 121, [70, 1, 1, 0, 1, 1, 0, 1], [114]⟩ }

private def eqPins : ConstantVal × ConstantVal × ConstantVal :=
  (ConLeche.eqA.toConstantVal, ConLeche.eqReflA.toConstantVal, ConLeche.eqRecA.toConstantVal)
private def iffPins : ConstantVal × ConstantVal × ConstantVal :=
  (ConLeche.iffA.toConstantVal, ConLeche.iffIntroA.toConstantVal, ConLeche.iffRecA.toConstantVal)
private def nonemptyPins : ConstantVal × ConstantVal × ConstantVal :=
  (ConLeche.nonemptyA.toConstantVal, ConLeche.nonemptyIntroA.toConstantVal,
    ConLeche.nonemptyRecA.toConstantVal)

private theorem eq_ok : layoutOk .propext ConLeche.eqName ConLeche.eqReflName eqLayout eqPins = true := by
  decide +kernel
private theorem iff_ok :
    layoutOk .propext ConLeche.iffName ConLeche.iffIntroName iffLayout iffPins = true := by
  decide +kernel
private theorem nonempty_ok :
    layoutOk .choice ConLeche.nonemptyName ConLeche.nonemptyIntroName nonemptyLayout nonemptyPins = true := by
  decide +kernel
private theorem sound_ok :
    layoutOk .quotSound ConLeche.eqName ConLeche.eqReflName eqLayout eqPins = true := by
  decide +kernel

/-- The type hash was executed in the schedule, so its digest reads back. -/
private theorem type_of_run (run : Run log p d ds) (good : ¬J0.Bad log) {table : Addresses}
    {members : List (F × Name)} {cv : ConstantVal} {start i finish : Nat}
    (local_ : ∀ {n a}, table.lookup n = some a → ∃ role, (role, n) ∈ members ∧
      J0.Absorb log J0.zero [[60, role, 0, 0, 0, 0, 0, 0]] (digestAt ds a.digest))
    (size : finish ≤ (steps p).length)
    (built : (termHash ⟨table, []⟩ (positional cv)).run (upto p start) = some (i, upto p finish)) :
    TypeOf log members (digestAt ds i) cv := by
  intro slot names named
  obtain ⟨_, _, req, body⟩ := build_bind_iff.mp built
  obtain ⟨_, rfl⟩ := built_require req
  have agrees : AddressNames ds table slot names := by
    intro n a found
    obtain ⟨role, mem, opened⟩ := local_ found
    exact named _ mem _ opened
  exact (read_expr good agrees body (upto_logged run size)).2

private theorem node_commits (run : Run log p d ds) (good : ¬J0.Bad log) {bound : Nat}
    {table : Addresses} {members : List (F × Name)} {role : F} {n : Name} {x : Node}
    {pin : ConstantInfo}
    (local_ : ∀ {n a}, table.lookup n = some a → ∃ role, (role, n) ∈ members ∧
      J0.Absorb log J0.zero [[60, role, 0, 0, 0, 0, 0, 0]] (digestAt ds a.digest))
    (exposed : J0.Absorb log J0.zero [address![54, role, 0, 0], digestAt ds bound]
      (digestAt ds x.address) → Exposes log (digestAt ds x.address) (digestAt ds x.info))
    (fits : Fits x.header pin) (ok : nodeOk p bound table role n x pin.toConstantVal = true) :
    Dependency log p n (digestAt ds x.address) ∧
      Commits log (digestAt ds bound) members role (digestAt ds x.address) pin := by
  simp only [nodeOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨found, own⟩, _⟩, _⟩, info⟩, size⟩, built⟩ := ok
  have own := Run.row run own
  exact ⟨lookup_at found run, own, _, _, _, _, _, exposed own, Run.row run info, fits,
    type_of_run run good local_ size built⟩

/-- An accepted layout gives the addresses in the table of the permission,
and they commit to the three records under one bound root. -/
private theorem layout_commits (run : Run log p d ds) (good : ¬J0.Bad log) {t c : Name} {l : Layout}
    {pins : ConstantInfo × ConstantInfo × ConstantInfo}
    (fits : Fits l.former.header pins.1 ∧ Fits l.ctor.header pins.2.1 ∧
      Fits l.recursor.header pins.2.2)
    (ok : layoutOk p t c l (pins.1.toConstantVal, pins.2.1.toConstantVal, pins.2.2.toConstantVal) = true) :
    ∃ bound type ctor recursor, Dependency log p t type ∧ Dependency log p c ctor ∧
      Dependency log p (t.str "rec") recursor ∧ Committed log bound type ctor recursor t c pins := by
  simp only [layoutOk, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨bound, root⟩, interfaces⟩, former⟩, ctor⟩, recursor⟩ := ok
  have rows {role : F} {n : Name} {x : Node} {table : Addresses} {cv : ConstantVal}
      (ok : nodeOk p l.bound table role n x cv = true) :
      J0.Absorb log J0.zero [[60, role, 0, 0, 0, 0, 0, 0]] (digestAt ds x.relative) ∧
      J0.Absorb log J0.zero [[59, role, 0, 0, 0, 0, 0, 0], digestAt ds x.info] (digestAt ds x.item) := by
    simp only [nodeOk, Bool.and_eq_true] at ok
    exact ⟨Run.row run ok.1.1.1.1.2, Run.row run ok.1.1.1.2⟩
  have local_ : ∀ {n a}, (l.table t c (pins.1.toConstantVal.levelParams.length,
        pins.2.1.toConstantVal.levelParams.length, pins.2.2.toConstantVal.levelParams.length)).lookup n =
          some a → ∃ role, (role, n) ∈ [((0 : F), t), (1, c), (2, t.str "rec")] ∧
      J0.Absorb log J0.zero [[60, role, 0, 0, 0, 0, 0, 0]] (digestAt ds a.digest) := by
    intro n a found
    obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp found
    have mem : (n, a) ∈ l.table t c (pins.1.toConstantVal.levelParams.length,
        pins.2.1.toConstantVal.levelParams.length, pins.2.2.toConstantVal.levelParams.length) := by
      rw [eq]; simp
    simp only [Layout.table, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
    rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, by simp, (rows former).1⟩
    · exact ⟨1, by simp, (rows ctor).1⟩
    · exact ⟨2, by simp, (rows recursor).1⟩
  let items : List Item := [
    ⟨(0, 0, 0), digestAt ds l.former.info, digestAt ds l.former.item⟩,
    ⟨(1, 0, 0), digestAt ds l.ctor.info, digestAt ds l.ctor.item⟩,
    ⟨(2, 0, 0), digestAt ds l.recursor.info, digestAt ds l.recursor.item⟩]
  have fold : K.Slot.FamilyIds.Fold log 3 3 (2, 0, 0) (digestAt ds l.interfaces) items := by
    refine ⟨rfl, ?_, ?_, ?_, fun _ => ?_, Run.row run interfaces⟩
    · intro x mem
      simp only [items, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact (rows former).2
      · exact (rows ctor).2
      · exact (rows recursor).2
    · have sorted : [((0, 0, 0) : Coords), (1, 0, 0), (2, 0, 0)].Pairwise Before := by decide
      exact (List.pairwise_map (f := Item.coords) (l := items)).mp sorted
    · simp only [items, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        Before]
      decide
    · simp only [K.Slot.FamilyIds.Coords.Small]
      decide
  have exposed {role : F} {x : Node} (mem : (⟨(role, 0, 0), digestAt ds x.info, digestAt ds x.item⟩ : Item) ∈ items)
      (own : J0.Absorb log J0.zero [address![54, role, 0, 0], digestAt ds l.bound] (digestAt ds x.address)) :
      Exposes log (digestAt ds x.address) (digestAt ds x.info) :=
    ⟨(role, 0, 0), _, _, _, 3, _, items, own, Run.row run bound, fold, _, mem, rfl, rfl⟩
  obtain ⟨depType, type⟩ := node_commits run good local_ (exposed (by simp [items])) fits.1 former
  obtain ⟨depCtor, ctor⟩ := node_commits run good local_ (exposed (by simp [items])) fits.2.1 ctor
  obtain ⟨depRec, recursor⟩ := node_commits run good local_ (exposed (by simp [items])) fits.2.2 recursor
  exact ⟨_, _, _, _, depType, depCtor, depRec, ⟨_, _, _, _, _, Run.row run bound, Run.row run root⟩,
    type, ctor, recursor⟩

/-- The three records of a family, with the constructor and the recursor of
the only former. -/
def familyPins (t : Name) : ConstantInfo × ConstantInfo × ConstantInfo :=
  if t = ConLeche.eqName then (ConLeche.eqA, ConLeche.eqReflA, ConLeche.eqRecA)
  else if t = ConLeche.iffName then (ConLeche.iffA, ConLeche.iffIntroA, ConLeche.iffRecA)
  else (ConLeche.nonemptyA, ConLeche.nonemptyIntroA, ConLeche.nonemptyRecA)

private theorem eq_fits : Fits eqLayout.former.header ConLeche.eqA ∧
    Fits eqLayout.ctor.header ConLeche.eqReflA ∧ Fits eqLayout.recursor.header ConLeche.eqRecA :=
  ⟨⟨_, _, _, _, rfl, rfl⟩, ⟨_, _, _, rfl, rfl, rfl, rfl⟩, ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, rfl⟩⟩

private theorem iff_fits : Fits iffLayout.former.header ConLeche.iffA ∧
    Fits iffLayout.ctor.header ConLeche.iffIntroA ∧ Fits iffLayout.recursor.header ConLeche.iffRecA :=
  ⟨⟨_, _, _, _, rfl, rfl⟩, ⟨_, _, _, rfl, rfl, rfl, rfl⟩, ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, rfl⟩⟩

private theorem nonempty_fits : Fits nonemptyLayout.former.header ConLeche.nonemptyA ∧
    Fits nonemptyLayout.ctor.header ConLeche.nonemptyIntroA ∧
    Fits nonemptyLayout.recursor.header ConLeche.nonemptyRecA :=
  ⟨⟨_, _, _, _, rfl, rfl⟩, ⟨_, _, _, rfl, rfl, rfl, rfl⟩, ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, rfl⟩⟩

/-- An opened permission commits to the pinned records of its families. -/
theorem committed_of_opening (good : ¬J0.Bad log) (opened : PermissionOpening log p d) {t c : Name}
    (mem : (p, t, c) ∈ families) : ∃ bound type ctor recursor,
      Dependency log p t type ∧ Dependency log p c ctor ∧ Dependency log p (t.str "rec") recursor ∧
      Committed log bound type ctor recursor t c (familyPins t) := by
  obtain ⟨ds, run⟩ := opening_iff.mp opened
  simp only [families, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
  rcases mem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact layout_commits run good eq_fits eq_ok
  · exact layout_commits run good iff_fits iff_ok
  · exact layout_commits run good nonempty_fits nonempty_ok
  · exact layout_commits run good eq_fits sound_ok

end VLean.EndToEnd.Permissions
