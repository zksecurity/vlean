import Proof.K.Nested.Formation.ClassTables.Recorded

/-! The class data of the block and the witness recovered from a header row.

At the key of a unit header read, the class rules read the recovered public block and
the witness of the tables (`reads_of_read`). With the source lookups and the opened
parameters, the `classes` request also fixes the recorded majors, so the tables give
all of `ClassData` (`classData_of_request`). -/

set_option autoImplicit false
noncomputable section
namespace VLean.K.Nested.Formation.ClassTables
open Swirl Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (provider_of_request)
open Header (hdr)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {j : Nat} {H : Header.Tables} {T : HeaderRest.Tables}
  {before : Context} {groups : List SourceGroup} {src : Sources before groups}

/-- The header lookups and the block array at the key of a header row, for the block and
the witness of its tables. The names, the K flags and `decl` are not in the tables. -/
theorem reads_of_row (store : Store key params pvs heights traces events d) (checks : Checks key)
    (reader : d.readLevels = Arrays.readLevels traces) (reader' : d.readLevel = Levels.read traces)
    (row : Header.Row key params pvs traces events hdr j r)
    (base : Header.Recovers key params pvs traces events r H)
    (tables : HeaderRest.Recovers key params pvs traces events r T)
    (names : Nat → ConLeche.Name) (isK : Nat → Bool) (decl : Nat → List ConLeche.Name × ConLeche.Expr) :
    let p := H.publicBlock d traces r names isK
    let w := T.witness H d traces r p decl
    Classes.HeaderReads events d traces (cell r.cur 56) (cell r.cur 80) p w (classRows d traces T)
        (slotClass T) ∧
      Classes.BlockArray d traces (cell r.cur 56) p :=
  ⟨headerReads store checks reader reader' names isK row base tables
      (HeaderRest.witness_represents d traces r H T _ decl),
    blockArray store checks reader names isK row base⟩

/-- At the key of a unit header read there is one pair of tables, and the class rules
read the block and the witness of these tables. -/
theorem reads_of_read (store : Store key params pvs heights traces events d) (checks : Checks key)
    (reader : d.readLevels = Arrays.readLevels traces) (reader' : d.readLevel = Levels.read traces)
    {b f : F} {rest : List F} (sent : ((222, b :: f :: rest), (1 : F)) ∈ events) :
    ∃ j r H T, Header.Row key params pvs traces events hdr j r ∧
      Header.Recovers key params pvs traces events r H ∧
      HeaderRest.Recovers key params pvs traces events r T ∧
      (∀ {j' r' H' T'}, Header.Row key params pvs traces events hdr j' r' → cell r'.cur 80 = f →
        Header.Recovers key params pvs traces events r' H' →
        HeaderRest.Recovers key params pvs traces events r' T' → j' = j ∧ r' = r ∧ H' = H ∧ T' = T) ∧
      ∀ (names : Nat → ConLeche.Name) (isK : Nat → Bool) (decl : Nat → List ConLeche.Name × ConLeche.Expr),
        let p := H.publicBlock d traces r names isK
        let w := T.witness H d traces r p decl
        Classes.HeaderReads events d traces b f p w (classRows d traces T) (slotClass T) ∧
          Classes.BlockArray d traces b p := by
  obtain ⟨j, r, H, T, row, rfl, rfl, base, tables, once⟩ :=
    HeaderRest.tables_of_read store.batch checks.header sent
  exact ⟨j, r, H, T, row, base, tables, once, reads_of_row store checks reader reader' row base tables⟩

/-! ## The recorded majors -/

/-- The `classes` request checks every class entry against the constructors of its
major. Hence the classes of the witness are the majors of the entries. -/
theorem recorded_of_request (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (reader : d.readLevels = Arrays.readLevels traces)
    (checked : Classes.checkInventory key = true) (helpers : Classes.HelperChecks key)
    (tests : Occur.SlotTests params events d) {roles : Roles} {p : PublicBlock}
    {decl : Nat → List ConLeche.Name × ConLeche.Expr} (declares : Declares decl src.environment p)
    (openers : ∀ x ∈ (T.witness H d traces r p decl).params, x ≠ .bvar 0) {b f : F}
    (reads : Classes.Reads events d traces b f roles src p (T.witness H d traces r p decl)
      (classRows d traces T) (slotClass T))
    (sent : ((349, [b, f]), (1 : F)) ∈ events) :
    (T.witness H d traces r p decl).classes = (classRows d traces T).majors p.original.large src.environment
      (shape p (T.witness H d traces r p decl).sort) (T.witness H d traces r p decl).params := by
  obtain ⟨m, among, r', live, message⟩ := provider_of_request store.batch
    (Classes.checkedBus checked (bus := 349) (rows := [Classes.classesDone]) (by simp [Classes.buses]))
    (by decide) sent
  obtain rfl := List.mem_singleton.mp among
  change [_, _] = _ at message
  simp only [total, List.cons.injEq, and_true] at message
  obtain ⟨rfl, rfl⟩ := message
  have each := Classes.npClassesStep_of_request store checked helpers tests openers roles src reads
    (live.request (bus := 348) (message := [c 65, c 72, k 0]) (by decide))
  refine recorded reader declares fun i lt => ?_
  have one := each i (Nat.zero_le _) lt
  obtain ⟨_, _, _, size⟩ := one.major
  exact ⟨one.ctors, size⟩

/-- All of `ClassData` at the key of a header row. The source lookups and the opened
parameters come from the view rules. The witness takes the declarations of its class
constructors from the block and the source view. -/
theorem classData_of_request (set : Compare.Setting key params pvs heights traces events d)
    (typing : Typing.Checks key) (checks : Checks key)
    (checked : Classes.checkInventory key = true) (helpers : Classes.HelperChecks key)
    (tests : Occur.SlotTests params events d) {roles : Roles}
    (row : Header.Row key params pvs traces events hdr j r)
    (base : Header.Recovers key params pvs traces events r H)
    (tables : HeaderRest.Recovers key params pvs traces events r T)
    (names : Nat → ConLeche.Name) (isK : Nat → Bool)
    (sent : ((349, [cell r.cur 56, cell r.cur 80]), (1 : F)) ∈ events) :
    let p := H.publicBlock d traces r names isK
    let w := T.witness H d traces r p (constructorDecl src.environment p)
    Typing.ViewFacts key params pvs traces events d (cell r.cur 56) (cell r.cur 80) src p w →
    Typing.BlockScope before p →
    Typing.Normalized events d traces (cell r.cur 56) (cell r.cur 80) roles src p w →
    Classes.SourceReads events d traces (cell r.cur 56) (cell r.cur 80) src.environment →
    (∃ former body, ConLeche.openPisAtFvars (shape p w.sort).nP former 0 = some (w.params, body)) →
    ClassData events d traces (cell r.cur 56) (cell r.cur 80) src p w (classRows d traces T)
      (slotClass T) := by
  intro p w facts scope normal source opened
  obtain ⟨header, members⟩ := reads_of_row set.store checks set.readLevels set.readLevel row base tables
    names isK (constructorDecl src.environment p)
  have same := Typing.withLevels_eq set.readLevel set.readLevels
  have infer := Typing.infer_of_normalized set typing facts scope normal 1 (by decide)
  have read : Classes.Reads events d traces (cell r.cur 56) (cell r.cur 80) roles src p w
      (classRows d traces T) (slotClass T) :=
    ⟨same.symm ▸ header, same.symm ▸ source, infer, same.symm ▸ members⟩
  obtain ⟨former, body, eq⟩ := id opened
  exact ⟨header, source, members, recorded_of_request (same.symm ▸ set.store) set.readLevels checked helpers
    tests (constructorDecl_declares scope) (Classes.openers_of_opened eq) read sent, opened⟩

end VLean.K.Nested.Formation.ClassTables
