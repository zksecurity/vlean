import Proof.K.Nested.Formation.Recursors
import Proof.K.Nested.Formation.SelectionTables.TargetHoles
import Proof.K.Nested.HeaderRest.Selection
import Proof.K.Nested.Select.Certificate

/-! The header, opener and class fields of the selection reads.

`Select.Outside` states what the selection rules read from the inference, stage and
header families. Its fields `header`, `openers` and `cls` are proved here at the
constructor-row bundle, for the public block and the witness decoded from one header
row. The array lookup needs the target holes, which come from the header and member
rows (`TargetHoles.lean`). The witness gives each class the parameters as its prefix
openers. The parameters open the former telescopes, so none of them is a bound
variable. This last fact uses the member clauses of `Formed`. The two lookups need
only the rows. The other five fields of `Select.Outside` are not proved here. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation.SelectionTables
open Swirl J0 Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Header (hdr)
open Infer (Bundle Unit readE readA)
open Select (certificateHeader rowBundle readL)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {refs : References} {log : Log}
  {before : Context} {groups : List SourceGroup} {roles : Roles}
  {src : Sources before groups} {r : Frame} {j : Nat}
  {H : Header.Tables} {T : HeaderRest.Tables} {block first : F}

/-- The fields `header`, `openers` and `cls` of `Select.Outside`, with the same
statements. `outside_of_fields` checks that they are the same. -/
structure Fields (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first : F) (B : Bundle) (X : Apart.Header) : Prop where
  header : ∀ {ps holes tHoles phs chs idLv shLv recLv elim names recs apps : F},
    Unit events 223 [block, first, ps, holes, tHoles, phs, chs, idLv, shLv, recLv, elim, names,
      recs, apps] →
    readA B d traces ps = X.pfvs ∧
      readA B d traces tHoles = ConLeche.targetHoles X.formerTys X.pfvs.length ∧
      Replace.readNames B.names (Arrays.withLevels d traces) traces names = X.shape.memberNames ∧
      readL B traces shLv = X.shape.lps.map .param
  openers : .bvar 0 ∉ X.pfvs
  cls : ∀ {i ind lvls ds nPc nIdx mem nCtors formerTy : F},
    Unit events 232 [block, first, i, ind, lvls, ds, nPc, nIdx, mem, nCtors, formerTy] →
    ∃ M, X.classes[i.val]? = some M ∧ M.ind = Select.name d ind ∧ readL B traces lvls = M.lvls ∧
      readA B d traces ds = M.ds ∧ M.nPc = nPc.val ∧ M.ctors.length = nCtors.val ∧ M.pfvs = X.pfvs

/-- The three fields complete `Select.Outside` when the other five are given. -/
theorem outside_of_fields {B : Bundle} {X : Apart.Header} (fields : Fields events d traces block first B X)
    (infer : Infer.Reads events d traces block first 2 B)
    (stage : ∀ {slot : F}, Unit events 246 [block, first, 2, slot, 1] →
      ∃ arity template provider, B.stage.1.constType (d.slot slot) arity template provider ∧
        B.stage.2.isInd (d.slot slot) = true)
    (nonProof : ∀ {e : F}, Unit events 261 [block, first, 2, e, 1] →
      nonProofHead B.view (readE B d traces e) = true)
    (endsSort : ∀ {e : F}, Unit events 262 [e, 1] → endsInSort (readE B d traces e) = true)
    (levelShape : ∀ {x y : F}, Unit events 266 [x, y] →
      LevelShape (readE B d traces x) (readE B d traces y)) :
    Select.Outside events d traces block first B X :=
  { infer, stage, nonProof, endsSort, levelShape
    header := fields.header, openers := fields.openers, cls := fields.cls }

/-- The witness of the tables gives every class the parameters as its openers. -/
theorem class_openers {p : PublicBlock} {decl : Nat → List ConLeche.Name × ConLeche.Expr} :
    ∀ M ∈ (T.witness H d traces r p decl).classes, M.pfvs = (T.witness H d traces r p decl).params := by
  intro M mem
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
  rfl

/-- The parameters open a former telescope, so none of them is a bound variable. -/
theorem openers_of_members {p : PublicBlock} {w : RelaxedWitness} (some : p.original.members ≠ [])
    (members : SealMembers.MemberClauses roles src p w) : .bvar 0 ∉ (certificateHeader p w).pfvs := by
  obtain ⟨m, inside⟩ := List.exists_mem_of_ne_nil _ some
  obtain ⟨_, opened⟩ := members.opened _ (List.mem_map_of_mem inside)
  exact fun mem => Classes.openers_of_opened opened _ mem rfl

/-- The array lookup of the selection rules, from the rows alone. -/
theorem header_of_row (set : Compare.Setting key params pvs heights traces events d) (inv : Checks key)
    (holes : checkTargetHoles key = true)
    (row : Header.Row key params pvs traces events hdr j r)
    (base : Header.Recovers key params pvs traces events r H)
    (names : Nat → ConLeche.Name) (isK : Nat → Bool)
    (decl : Nat → List ConLeche.Name × ConLeche.Expr) :
    let p := H.publicBlock d traces r names isK
    let w := T.witness H d traces r p decl
    ∀ {ps holes tHoles phs chs idLv shLv recLv elim ns recs apps : F},
      Unit events 223 [cell r.cur 56, cell r.cur 80, ps, holes, tHoles, phs, chs, idLv, shLv, recLv, elim, ns,
        recs, apps] →
      readA (rowBundle roles src p) d traces ps = (certificateHeader p w).pfvs ∧
        readA (rowBundle roles src p) d traces tHoles =
          ConLeche.targetHoles (certificateHeader p w).formerTys (certificateHeader p w).pfvs.length ∧
        Replace.readNames (rowBundle roles src p).names (Arrays.withLevels d traces) traces ns =
          (certificateHeader p w).shape.memberNames ∧
        readL (rowBundle roles src p) traces shLv = (certificateHeader p w).shape.lps.map .param := by
  intro p w ps holes' tHoles phs chs idLv shLv recLv elim ns recs apps sent
  have same := Typing.withLevels_eq set.readLevel set.readLevels
  have store := set.store
  have rest := inv.tables.header
  have header := HeaderRest.base_check rest
  have rep : HeaderRest.Represents d traces r H T p w := HeaderRest.witness_represents d traces r H T p _
  have data : Header.Represents d traces r H p w := Header.publicBlock_represents names isK store header
    inv.tables.get set.readLevels row base rep.gtys
  obtain ⟨h1, _, h3, h4⟩ := HeaderRest.outsideArrays (B := rowBundle roles src p) (same.symm ▸ store)
    rest inv.tables.take inv.tables.concat inv.tables.get inv.tables.levels inv.tables.levelParams rfl
    row base (same.symm ▸ data) (same.symm ▸ rep) sent
  have read := Header.header_arrays_read store.batch header row sent rfl
  simp only [Header.hdrArrays, List.map_cons, List.map_nil, total, List.cons.injEq] at read
  obtain ⟨_, _, _, _, rfl, _⟩ := read
  refine ⟨h1, ?_, h3, h4⟩
  have size : (certificateHeader p w).pfvs.length = (cell r.cur 121).val := by
    have length := (HeaderRest.genHdr_facts store rest inv.tables.take inv.tables.concat row).params_length
    simpa [certificateHeader, w, HeaderRest.Tables.witness, Shift.readTerms] using length
  rw [size, Infer.readA, same]
  exact header_targetHoles set holes inv.members.typing inv.members.header inv.tables.slots row base
    names isK w.sort

/-- The class lookup of the selection rules, from the rows alone. -/
theorem cls_of_row (set : Compare.Setting key params pvs heights traces events d) (inv : Checks key)
    (row : Header.Row key params pvs traces events hdr j r)
    (tables : HeaderRest.Recovers key params pvs traces events r T)
    (names : Nat → ConLeche.Name) (isK : Nat → Bool)
    (decl : Nat → List ConLeche.Name × ConLeche.Expr) :
    let p := H.publicBlock d traces r names isK
    let w := T.witness H d traces r p decl
    ∀ {i ind lvls ds nPc nIdx mem nCtors formerTy : F},
      Unit events 232 [cell r.cur 56, cell r.cur 80, i, ind, lvls, ds, nPc, nIdx, mem, nCtors, formerTy] →
      ∃ M, (certificateHeader p w).classes[i.val]? = some M ∧ M.ind = Select.name d ind ∧
        readL (rowBundle roles src p) traces lvls = M.lvls ∧
        readA (rowBundle roles src p) d traces ds = M.ds ∧ M.nPc = nPc.val ∧
        M.ctors.length = nCtors.val ∧ M.pfvs = (certificateHeader p w).pfvs := by
  intro p w i ind lvls ds nPc nIdx mem nCtors formerTy sent
  have same := Typing.withLevels_eq set.readLevel set.readLevels
  have rep : HeaderRest.Represents d traces r H T p w := HeaderRest.witness_represents d traces r H T p _
  exact HeaderRest.outsideCls (B := rowBundle roles src p) (same.symm ▸ set.store) inv.tables.header rfl
    row tables (same.symm ▸ rep) class_openers sent

/-- The three fields at the key of a header row, for the block and the witness of its
tables. `Formed` is only used for the openers. -/
theorem fields_of_formed (set : Compare.Setting key params pvs heights traces events d) (inv : Checks key)
    (holes : checkTargetHoles key = true)
    (row : Header.Row key params pvs traces events hdr j r)
    (base : Header.Recovers key params pvs traces events r H)
    (tables : HeaderRest.Recovers key params pvs traces events r T)
    (names : Nat → ConLeche.Name) (isK : Nat → Bool) :
    let p := H.publicBlock d traces r names isK
    let w := T.witness H d traces r p (ClassTables.constructorDecl src.environment p)
    Formed events d traces (cell r.cur 56) (cell r.cur 80) roles src p w →
    Fields events d traces (cell r.cur 56) (cell r.cur 80) (rowBundle roles src p) (certificateHeader p w) := by
  intro p w formed
  exact ⟨header_of_row set inv holes row base names isK _,
    openers_of_members formed.scalars.originals formed.members, cls_of_row set inv row tables names isK _⟩

/-- The same fields on a checked batch, with the row and the tables that
`formed_of_certified` gives. -/
theorem fields_of_batch (inv : Checks key) (holes : checkTargetHoles key = true)
    (batch : Batch key params pvs heights traces events)
    (store : Judgment.StoreFacts d refs log traces events)
    (row : Header.Row key params pvs traces events hdr j r)
    (base : Header.Recovers key params pvs traces events r H)
    (tables : HeaderRest.Recovers key params pvs traces events r T)
    (names : Nat → ConLeche.Name) (isK : Nat → Bool) :
    let p := H.publicBlock d traces r names isK
    let w := T.witness H d traces r p (ClassTables.constructorDecl src.environment p)
    Formed events d traces (cell r.cur 56) (cell r.cur 80) roles src p w →
    Fields events d traces (cell r.cur 56) (cell r.cur 80) (rowBundle roles src p) (certificateHeader p w) :=
  fields_of_formed (Typing.setting_of_batch inv.members.judgment inv.members.typing batch store) inv holes
    row base tables names isK

end VLean.K.Nested.Formation.SelectionTables
