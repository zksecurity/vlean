import Proof.K.Judgment.Conversion.Inventory
import Proof.K.Judgment.Projection.Checked
import Proof.K.Judgment.Projection.Ranks

/-! Static requirements on the two structure comparison AIRs of the
exported K circuit, `defeq-struct` (197) and `defeq-unit` (200), and on the
four standalone helper rows that they request: `eta-fields-nil` (195) and
`eta-fields-snoc` (196) on bus 89, and `parameter-pairs-nil` (181) and
`parameter-pairs-snoc` (182) on bus 156.

Columns and polynomials follow `Rule::equality("struct")` and
`Rule::equality("unit")` in `crates/vlean-circuit/src/rule.rs`, with
`Rule::delta_free`, `Rule::optional`, `Rule::defeq_optional`,
`Rule::premise_when` and `Rule::defeq_conclusion` there, and
`Rule::structure_equality`, `Rule::structure_constructor`,
`Rule::eta_fields` and `Rule::parameter_pairs` in
`crates/vlean-circuit/src/rule/structure.rs`. -/

set_option autoImplicit false
namespace VLean.K.Judgment.StructureEq

open Swirl JudgmentRouting Expressions
open Point (guardedZero record)
open Equality (Header Split childSplit eq)
open Conversion (tagTest request normal)

local notation "c" => Swirl.Expr.cur
local notation "v" => Swirl.Expr.lit

/-- The test of `Rule::delta_free` on the head of a spine. The record of
the head starts at `head`. The bit `const` marks a constant head, `active`
is its product with the row gate, and the kind of the slot read under
`active`, at column `kind`, is neither a definition nor a theorem. -/
structure Delta where
  subject : Nat
  head : Nat
  args : Nat
  const : Nat
  active : Nat
  kind : Nat
  isDef : Nat
  isThm : Nat
  deriving DecidableEq

def Delta.zeros (s : Delta) : List Swirl.Expr :=
  [tagTest 0 (s.head + 1) 3 s.const (s.const + 1),
   .sub (.mul (c 0) (c s.const)) (c s.active),
   tagTest s.active s.kind 1 s.isDef (s.isDef + 1), guardedZero s.active (c s.isDef),
   tagTest s.active s.kind 2 s.isThm (s.isThm + 1), guardedZero s.active (c s.isThm)]

/-- The slot record of a constant head, requested under the gate `active`. -/
def Delta.slot (s : Delta) : Interaction :=
  ⟨7, c (s.head + 2) :: (List.range' s.kind 23).map c, c s.active, 1⟩

def Delta.reads (s : Delta) : List Interaction :=
  [record 3 s.head 9, request 15 0 [s.subject, s.head, s.args], s.slot]

/-- The head of the left operand of AIR 197. -/
def structLeft : Delta := ⟨19, 35, 28, 177, 179, 180, 203, 205⟩

/-- The heads of the two operands of AIR 200. -/
def unitLeft : Delta := ⟨28, 44, 37, 154, 156, 157, 180, 182⟩
def unitRight : Delta := ⟨53, 69, 62, 184, 186, 187, 210, 212⟩

/-- AIR 197, `defeq-struct`. The columns are the types `A` 1 and `B` 10,
the operands `a` 19 and `b` 51, the head `a_head` 35 and the arguments
`a_args` 28 of the left operand, the constructor arguments `args` 44, the
slot `c` 60 of the inductive with its universe count at 62, `family` 84
with `family_head` 93 and `family_params` 102, `fields` 109, the
constructor head `head` 116, the slot `k` 125 of the constructor, `params`
149, the strict flag 156, the universe arguments `us` 159 and `vs` 165 and
the rank 171. The premise ranks are 207 (IndData), 210 (CtorData), 216
(Red), 222 (LevelEqArray), 225 (ParameterPairs), 228 and 231 (Infer), 237
(DefEq), 240 (EtaFields) and 243 and 246 (Normal). -/
def struct : Equality.Rule where
  header := ⟨197, 19, 51, 156, 176, 171, 172, 173⟩
  zeros :=
    [guardedZero 0 (c 24), guardedZero 0 (c 56),
     eq 117 (v 3), eq 118 (c 125), eq 119 (c 159),
     eq 94 (v 3), eq 95 (c 60), eq 96 (c 165), eq 169 (c 62)] ++
    structLeft.zeros ++ Equality.optional 1 84 213 215 ++
    Equality.optional 159 165 219 221 ++ Equality.optional 1 10 234 236
  reads :=
    [record 3 19 9, record 3 51 9, record 3 116 9, record 3 93 9,
     record 5 109 7, record 5 149 7, record 7 60 24, record 6 159 6, record 6 165 6,
     request 15 0 [51,116,44], request 60 0 [149,109,44],
     ⟨86, [c 125, c 60, v 0], c 0, 1⟩,
     ⟨84, [c 60, c 153, v 0, v 1, v 0, c 207], c 0, 1⟩,
     request 85 0 [125,153,113,210],
     request 20 215 [1,84,216], request 15 0 [84,93,102],
     request 23 221 [159,165,222], request 156 0 [149,102,225],
     request 19 0 [19,1,228], request 19 0 [51,10,231],
     request 21 236 [1,10,176,237],
     ⟨89, [c 60, c 19, c 109, v 0, c 240], c 0, 1⟩,
     normal 19 2 243, normal 51 2 246] ++ structLeft.reads
  splits :=
    [childSplit 0 171 207 208 209, childSplit 0 171 210 211 212,
     childSplit 215 171 216 217 218, childSplit 0 171 225 226 227,
     childSplit 0 171 228 229 230, childSplit 0 171 231 232 233,
     childSplit 236 171 237 238 239, childSplit 0 171 240 241 242,
     childSplit 0 171 243 244 245, childSplit 0 171 246 247 248]

/-- AIR 200, `defeq-unit`. The columns are the type `A` 1 of the left
operand, the type `B` 10 of the right operand, the family instance `T` 19,
the operands `a` 28 and `b` 53 with heads 44 and 69 and arguments 37 and
62, the slot `c` 78 of the inductive with its universe count at 80, the
head `head` 105 of the family instance with its universe arguments at 108,
the slot `k` 114 of the constructor, `params` 138, the strict flag 145 and
the rank 148. The bits 237 and 239 mark a lambda `b` and a Pi `B`. Their
product is 241, and 242 is its product with the row gate. The premise
ranks are 219 and 234 (Infer), 225 (Red), 228 (IndData), 231 (CtorData),
243 (Check), 249 (DefEq) and 252 and 255 (Normal). -/
def unit : Equality.Rule where
  header := ⟨200, 28, 53, 145, 153, 148, 149, 150⟩
  zeros :=
    [guardedZero 0 (c 33), guardedZero 0 (c 58),
     eq 106 (v 3), eq 107 (c 78), eq 80 (c 217),
     tagTest 0 54 5 237 238, tagTest 0 11 6 239 240,
     .sub (.mul (c 237) (c 239)) (c 241), .sub (.mul (c 0) (c 241)) (c 242)] ++
    unitLeft.zeros ++ unitRight.zeros ++
    Equality.optional 1 19 222 224 ++ Equality.optional 19 10 246 248
  reads :=
    [record 3 28 9, record 3 53 9, record 3 10 9, record 3 105 9,
     record 5 138 7, record 7 78 24,
     ⟨6, [c 108, c 214, c 215, c 216, c 217, c 218], c 0, 1⟩,
     request 15 0 [19,105,138],
     ⟨86, [c 114, c 78, v 0], c 0, 1⟩,
     request 19 0 [28,1,219], request 20 224 [1,19,225],
     ⟨84, [c 78, c 142, v 0, v 1, v 0, c 228], c 0, 1⟩,
     ⟨85, [c 114, c 142, v 0, c 231], c 0, 1⟩,
     request 19 0 [53,10,234],
     ⟨18, [c 53, c 10, c 243], c 242, 1⟩,
     request 21 248 [19,10,153,249],
     normal 28 2 252, normal 53 2 255] ++ unitLeft.reads ++ unitRight.reads
  splits :=
    [childSplit 0 148 219 220 221, childSplit 224 148 225 226 227,
     childSplit 0 148 228 229 230, childSplit 0 148 231 232 233,
     childSplit 0 148 234 235 236, childSplit 242 148 243 244 245,
     childSplit 248 148 249 250 251, childSplit 0 148 252 253 254,
     childSplit 0 148 255 256 257]

def rules : List Equality.Rule := [struct, unit]

/-- AIR 195, `eta-fields-nil`. The columns are the projected term `a` 1,
the slot `c` 10 of the inductive, the flag `exact` 34, the empty array
`fields` 37 and the rank 44. -/
def fieldsNil : Projection.Member where
  air := 195
  mult := 49
  message := [c 10, c 1, c 37, c 34, c 44]
  reqs := [.request 5 (List.range' 37 7) (c 0), equalWhen 0 38 (v 0),
    .split (c 0) (c 44) 45 46]

/-- AIR 196, `eta-fields-snoc`. The columns are `a` 1, the slot `c` 10,
`exact` 34, `fields` 37, its prefix `p` 44 with length 48, the projection
record `proj` 51, the last field `value` 60, the rank 69 and the premise
ranks 74 (EtaFields) and 81 (DefEq). Column 77 is the product of the row
gate and `exact`, and it forces the projection and the field to be the
same record. The comparison of the two is requested in eager mode. -/
def fieldsSnoc : Projection.Member where
  air := 196
  mult := 84
  message := [c 10, c 1, c 37, c 34, c 69]
  reqs := Projection.snocReqs 37 44 60 ++ Projection.projReqs 51 10 (c 48) 1 ++
    Rule.optional 51 60 78 80 69 81 ++
    [.request 5 (List.range' 44 7) (c 0),
     .split (c 0) (c 69) 70 71, Rule.smaller 69 74,
     .request 89 [10, 1, 44, 34, 74] (c 0),
     .zero (.sub (.mul (c 0) (c 34)) (c 77)), equalWhen 77 51 (c 60)]
  sends := [⟨21, [c 51, c 60, v 1, c 81], c 80, 1⟩]

def fields : List Projection.Member := [fieldsNil, fieldsSnoc]

/-- AIR 181, `parameter-pairs-nil`. Both arrays, `xs` 1 and `ys` 8, are
empty. The rank is column 15. -/
def pairsNil : Projection.Member where
  air := 181
  mult := 20
  message := [c 1, c 8, c 15]
  reqs := [.request 5 (List.range' 1 7) (c 0), equalWhen 0 2 (v 0),
    .request 5 (List.range' 8 7) (c 0), equalWhen 0 9 (v 0),
    .split (c 0) (c 15) 16 17]

/-- AIR 182, `parameter-pairs-snoc`. The columns are the last entries `x`
1 and `y` 24, the prefixes `xp` 10 and `yp` 33, the arrays `xs` 17 and
`ys` 40, the rank 47 and the premise ranks 52 (ParameterPairs) and 58
(DefEq). The comparison of the last entries is requested in mode zero. -/
def pairsSnoc : Projection.Member where
  air := 182
  mult := 61
  message := [c 17, c 40, c 47]
  reqs := Projection.snocReqs 17 10 1 ++ Projection.snocReqs 40 33 24 ++
    Rule.optional 1 24 55 57 47 58 ++
    [.split (c 0) (c 47) 48 49, Rule.smaller 47 52,
     .request 156 [10, 33, 52] (c 0)]
  sends := [⟨21, [c 1, c 24, v 0, c 58], c 57, 1⟩]

def pairs : List Projection.Member := [pairsNil, pairsSnoc]

/-- Each rule AIR is present at its index with the header polynomials, its
own polynomials and requests, the split of its rank and the split of every
premise difference. -/
def checkRules (key : OracleCircuit) : Bool :=
  rules.all fun rule =>
    match key.circuit.airs[rule.header.air]? with
    | none => false
    | some a => rule.matches a

/-- The two rule AIRs, the only providers of the EtaFields and
ParameterPairs buses with their requirements, and a rank split enabled by
the multiplicity of every provider on the four ranked helper buses that the
rule rows request: IndData (84), CtorData (85), EtaFields (89) and
ParameterPairs (156). -/
def checkInventory (key : OracleCircuit) : Bool :=
  checkRules key &&
  Projection.checkMembers key 89 fields && Projection.checkRanked key 89 &&
  Projection.checkMembers key 156 pairs && Projection.checkRanked key 156 &&
  Projection.checkRanked key 84 && Projection.checkRanked key 85

#guard Generated.candidateCircuit.any checkInventory

/- Controls on the same fixture. The check fails once AIR 197 loses the
product of the gate and the strict flag, a loose-bound constraint, the
guard against a theorem head, the tag of the constructor head, the
universe arguments of the family head, the arity link, the gate bit of the
optional type comparison, one of its helper or Normal requests or a limb of
a premise difference; once AIR 200 loses the arity link, the lambda test,
a product of the Check gate, the Check request, the guard against a
definition head on the right, its IndData request or a Normal request;
once a helper row loses its empty tag, its exact gate, the forced identity
of an exact field, the index of the projection, an entry link, a
comparison, a prefix request or a limb of its own rank; once an AIR is
moved; and once another row provides on a helper bus. -/
def checkMutations (key : OracleCircuit) : Bool :=
  let edit (id : Nat) (f : Air → Air) : OracleCircuit :=
    { key with circuit := { key.circuit with
        airs := key.circuit.airs.map fun a => if a.id == id then f a else a } }
  let dropZero (id : Nat) (e : Swirl.Expr) : OracleCircuit :=
    edit id fun a => { a with zeros := a.zeros.erase e }
  let dropRead (id : Nat) (it : Interaction) : OracleCircuit :=
    edit id fun a => { a with interactions := a.interactions.erase it }
  checkInventory key &&
  !checkInventory (dropZero 197 (.sub (.mul (c 0) (c 156)) (c 176))) &&
  !checkInventory (dropZero 197 (guardedZero 0 (c 56))) &&
  !checkInventory (dropZero 197 (guardedZero 179 (c 205))) &&
  !checkInventory (dropZero 197 (eq 117 (v 3))) &&
  !checkInventory (dropZero 197 (eq 96 (c 165))) &&
  !checkInventory (dropZero 197 (eq 169 (c 62))) &&
  !checkInventory (dropZero 197 (.mul (c 236) (.add (v (-1)) (c 236)))) &&
  !checkInventory (dropRead 197 ⟨89, [c 60, c 19, c 109, v 0, c 240], c 0, 1⟩) &&
  !checkInventory (dropRead 197 (request 156 0 [149,102,225])) &&
  !checkInventory (dropRead 197 ⟨86, [c 125, c 60, v 0], c 0, 1⟩) &&
  !checkInventory (dropRead 197 (normal 51 2 246)) &&
  !checkInventory (dropRead 197 structLeft.slot) &&
  !checkInventory (dropRead 197 ⟨124, [c 242], c 0, 1⟩) &&
  !checkInventory (dropRead 197 ⟨0, [c 226], c 0, 1⟩) &&
  !checkInventory (dropZero 200 (eq 80 (c 217))) &&
  !checkInventory (dropZero 200 (tagTest 0 54 5 237 238)) &&
  !checkInventory (dropZero 200 (.sub (.mul (c 237) (c 239)) (c 241))) &&
  !checkInventory (dropZero 200 (.sub (.mul (c 0) (c 241)) (c 242))) &&
  !checkInventory (dropZero 200 (guardedZero 186 (c 210))) &&
  !checkInventory (dropRead 200 ⟨18, [c 53, c 10, c 243], c 242, 1⟩) &&
  !checkInventory (dropRead 200 ⟨84, [c 78, c 142, v 0, v 1, v 0, c 228], c 0, 1⟩) &&
  !checkInventory (dropRead 200 (normal 28 2 252)) &&
  !checkInventory (dropRead 200 ⟨124, [c 245], c 242, 1⟩) &&
  !checkInventory (dropZero 195 (.mul (c 0) (c 38))) &&
  !checkInventory (dropRead 195 ⟨0, [c 45], c 0, 1⟩) &&
  !checkInventory (dropZero 196 (.sub (.mul (c 0) (c 34)) (c 77))) &&
  !checkInventory (dropZero 196 (.mul (c 77) (.sub (c 51) (c 60)))) &&
  !checkInventory (dropZero 196 (.mul (c 0) (.sub (c 54) (c 48)))) &&
  !checkInventory (dropZero 196 (.mul (c 0) (.sub (c 40) (c 60)))) &&
  !checkInventory (dropRead 196 ⟨21, [c 51, c 60, v 1, c 81], c 80, 1⟩) &&
  !checkInventory (dropRead 196 ⟨89, [c 10, c 1, c 44, c 34, c 74], c 0, 1⟩) &&
  !checkInventory (dropRead 196 ⟨124, [c 71], c 0, 1⟩) &&
  !checkInventory (dropZero 181 (.mul (c 0) (c 9))) &&
  !checkInventory (dropZero 182 (.mul (c 0) (.sub (c 43) (c 24)))) &&
  !checkInventory (dropRead 182 ⟨21, [c 1, c 24, v 0, c 58], c 57, 1⟩) &&
  !checkInventory (dropRead 182 ⟨156, [c 10, c 33, c 52], c 0, 1⟩) &&
  !checkInventory (dropRead 182 ⟨0, [c 59], c 57, 1⟩) &&
  !checkInventory (edit 197 fun a => { a with id := 198 }) &&
  !checkInventory (edit 182 fun a => { a with id := 181 }) &&
  !checkInventory (edit 197 fun a => { a with interactions :=
    ⟨89, [c 60, c 19, c 109, v 0, c 240], .neg (c 249), 0⟩ :: a.interactions }) &&
  !checkInventory (edit 200 fun a => { a with interactions :=
    ⟨156, [c 138, c 138, c 148], .neg (c 258), 0⟩ :: a.interactions })

#guard Generated.candidateCircuit.any checkMutations

variable {key : OracleCircuit}

theorem rules_checked (inventory : checkInventory key = true) : checkRules key = true := by
  simp only [checkInventory, Bool.and_eq_true] at inventory
  exact inventory.1.1.1.1.1.1

theorem fields_checked (inventory : checkInventory key = true) :
    Projection.checkMembers key 89 fields = true ∧ Projection.checkRanked key 89 = true := by
  simp only [checkInventory, Bool.and_eq_true] at inventory
  exact ⟨inventory.1.1.1.1.1.2, inventory.1.1.1.1.2⟩

theorem pairs_checked (inventory : checkInventory key = true) :
    Projection.checkMembers key 156 pairs = true ∧ Projection.checkRanked key 156 = true := by
  simp only [checkInventory, Bool.and_eq_true] at inventory
  exact ⟨inventory.1.1.1.2, inventory.1.1.2⟩

theorem data_checked (inventory : checkInventory key = true) :
    Projection.checkRanked key 84 = true ∧ Projection.checkRanked key 85 = true := by
  simp only [checkInventory, Bool.and_eq_true] at inventory
  exact ⟨inventory.1.2, inventory.2⟩

theorem matches_at {rule : Equality.Rule} {a : Air}
    (checked : checkRules key = true) (listed : rule ∈ rules)
    (air : key.circuit.airs[rule.header.air]? = some a) : rule.matches a = true := by
  have present := List.all_eq_true.mp checked rule listed
  simpa only [air] using present

/-- Every routed provider on a listed rule AIR has the header's layout. -/
theorem provides {rule : Equality.Rule} {route : Route} (listed : rule ∈ rules)
    (routed : route ∈ routes) (air : route.air = rule.header.air) :
    rule.header.Provides route := by
  have mem : route ∈ routes.filter (fun t => t.air == rule.header.air) :=
    List.mem_filter.mpr ⟨routed, beq_iff_eq.mpr air⟩
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl
  · change route ∈ [_, _] at mem
    rcases List.mem_cons.mp mem with rfl | last
    · exact .inl ⟨rfl, rfl⟩
    · obtain rfl := List.mem_singleton.mp last
      exact .inr ⟨rfl, rfl⟩
  · change route ∈ [_, _] at mem
    rcases List.mem_cons.mp mem with rfl | last
    · exact .inl ⟨rfl, rfl⟩
    · obtain rfl := List.mem_singleton.mp last
      exact .inr ⟨rfl, rfl⟩

end VLean.K.Judgment.StructureEq
