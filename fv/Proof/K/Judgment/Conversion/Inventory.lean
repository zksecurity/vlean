import Proof.K.Judgment.Equality.Premises

/-! The row constraints used for function eta, proof irrelevance and
projection comparison. Columns follow `Rule::equality` in
`crates/vlean-circuit/src/rule.rs`. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Conversion

open Swirl JudgmentRouting Equality
open Point (guardedZero record)

local notation "c" => Swirl.Expr.cur
local notation "v" => Swirl.Expr.lit

def zeroTestBack (gate : Nat) (value : Swirl.Expr) (bit inverse : Nat) : Swirl.Expr :=
  guardedZero gate (.sub (.mul value (c inverse)) (.add (v 1) (.mul (c bit) (v (-1)))))

def tagTest (gate tag : Nat) (kind : F) (bit inverse : Nat) : Swirl.Expr :=
  zeroTestBack gate (.add (v (-kind)) (c tag)) bit inverse

def request (bus gate : Nat) (message : List Nat) : Interaction :=
  ⟨bus, message.map c, c gate, 1⟩

def normal (term : Nat) (stage : F) (rank : Nat) : Interaction :=
  ⟨155, [c term, v stage, c rank], c 0, 1⟩

def eta : Rule where
  header := ⟨178, 64, 83, 133, 159, 154, 155, 156⟩
  zeros :=
    [guardedZero 0 (c 69), guardedZero 0 (c 88),
     eq 65 (v 5), eq 66 (c 1), eq 67 (c 115),
     eq 38 (v 6), eq 39 (c 10), eq 40 (c 19),
     eq 146 (v 1), eq 147 (c 80), eq 148 (c 1),
     guardedZero 0 (c 109), eq 74 (v 1), eq 75 (c 108), eq 76 (c 145),
     eq 137 (v 4), eq 138 (c 83), eq 139 (c 145),
     tagTest 0 84 5 190 191, guardedZero 0 (c 190),
     tagTest 0 100 3 160 161, .sub (.mul (c 0) (c 160)) (c 162),
     tagTest 162 163 1 186 187, guardedZero 162 (c 186),
     tagTest 162 163 2 188 189, guardedZero 162 (c 188)] ++
    optional 28 37 195 197 ++ optional 1 10 201 203 ++
    optional 46 55 214 216 ++ optional 124 136 220 222
  reads :=
    [record 3 64 9, record 3 83 9, record 3 37 9, record 3 145 9, record 3 136 9,
     record 3 99 9, record 5 108 7, record 5 73 7,
     request 15 0 [83,99,92], ⟨7, (c 101) :: (List.range' 163 23).map c, c 162, 1⟩,
     request 19 0 [83,28,192], request 20 197 [28,37,198],
     request 21 203 [1,10,159,204],
     ⟨10, [c 115, c 73, v 0, c 124], c 0, 1⟩,
     ⟨10, [c 19, c 73, v 0, c 55], c 0, 1⟩,
     request 18 0 [124,46,211], ⟨21, [c 46, c 55, v 0, c 217], c 216, 1⟩,
     request 21 222 [124,136,159,223], normal 83 2 226]
  splits :=
    [childSplit 0 154 192 193 194, childSplit 197 154 198 199 200,
     childSplit 203 154 204 205 206, childSplit 0 154 211 212 213,
     childSplit 216 154 217 218 219, childSplit 222 154 223 224 225,
     slack 80 70 207 208, slack 80 89 209 210]

def irrel : Rule where
  header := ⟨179, 28, 37, 62, 70, 65, 66, 67⟩
  zeros :=
    [guardedZero 0 (c 33), guardedZero 0 (c 42), eq 54 (v 2), eq 55 (c 46), eq 51 (v 1),
     tagTest 0 29 5 71 72, tagTest 0 38 5 73 74, guardedZero 0 (.mul (c 71) (c 73)),
     tagTest 0 29 6 75 76, tagTest 0 38 6 77 78, guardedZero 0 (.mul (c 75) (c 77))] ++
    optional 19 53 85 87 ++ optional 1 10 94 96
  reads :=
    [record 3 28 9, record 3 37 9, record 3 53 9, record 4 46 7,
     request 19 0 [28,1,79], request 19 0 [1,19,82], request 20 87 [19,53,88],
     request 19 0 [37,10,91], request 21 96 [1,10,70,97], normal 28 1 100, normal 37 1 103]
  splits :=
    [childSplit 0 65 79 80 81, childSplit 0 65 82 83 84, childSplit 87 65 88 89 90,
     childSplit 0 65 91 92 93, childSplit 96 65 97 98 99]

def proj : Rule where
  header := ⟨180, 1, 10, 46, 72, 67, 68, 69⟩
  zeros :=
    [guardedZero 0 (c 6), guardedZero 0 (c 15),
     eq 2 (v 8), eq 3 (c 19), eq 4 (c 43), eq 5 (c 49),
     eq 11 (v 8), eq 12 (c 19), eq 13 (c 43), eq 14 (c 58)] ++ optional 49 58 73 75
  reads :=
    [record 3 1 9, record 3 10 9, request 21 75 [49,58,72,76], normal 1 1 79, normal 10 1 82]
  splits := [childSplit 75 67 76 77 78]

def rules : List Rule := [eta, irrel, proj]

/-- Check each required polynomial, request and rank split at its AIR. -/
def checkInventory (key : OracleCircuit) : Bool :=
  rules.all fun rule =>
    match key.circuit.airs[rule.header.air]? with
    | none => false
    | some a => rule.matches a

theorem matches_at {key : OracleCircuit} {rule : Rule} {a : Air}
    (checked : checkInventory key = true) (listed : rule ∈ rules)
    (air : key.circuit.airs[rule.header.air]? = some a) : rule.matches a = true := by
  have present := List.all_eq_true.mp checked rule listed
  simpa only [air] using present

theorem provides {rule : Rule} {route : Route} (listed : rule ∈ rules)
    (routed : route ∈ routes) (air : route.air = rule.header.air) :
    rule.header.Provides route := by
  have mem : route ∈ routes.filter (fun t => t.air == rule.header.air) := List.mem_filter.mpr ⟨routed, beq_iff_eq.mpr air⟩
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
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
  · change route ∈ [_, _] at mem
    rcases List.mem_cons.mp mem with rfl | last
    · exact .inl ⟨rfl, rfl⟩
    · obtain rfl := List.mem_singleton.mp last
      exact .inr ⟨rfl, rfl⟩

end VLean.K.Judgment.Conversion
