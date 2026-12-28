import Proof.EndToEnd.Selection.Pins.Declaration
import Proof.EndToEnd.Selection.Pins.Eval
import Proof.EndToEnd.Selection.Pins.Rename

/-! The address of a declaration outside inductive blocks is the value of its
symbolic code. A declaration that matches a published one has the same code,
because the code does not see the names of the level parameters. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder.Pin
open ConLeche
open private build_bind_iff from Proof.EndToEnd.EncodingSchedule
open private matchesDeclaration from Proof.EndToEnd.Encoder
open private obj_code from Proof.EndToEnd.Selection.Pins.Eval

variable {log : J0.Log} {h : Hash} {names : Table} {ds : Array Digest}
    {s f : Schedule} {a i : Ref} {prior : Addresses} {d expected : Declaration}

/-! ## The value of the code -/

private theorem name_type_value {cv : ConstantVal} {n t : Ref} {mid : Schedule}
    (faithful : Faithful log h) (named : NamesAt h names [] ds prior)
    (nameRun : (nameHash cv.name).run s = some (n, mid))
    (typeRun : (termHash ⟨prior, []⟩ cv).run mid = some (t, f)) (done : Logged log ds f) :
    Logged log ds s ∧ digestAt ds n = (name cv.name).value h names ∧
      digestAt ds t = (type [] [] cv).value h names := by
  obtain ⟨mid, ty⟩ := type_value (mode := ⟨prior, []⟩) faithful named typeRun done
  obtain ⟨before, nm⟩ := name_value faithful nameRun mid
  exact ⟨before, nm, ty⟩

/-- The digest emitted for a declaration is the value of its code. -/
theorem point_value (faithful : Faithful log h) (named : NamesAt h names [] ds prior)
    (run : (simpleHashes prior d).run s = some ((a, i), f)) (done : Logged log ds f) :
    Logged log ds s ∧ digestAt ds a = (point d).value h names := by
  cases d with
  | indDecl => rw [simpleHashes] at run; cases run
  | axiomDecl cv =>
    rw [simpleHashes] at run
    obtain ⟨⟨_, _⟩, _, pre, rest⟩ := build_bind_iff.mp run
    obtain ⟨_, _, nameRun, pre⟩ := build_bind_iff.mp pre
    obtain ⟨_, _, typeRun, pre⟩ := build_bind_iff.mp pre
    obtain ⟨_, _, node, last⟩ := build_bind_iff.mp pre
    obtain ⟨eq, rfl⟩ := Prod.mk.inj (Option.some.inj last)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    obtain ⟨_, _, append, rest⟩ := build_bind_iff.mp rest
    obtain ⟨_, _, info, last⟩ := build_bind_iff.mp rest
    obtain ⟨eq, rfl⟩ := Prod.mk.inj (Option.some.inj last)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    obtain ⟨mid, _⟩ := obj_value faithful info done
    obtain ⟨mid, eq⟩ := obj_code faithful (build_bind_iff.mpr ⟨_, _, node, append⟩) mid
    obtain ⟨before, nm, ty⟩ := name_type_value faithful named nameRun typeRun mid
    exact ⟨before, eq (congrArg₂ (fun d e => [d, e]) nm ty)⟩
  | thmDecl cv _ =>
    rw [simpleHashes, theoremHashes] at run
    obtain ⟨_, _, nameRun, rest⟩ := build_bind_iff.mp run
    obtain ⟨_, _, typeRun, rest⟩ := build_bind_iff.mp rest
    obtain ⟨_, _, node, rest⟩ := build_bind_iff.mp rest
    obtain ⟨_, _, info, last⟩ := build_bind_iff.mp rest
    obtain ⟨eq, rfl⟩ := Prod.mk.inj (Option.some.inj last)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    obtain ⟨mid, _⟩ := obj_value faithful info done
    obtain ⟨mid, eq⟩ := obj_code faithful node mid
    obtain ⟨before, nm, ty⟩ := name_type_value faithful named nameRun typeRun mid
    exact ⟨before, eq (congrArg₂ (fun d e => [d, e]) nm ty)⟩
  | defnDecl cv v _ | opaqueDecl cv v =>
    rw [simpleHashes] at run
    obtain ⟨_, _, nameRun, rest⟩ := build_bind_iff.mp run
    obtain ⟨_, _, typeRun, rest⟩ := build_bind_iff.mp rest
    obtain ⟨_, _, values, rest⟩ := build_bind_iff.mp rest
    simp only [Option.toList_some, List.mapM_cons, List.mapM_nil] at values
    obtain ⟨_, _, valueRun, last⟩ := build_bind_iff.mp values
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj last)
    obtain ⟨_, _, node, rest⟩ := build_bind_iff.mp rest
    obtain ⟨_, _, info, last⟩ := build_bind_iff.mp rest
    obtain ⟨eq, rfl⟩ := Prod.mk.inj (Option.some.inj last)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    obtain ⟨mid, _⟩ := obj_value faithful info done
    obtain ⟨mid, eq⟩ := obj_code faithful node mid
    obtain ⟨mid, val⟩ := expr_value (mode := ⟨prior, []⟩) faithful named valueRun mid
    obtain ⟨before, nm, ty⟩ := name_type_value faithful named nameRun typeRun mid
    exact ⟨before, eq (congrArg₂ List.cons nm (congrArg₂ (fun d e => [d, e]) ty val))⟩
  | quotDecl k cv =>
    rw [simpleHashes] at run
    obtain ⟨_, _, req, rest⟩ := build_bind_iff.mp run
    obtain ⟨_, rfl⟩ := built_require req
    obtain ⟨_, _, lookup, tail⟩ := build_bind_iff.mp rest
    obtain ⟨hit, rfl⟩ := built_option lookup
    obtain ⟨_, _, typeRun, rest⟩ := build_bind_iff.mp tail
    obtain ⟨_, _, package, rest⟩ := build_bind_iff.mp rest
    obtain ⟨_, _, node, rest⟩ := build_bind_iff.mp rest
    obtain ⟨_, _, info, last⟩ := build_bind_iff.mp rest
    obtain ⟨eq, rfl⟩ := Prod.mk.inj (Option.some.inj last)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    obtain ⟨mid, _⟩ := obj_value faithful info done
    obtain ⟨mid, outer⟩ := obj_code faithful node mid
    obtain ⟨mid, inner⟩ := obj_code (args := [.external eqName]) faithful package mid
    obtain ⟨before, _⟩ := type_value (mode := ⟨prior, []⟩) faithful named typeRun mid
    exact ⟨before, outer (congrArg (fun d => [d])
      (inner (congrArg (fun d => [d]) (named _ _ hit))))⟩

/-! ## Matching declarations -/

/-- The encoder checks that the level parameters of a type are distinct. -/
theorem termHash_nodup {mode : TermMode} {cv : ConstantVal}
    (run : (termHash mode cv).run s = some (i, f)) : cv.levelParams.Nodup := by
  obtain ⟨_, _, req, _⟩ := build_bind_iff.mp run
  exact of_decide_eq_true (built_require req).1

private theorem simple_atLps {tag : Nat} {cv pin : ConstantVal} {vs ws : List ConLeche.Expr}
    (nd : cv.levelParams.Nodup) (matches_ : matchesConstant cv pin = true)
    (values : vs = ws.map
      (·.instantiateLevelParams pin.levelParams (cv.levelParams.map ConLeche.Level.param)))
    (ok : (simple tag pin ws).good = true) : simple tag cv vs = simple tag pin ws := by
  obtain ⟨len, same⟩ := Bool.and_eq_true_iff.mp matches_
  have len : cv.levelParams.length = pin.levelParams.length := beq_iff_eq.mp len
  have same : cv = pin.atLps cv.levelParams := of_decide_eq_true same
  have nm : cv.name = pin.name := (congrArg ConstantVal.name same).trans rfl
  simp only [simple, obj_good, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, List.all_map, List.all_eq_true] at ok
  have ty : type [] [] cv = type [] [] pin := by
    rw [same]
    exact type_atLps nd len ok.1.2
  have vals : vs.map (expr [] [] cv.levelParams) = ws.map (expr [] [] pin.levelParams) := by
    rw [values, List.map_map]
    exact List.map_congr_left fun w mem => expr_atLps nd len (ok.2 w mem)
  rw [simple, simple, len, nm, ty, vals]

/-- A declaration that the encoder accepts and that matches a published
declaration has the code of the published one. -/
theorem point_matched (matches_ : matchesDeclaration d expected = true)
    (ok : (point expected).good = true)
    (run : (simpleHashes prior d).run s = some ((a, i), f)) : point d = point expected := by
  unfold matchesDeclaration at matches_
  split at matches_
  · rfl
  · rw [simpleHashes] at run
    obtain ⟨_, _, pre, _⟩ := build_bind_iff.mp run
    obtain ⟨_, _, _, pre⟩ := build_bind_iff.mp pre
    obtain ⟨_, _, typeRun, _⟩ := build_bind_iff.mp pre
    exact simple_atLps (termHash_nodup typeRun) matches_ rfl ok
  · rw [simpleHashes, theoremHashes] at run
    obtain ⟨_, _, _, rest⟩ := build_bind_iff.mp run
    obtain ⟨_, _, typeRun, _⟩ := build_bind_iff.mp rest
    exact simple_atLps (termHash_nodup typeRun) matches_ rfl ok
  all_goals first
    | cases matches_
    | rw [simpleHashes] at run
      obtain ⟨_, _, _, rest⟩ := build_bind_iff.mp run
      obtain ⟨_, _, typeRun, _⟩ := build_bind_iff.mp rest
      obtain ⟨const, value⟩ := Bool.and_eq_true_iff.mp matches_
      have value := beq_iff_eq.mp value
      refine simple_atLps (termHash_nodup typeRun) const ?_ ok
      rw [value]
      rfl
    | rw [point, point, beq_iff_eq.mp (Bool.and_eq_true_iff.mp matches_).1]

end VLean.EndToEnd.Encoder.Pin
