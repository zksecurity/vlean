import Lean
open Lean Elab Command

/-- Kernel verdict (`addDeclCore`, i.e. the C++ kernel) for a list of declarations added in order. -/
def tryAdd (label : String) (decls : List Declaration) : CommandElabM Unit := do
  let mut env ← getEnv
  for decl in decls do
    match env.addDeclCore 0 1000 decl none with
    | .ok env' => env := env'
    | .error e =>
        let msg ← liftCoreM (e.toMessageData {}).toString
        logInfo m!"{label}: REJECTED: {(msg.splitOn "\n").head!}"
        return
  logInfo m!"{label}: ACCEPTED"

def one : Level := mkLevelSucc Level.zero
def declB : Declaration := .axiomDecl { name := `B, levelParams := [`w], type := mkSort (mkLevelParam `w), isUnsafe := false }
def declb : Declaration := .axiomDecl { name := `b, levelParams := [`w], type := mkConst `B [mkLevelParam `w], isUnsafe := false }
def arrow (a b : Expr) : Expr := mkForall `x .default a b
-- Every level object is built fresh by `mk` so that no pointer is shared between occurrences.
def spellings : List (String × (Unit → Level)) := [
  ("imax u 1", fun _ => mkLevelIMax (mkLevelParam `u) (mkLevelSucc Level.zero)),
  ("max u 1",  fun _ => mkLevelMax (mkLevelParam `u) (mkLevelSucc Level.zero)),
  ("imax u 0", fun _ => mkLevelIMax (mkLevelParam `u) Level.zero),
  ("imax 1 u", fun _ => mkLevelIMax (mkLevelSucc Level.zero) (mkLevelParam `u)),
  ("max u u",  fun _ => mkLevelMax (mkLevelParam `u) (mkLevelParam `u)),
  ("u",        fun _ => mkLevelParam `u)]
def u : Unit → Level := fun _ => mkLevelParam `u
def res : Unit → Level := fun _ => mkLevelMax (mkLevelSucc Level.zero) (mkLevelParam `u)
def ty (n : Name) (t : Expr) (cs : List Constructor) : InductiveType := { name := n, type := t, ctors := cs }
def ct (n : Name) (t : Expr) : Constructor := { name := n, type := t }
def ind (lps : List Name) (np : Nat) (types : List InductiveType) : Declaration := .inductDecl lps np types false

run_cmd do
  let B := fun (l : Level) => mkConst `B [l]
  for (s, L) in spellings do
    -- field: I.{u} : Sort (max 1 u) | mk : B.{L} → I
    tryAdd s!"field [{s}]" [declB, declb, ind [`u] 0 [ty `I (mkSort (res ()))
      [ct `I.mk (arrow (B (L ())) (mkConst `I [u ()]))]]]
    -- struct-param: I.{u} (α : Sort u) : Sort (max 1 u) | mk : α → B.{L} → I α
    tryAdd s!"struct-param [{s}]" [declB, declb, ind [`u] 1 [ty `I
      (mkForall `α .default (mkSort (u ())) (mkSort (res ())))
      [ct `I.mk (mkForall `α .default (mkSort (u ()))
          (arrow (.bvar 0) (arrow (B (L ())) (mkApp (mkConst `I [u ()]) (.bvar 2)))))]]]
    -- k-like: K.{u} : B.{L} → Prop | mk : K b.{max u 1}
    if s == "imax u 1" || s == "max u 1" then
      tryAdd s!"k-like [{s}]" [declB, declb, ind [`u] 0 [ty `K (arrow (B (L ())) (mkSort Level.zero))
        [ct `K.mk (mkApp (mkConst `K [u ()]) (mkConst `b [mkLevelMax (mkLevelParam `u) (mkLevelSucc Level.zero)]))]]]
    -- small-elim: P.{u} : Prop | a : B.{L} → P | c : P
    tryAdd s!"small-elim [{s}]" [declB, declb, ind [`u] 0 [ty `P (mkSort Level.zero)
      [ct `P.a (arrow (B (L ())) (mkConst `P [u ()])), ct `P.c (mkConst `P [u ()])]]]
    -- indexed-recursive: V.{u} : Nat → Sort (max 1 u) | nil : V 0 | cons : (n : Nat) → B.{L} → V n → V (n+1)
    tryAdd s!"indexed-recursive [{s}]" [declB, declb, ind [`u] 0 [ty `V (arrow (mkConst `Nat) (mkSort (res ())))
      [ct `V.nil (mkApp (mkConst `V [u ()]) (mkConst `Nat.zero)),
       ct `V.cons (mkForall `n .default (mkConst `Nat)
          (arrow (B (L ())) (arrow (mkApp (mkConst `V [u ()]) (.bvar 1))
            (mkApp (mkConst `V [u ()]) (mkApp (mkConst `Nat.succ) (.bvar 2))))))]]]
    -- reflexive-prop: R.{u} : Prop | mk : (B.{L} → R) → R
    tryAdd s!"reflexive-prop [{s}]" [declB, declb, ind [`u] 0 [ty `R (mkSort Level.zero)
      [ct `R.mk (arrow (arrow (B (L ())) (mkConst `R [u ()])) (mkConst `R [u ()]))]]]
