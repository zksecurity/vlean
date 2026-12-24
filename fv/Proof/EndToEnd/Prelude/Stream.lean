import Proof.EndToEnd.Prelude.Values
import Proof.TermAdmission.StructuralPrelude
import Spec.StringCertificate.Accepted

/-! The declarations of the string certificate, and the environment in front
of each. The names `decl_i` and `env_i` count declarations in stream order.
Every environment shares its tail with the one before. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Prelude
open ConLeche VLean.TermAdmission Lean Meta Elab Command

/-- The pinned certificates the prelude is checked with. -/
def pins : List NatOpPinSet := [ArithmeticCertificateData.pin]

/-- The certificate's declarations. -/
def stream : List ConLeche.Declaration :=
  (ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).toList

namespace Stream

/-- A quoted value with shared subterms and literal numerals. -/
def quoteShared {α : Type} [ToExpr α] (a : α) : Lean.Expr :=
  ShareCommon.shareCommon' <| (toExpr a).replace fun e =>
    if e.isAppOfArity ``OfNat.ofNat 3 then some (e.getArg! 1) else .none

def nameAt (kind : String) (i : Nat) : Lean.Name :=
  `VLean.EndToEnd.Prelude.Stream ++ .mkSimple s!"{kind}_{i}"

def define (name : Lean.Name) (type value : Lean.Expr) : MetaM Unit :=
  addDecl <| .defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }

private def consOnto {α : Type} [ToExpr α] (new : List α) (tail : Lean.Expr) : Lean.Expr :=
  new.foldr (fun a t => mkApp3 (mkConst ``List.cons [0]) (toTypeExpr α) (quoteShared a) t) tail

/-- Declares `decl_i`, and `consts_i`, `tables_i` and `env_i` for the
environment that the first `i` declarations install. -/
elab "declare_stream" : command => liftTermElabM do
  let consts := mkApp (mkConst ``List [0]) (mkConst ``ConLeche.ConstantInfo)
  let tables := mkApp (mkConst ``List [0]) (mkConst ``ConLeche.ProjTable)
  let env (i : Nat) (E old : Env) : MetaM Unit := do
    let tail (kind : String) (type : Lean.Expr) := if i = 0 then
      mkApp (mkConst ``List.nil [0]) type.appArg! else mkConst (nameAt kind (i - 1))
    define (nameAt "consts" i) consts
      (consOnto (E.consts.take (E.consts.length - old.consts.length)) (tail "consts" consts))
    define (nameAt "tables" i) tables
      (consOnto (E.tables.take (E.tables.length - old.tables.length)) (tail "tables" tables))
    define (nameAt "env" i) (mkConst ``ConLeche.Env) <|
      mkApp2 (mkConst ``ConLeche.Env.mk) (mkConst (nameAt "consts" i)) (mkConst (nameAt "tables" i))
  let mut E := Env.empty
  env 0 E E
  for d in stream, i in [0:stream.length] do
    define (nameAt "decl" i) (mkConst ``ConLeche.Declaration) (quoteShared d)
    let next := streamEnv [d] E
    env (i + 1) next E
    E := next

set_option maxRecDepth 100000 in
declare_stream

end Stream
end VLean.EndToEnd.Prelude
