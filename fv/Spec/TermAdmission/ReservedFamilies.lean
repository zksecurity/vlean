/- The singleton block identities used by reserved family members in Lean 4.36.0.
The ordered former and constructors determine the roles and ordinals. Recursor
types, equations, field counts and elimination flags are not fields of this
identity; the circuit's member address binds them as well
(rule/inductive.rs:362–378), so the circuit's address pin admits fewer blocks
than this identity does. verify.py compares the
identity fields against the reference exports. -/
import ConLeche.Kernel.Basis.Names
import ConLeche.Kernel.CoreDefs

set_option autoImplicit false
namespace VLean.Core.Admission.Reserved

/-- Every reserved family in this table has a single former. Names in the
level parameter list stand for positions, shared by all entries of the block. -/
structure FamilyIdentity where
  levelParams : List ConLeche.Name
  numParams : Nat
  former : ConLeche.Name × ConLeche.Expr
  constructors : List (ConLeche.Name × ConLeche.Expr)
  deriving BEq

/-- Eq, Nat, Bool and List have no external references in their identity.
Char depends directly on UInt32 and UInt32.isValidChar. String depends on
ByteArray and ByteArray.IsValidUTF8. Matching those last two blocks requires
authenticating the external dependencies first using the generated records. -/
def familyRecord (name : ConLeche.Name) : Option FamilyIdentity :=
  let root := ConLeche.Name.str .anonymous
  let u := root "u"
  let l := ConLeche.Level.param u
  let type := ConLeche.Expr.sort (.succ .zero)
  let self := ConLeche.Expr.const name []
  let poly := ConLeche.Expr.const name [l]
  let x := ConLeche.Expr.bvar 0
  let y := ConLeche.Expr.bvar 1
  let z := ConLeche.Expr.bvar 2
  if name = ConLeche.eqName then
    let a := ConLeche.Expr.sort l
    some ⟨[u],2,(name,.forallE a (.forallE x (.forallE y (.sort .zero)))),
      [(name.str "refl",.forallE a (.forallE x (.app (.app (.app poly y) x) x)))]⟩
  else if name = ConLeche.natName then
    some ⟨[],0,(name,type),[(ConLeche.natZeroName,self),(ConLeche.natSuccName,.forallE self self)]⟩
  else if name = ConLeche.boolName then
    some ⟨[],0,(name,type),[(ConLeche.boolFalseName,self),(ConLeche.boolTrueName,self)]⟩
  else if name = ConLeche.listName then
    let a := ConLeche.Expr.sort (.succ l)
    some ⟨[u],1,(name,.forallE a a),
      [(ConLeche.listNilName,.forallE a (.app poly x)),
       (ConLeche.listConsName,.forallE a (.forallE x (.forallE (.app poly y) (.app poly z))))]⟩
  else if name = ConLeche.charName then
    let bits := root "UInt32"
    some ⟨[],0,(name,type),[(name.str "mk",
      .forallE (.const bits []) (.forallE (.app (.const (bits.str "isValidChar") []) x) self))]⟩
  else if name = ConLeche.stringName then
    let bytes := root "ByteArray"
    some ⟨[],0,(name,type),[(name.str "ofByteArray",
      .forallE (.const bytes []) (.forallE (.app (.const (bytes.str "IsValidUTF8") []) x) self))]⟩
  else none

end VLean.Core.Admission.Reserved
