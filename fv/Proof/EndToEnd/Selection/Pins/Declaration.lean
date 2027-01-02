import Proof.EndToEnd.Selection.Pins.Code

/-! Address preimages of reference declarations. Each member's address
uses the same two roots. A self-reference in the structural description
uses the former number, while one in the interface uses its coordinates. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder.Pin
open ConLeche
open private BlockShape.members BlockShape.numIndices from Proof.EndToEnd.Encoder.Declaration

def arity (b : BlockShape) : Nat :=
  (b.formers.head?.map (·.cv.levelParams.length)).getD 0

def selfTypes (b : BlockShape) : SelfTypes :=
  b.formers.map fun m => (m.cv.name, m.i, arity b)

def relative (b : BlockShape) : Local :=
  (BlockShape.members b).map fun m => (m.cv.name, obj 60 m.fields)

def spec (self : SelfTypes) (m : Member) (cs : List Member) : Code :=
  obj 53 [cs.length] ([name m.cv.name, type [] self m.cv] ++
    cs.flatMap fun c => [name c.cv.name, type [] self c.cv])

def structural (b : BlockShape) : Code :=
  let specs := (b.formers.zip b.constructors).map fun (m, cs) => spec (selfTypes b) m cs
  obj 52 [arity b, b.params, specs.length] specs

def rule (local_ : Local) (ps : List Name) (r : RecRule) : Code :=
  obj 71 [r.nfields] [ref local_ r.ctor, expr local_ [] ps r.rhs]

def info (b : BlockShape) (m : Member) : Code :=
  let u := m.cv.levelParams.length
  let fields := [name m.cv.name, type (relative b) [] m.cv]
  match m.record with
  | .indInfo .. =>
    obj 68 [u, b.params, (BlockShape.numIndices b m.i).getD 0,
      (b.constructors[m.i]?.getD []).length, b.isRec.toNat] fields
  | .ctorInfo _ np nf _ => obj 69 [u, np, nf] fields
  | .recInfo _ major pre k rs =>
    obj 70 [u, b.params, major - pre, b.recursors.length, b.minors, k.toNat, rs.length]
      (fields ++ rs.map (rule (relative b) m.cv.levelParams))
  | _ => .invalid

def interface (b : BlockShape) : Code :=
  obj 61 [(BlockShape.members b).length] ((BlockShape.members b).map fun m => obj 59 m.fields [info b m])

def bound (b : BlockShape) : Code :=
  obj 58 [] [structural b, interface b]

def member (b : BlockShape) (m : Member) : Code :=
  obj 54 (addressFields ++ m.fields) [bound b]

def simple (tag : Nat) (cv : ConstantVal) (vs : List ConLeche.Expr) : Code :=
  obj tag (addressFields ++ [cv.levelParams.length])
    ([name cv.name, type [] [] cv] ++ vs.map (expr [] [] cv.levelParams))

def point : Declaration → Code
  | .axiomDecl cv => simple 48 cv []
  | .defnDecl cv v _ => simple 49 cv [v]
  | .thmDecl cv _ => simple 50 cv []
  | .opaqueDecl cv v => simple 51 cv [v]
  | .quotDecl k _ => obj 56 (addressFields ++ [k.slot]) [obj 55 [] [.external eqName]]
  | .indDecl .. => .invalid

def addresses (d : Declaration) : Local :=
  match d with
  | .indDecl cs np =>
    match inspectBlock cs np with
    | some b => (BlockShape.members b).map fun m => (m.cv.name, member b m)
    | none => []
  | .axiomDecl cv | .defnDecl cv .. | .thmDecl cv _ | .opaqueDecl cv _ | .quotDecl _ cv =>
    [(cv.name, point d)]

end VLean.EndToEnd.Encoder.Pin
