import Proof.EndToEnd.Selection.PinClosure
import Proof.EndToEnd.Readback.Fixed.Member.Spelling

/-! Symbolic preimages of consumer terms. An external constant stays a name
until its address is supplied. Relative addresses are computed in the block
that owns the term. The `invalid` branch records a missing level parameter. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder.Pin
open ConLeche
open J0.Encoding (unpack)
open private limbs digits codePoints from Proof.EndToEnd.Encoder.Term

inductive Code where
  | word (block : J0.Digest)
  | external (name : Name)
  | pair (left right : Code)
  | invalid

abbrev Hash := J0.Digest → J0.Digest → J0.Digest
abbrev Table := Name → J0.Digest
abbrev Local := List (Name × Code)
abbrev SelfTypes := List (Name × Nat × Nat)

def Code.value (h : Hash) (names : Table) : Code → J0.Digest
  | .word b => b
  | .external n => names n
  | .pair l r => h (l.value h names) (r.value h names)
  | .invalid => J0.zero

def Code.good : Code → Bool
  | .word _ | .external _ => true
  | .pair a b => a.good && b.good
  | .invalid => false

def Faithful (log : J0.Log) (h : Hash) : Prop :=
  ∀ x y z, J0.Absorb log x [y] z → h x y = z

def NamesAt (h : Hash) (names : Table) (local_ : Local)
    (ds : Array Digest) (addresses : Addresses) : Prop :=
  ∀ n a, addresses.lookup n = some a →
    digestAt ds a.digest = ((local_.lookup n).getD (.external n)).value h names

def chain (fields : List Code) : Code :=
  fields.foldl Code.pair (.word J0.zero)

def obj (tag : Nat) (fields : List Nat := []) (args : List Code := []) : Code :=
  chain (.word (unpack (limbs (tag :: fields))) :: args)

def pack (tag : Nat) (xs : List Nat) (initial : List Code := []) : Code :=
  obj tag (xs.length :: xs.take 6) (initial ++
    (trailingBlocks (((xs.drop 6).length + 7) / 8) (xs.drop 6)).map Code.word)

def name : Name → Code
  | .anonymous => obj 32
  | .str p s => pack 33 (codePoints s) [name p]
  | .num p k => pack 34 (digits k) [name p]

def level (ps : List Name) : ConLeche.Level → Code
  | .zero => obj 1
  | .succ u => obj 2 [] [level ps u]
  | .max u v => obj 3 [] [level ps u, level ps v]
  | .imax u v => obj 4 [] [level ps u, level ps v]
  | .param n => match ps.idxOf? n with
    | some i => obj 5 [i]
    | none => .invalid

def levels (ps : List Name) (us : List ConLeche.Level) : Code :=
  obj 6 [us.length] (us.map (level ps))

def ref (local_ : Local) (n : Name) : Code :=
  (local_.lookup n).getD (.external n)

def expr (local_ : Local) (self : SelfTypes) (ps : List Name) : ConLeche.Expr → Code
  | .bvar i => obj 16 [i]
  | .fvar .. => .invalid
  | .sort u => obj 17 [] [level ps u]
  | .const n us =>
    match self.lookup n with
    | some (i, _) => obj 26 [i] [levels ps us]
    | none => obj 18 [] [ref local_ n, levels ps us]
  | .app a b => obj 19 [] [expr local_ self ps a, expr local_ self ps b]
  | .lam a b => obj 20 [] [expr local_ self ps a, expr local_ self ps b]
  | .forallE a b => obj 21 [] [expr local_ self ps a, expr local_ self ps b]
  | .letE t v b => obj 22 [] [expr local_ self ps t, expr local_ self ps v, expr local_ self ps b]
  | .proj n i e => obj 23 [i] [ref local_ n, expr local_ self ps e]
  | .lit (.natVal n) => pack 24 (digits n)
  | .lit (.strVal s) => pack 25 (codePoints s)

def type (local_ : Local) (self : SelfTypes) (cv : ConstantVal) : Code :=
  expr local_ self cv.levelParams cv.type

end VLean.EndToEnd.Encoder.Pin
