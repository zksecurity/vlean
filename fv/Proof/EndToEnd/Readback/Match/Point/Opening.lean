import Proof.EndToEnd.Readback.Match.Point.Encoded
import Proof.K.Point.Binding

/-! The address preimage of an axiom, a definition, a theorem or an opaque
constant in the submitted context. It commits the universe arity, the type,
and the body of a definition or of an opaque constant. A theorem address
does not commit its proof. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open Swirl CoreSoundness
open K.Expressions (readDigest)
open K.Judgment (references)
open private build_bind_iff from Proof.EndToEnd.EncodingSchedule
open private encodeDeclaration declNames from Proof.EndToEnd.Encoder

/-- The address tag of an ordinary declaration, if it has one. -/
def pointTag : ConLeche.Declaration → Option F
  | .axiomDecl _ => some 48
  | .defnDecl .. => some 49
  | .thmDecl .. => some 50
  | .opaqueDecl .. => some 51
  | _ => none

def pointHeader : ConLeche.Declaration → ConLeche.ConstantVal
  | .axiomDecl cv | .defnDecl cv .. | .thmDecl cv _ | .opaqueDecl cv _ | .quotDecl _ cv => cv
  | .indDecl .. => default

/-- The bodies committed by the address. -/
def pointBodies : ConLeche.Declaration → List ConLeche.Expr
  | .defnDecl _ value _ | .opaqueDecl _ value => [value]
  | _ => []

/-- The fields of an ordinary declaration, read from its address. -/
def PointOpening (log : J0.Log) (slot : J0.Digest → Nat) (names : Names) (tag : F)
    (cv : ConLeche.ConstantVal) (bodies : List ConLeche.Expr) (address : J0.Digest) : Prop :=
  let read := fun d => term (declarationNames names cv.levelParams) id
    (readDigest log (references log slot) d)
  cv.levelParams.Nodup ∧ (ofNat cv.levelParams.length).val = cv.levelParams.length ∧
  ∃ label ty tail, J0.Absorb log J0.zero
      (K.Point.addressHeader tag (ofNat cv.levelParams.length) :: label :: ty :: tail) address ∧
    read ty = cv.type ∧ tail.map read = bodies

variable {log : J0.Log} {s f : Schedule} {ds : Array Digest} {a i : Ref}
    {addresses : Addresses} {slot : J0.Digest → Nat} {names : Names}

private theorem read_type {cv : ConLeche.ConstantVal} {t : Ref} (good : ¬J0.Bad log)
    (named : AddressNames ds addresses slot names)
    (built : (termHash ⟨addresses, []⟩ cv).run s = some (t, f)) (h : Logged log ds f) :
    cv.levelParams.Nodup ∧ term (declarationNames names cv.levelParams) id
      (readDigest log (references log slot) (digestAt ds t)) = cv.type := by
  obtain ⟨_, _, req, run⟩ := build_bind_iff.mp built
  obtain ⟨_, x, read, val⟩ := read_expr good named run h
  exact ⟨of_decide_eq_true (built_require req).1, by rw [read.eq, val]⟩

private theorem axiom_opening {cv : ConLeche.ConstantVal} (good : ¬J0.Bad log)
    (named : AddressNames ds addresses slot names)
    (built : (simpleHashes addresses (.axiomDecl cv)).run s = some ((a, i), f))
    (h : Logged log ds f) : PointOpening log slot names 48 cv [] (digestAt ds a) := by
  rw [simpleHashes] at built
  obtain ⟨⟨ty, obj⟩, middle, pre, tail⟩ := build_bind_iff.mp built
  obtain ⟨n, _, _, tailPre⟩ := build_bind_iff.mp pre
  obtain ⟨t, afterType, typeRun, tailPre⟩ := build_bind_iff.mp tailPre
  obtain ⟨image, beforeAppend, imageRun, returned⟩ := build_bind_iff.mp tailPre
  have eq : ((t, image), beforeAppend) = ((ty, obj), middle) := Option.some.inj returned
  obtain ⟨same, rfl⟩ := Prod.mk.inj eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  obtain ⟨addr, afterAddr, addrRun, tail⟩ := build_bind_iff.mp tail
  obtain ⟨info, last, infoRun, finish⟩ := build_bind_iff.mp tail
  have eq : ((addr, info), last) = ((a, i), f) := Option.some.inj finish
  obtain ⟨same, rfl⟩ := Prod.mk.inj eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  have addrBuilt : (object 48 (addressFields ++ [cv.levelParams.length]) [n, t]).run afterType =
      some (addr, afterAddr) := build_bind_iff.mpr ⟨_, _, imageRun, addrRun⟩
  obtain ⟨prior, _⟩ := h.object infoRun
  obtain ⟨earlier, small, opened⟩ := logged_address addrBuilt prior
  obtain ⟨nodup, type⟩ := read_type good named typeRun earlier
  exact ⟨nodup, small, _, _, [], opened, type, rfl⟩

private theorem theorem_opening {cv : ConLeche.ConstantVal} (good : ¬J0.Bad log)
    (named : AddressNames ds addresses slot names)
    (built : (theoremHashes addresses cv).run s = some ((a, i), f))
    (h : Logged log ds f) : PointOpening log slot names 50 cv [] (digestAt ds a) := by
  obtain ⟨_, _, _, afterName⟩ := build_bind_iff.mp built
  obtain ⟨_, _, typeRun, afterType⟩ := build_bind_iff.mp afterName
  obtain ⟨addr, _, addrRun, afterAddr⟩ := build_bind_iff.mp afterType
  obtain ⟨info, last, infoRun, finish⟩ := build_bind_iff.mp afterAddr
  have eq : ((addr, info), last) = ((a, i), f) := Option.some.inj finish
  obtain ⟨same, rfl⟩ := Prod.mk.inj eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  obtain ⟨prior, _⟩ := h.object infoRun
  obtain ⟨earlier, small, opened⟩ := logged_address addrRun prior
  obtain ⟨nodup, type⟩ := read_type good named typeRun earlier
  exact ⟨nodup, small, _, _, [], opened, type, rfl⟩

theorem point_opening {decl : ConLeche.Declaration} {tag : F} (good : ¬J0.Bad log)
    (named : AddressNames ds addresses slot names) (kind : pointTag decl = some tag)
    (built : (simpleHashes addresses decl).run s = some ((a, i), f)) (h : Logged log ds f) :
    PointOpening log slot names tag (pointHeader decl) (pointBodies decl) (digestAt ds a) := by
  cases decl <;> cases kind
  case axiomDecl => exact axiom_opening good named built h
  case thmDecl => rw [simpleHashes] at built; exact theorem_opening good named built h
  all_goals
    rw [simpleHashes] at built
    obtain ⟨_, _, _, tail⟩ := build_bind_iff.mp built
    obtain ⟨_, _, typeRun, tail⟩ := build_bind_iff.mp tail
    obtain ⟨values, _, bodyRun, tail⟩ := build_bind_iff.mp tail
    obtain ⟨addr, _, addrRun, tail⟩ := build_bind_iff.mp tail
    obtain ⟨info, last, infoRun, finish⟩ := build_bind_iff.mp tail
    have eq : ((addr, info), last) = ((a, i), f) := Option.some.inj finish
    obtain ⟨same, rfl⟩ := Prod.mk.inj eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    rw [Option.toList_some, List.mapM_cons] at bodyRun
    obtain ⟨v, _, valueRun, rest⟩ := build_bind_iff.mp bodyRun
    obtain ⟨none_, _, nilRun, ret⟩ := build_bind_iff.mp rest
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj nilRun)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ret)
    obtain ⟨prior, _⟩ := h.object infoRun
    obtain ⟨earlier, small, opened⟩ := logged_address addrRun prior
    obtain ⟨before, _, read, val⟩ := read_expr good named valueRun earlier
    obtain ⟨nodup, type⟩ := read_type good named typeRun before
    refine ⟨nodup, small, _, _, [digestAt ds v], opened, type, ?_⟩
    rw [List.map_singleton, read.eq]
    exact congrArg (fun e => [e]) val

/-- The opening at the address that the table records for this declaration. -/
theorem EncodedAt.point {decl : ConLeche.Declaration} {tag : F} {table prior next : Addresses}
    (at_ : EncodedAt log ds table decl prior next s f) (good : ¬J0.Bad log)
    (named : AddressNames ds table slot names) (kind : pointTag decl = some tag) :
    ∃ record, table.lookup (pointHeader decl).name = some record ∧
      PointOpening log slot names tag (pointHeader decl) (pointBodies decl)
        (digestAt ds record.digest) := by
  have earlier : AddressNames ds prior slot names := fun found => named (at_.prior_lookup found)
  have built := at_.built
  have logged := at_.logged
  have lookup := @EncodedAt.lookup _ _ _ _ _ _ _ _ at_
  cases decl
  case indDecl => cases kind
  case quotDecl => cases kind
  all_goals
    rw [encodeDeclaration] at built
    obtain ⟨⟨a, info⟩, _, step, done⟩ := build_bind_iff.mp built
    simp only [StateT.run_pure, Option.pure_def] at done
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj done)
    exact ⟨_, lookup List.mem_cons_self, point_opening good earlier kind step logged⟩

end VLean.EndToEnd.Encoder
