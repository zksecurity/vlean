import Proof.EndToEnd.Readback.Address

/-! Binding of names in the consumer's declaration table for declarations
outside mutual inductive blocks. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open Swirl
open private build_bind_iff preserves_nameHash preserves_termHash preserves_exprHash
  preserves_mapM preserves_simpleHashes from Proof.EndToEnd.EncodingSchedule
open private named_address from Proof.EndToEnd.Readback.Address
open private declNames from Proof.EndToEnd.Encoder

variable {log : J0.Log} {s f : Schedule} {ds : Array Digest} {a i : Ref}
    {addresses : Addresses} {cv : ConLeche.ConstantVal}

private theorem axiom_name (good : ¬J0.Bad log) (wf : s.WellFormed)
    (built : (simpleHashes addresses (.axiomDecl cv)).run s = some ((a, i), f))
    (h : Logged log ds f) : addressName log (digestAt ds a) = cv.name := by
  rw [simpleHashes] at built
  obtain ⟨⟨ty, obj⟩, middle, pre, tail⟩ := build_bind_iff.mp built
  obtain ⟨n, _, nameRun, tailPre⟩ := build_bind_iff.mp pre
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
  obtain ⟨earlier, _, opened⟩ := logged_address addrBuilt prior
  have named := (preserves_nameHash _ wf nameRun).1
  have ext := (preserves_termHash _ _ named typeRun).2
  obtain ⟨_, read⟩ := read_name good nameRun (earlier.restrict named ext)
  exact named_address good (by decide : 48 ∈ [48, 49, 50, 51]) opened read

private theorem quotient_name {kind : ConLeche.QuotKind} (good : ¬J0.Bad log)
    (built : (simpleHashes addresses (.quotDecl kind cv)).run s = some ((a, i), f))
    (h : Logged log ds f) : addressName log (digestAt ds a) = cv.name := by
  rw [simpleHashes] at built
  obtain ⟨_, _, checked, tail⟩ := build_bind_iff.mp built
  have pin := of_decide_eq_true (Bool.and_eq_true_iff.mp (built_require checked).1).2
  obtain ⟨_, _, _, tail⟩ := build_bind_iff.mp tail
  obtain ⟨_, _, _, tail⟩ := build_bind_iff.mp tail
  obtain ⟨_, _, _, tail⟩ := build_bind_iff.mp tail
  obtain ⟨addr, _, addrRun, tail⟩ := build_bind_iff.mp tail
  obtain ⟨info, last, infoRun, finish⟩ := build_bind_iff.mp tail
  have eq : ((addr, info), last) = ((a, i), f) := Option.some.inj finish
  obtain ⟨same, rfl⟩ := Prod.mk.inj eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  obtain ⟨prior, _⟩ := h.object infoRun
  obtain ⟨_, small, opened⟩ := logged_address addrRun prior
  rw [addressName, K.Expressions.blocks_of_absorb good opened]
  change (ConLeche.BasisKind.quotK.decls.getD (ofNat kind.slot).val
    (.axiomInfo default)).toConstantVal.name = _
  rw [small, pin]
  rfl

theorem simple_name {decl : ConLeche.Declaration} (good : ¬J0.Bad log) (wf : s.WellFormed)
    (built : (simpleHashes addresses decl).run s = some ((a, i), f))
    (h : Logged log ds f) : declNames decl = [addressName log (digestAt ds a)] := by
  cases decl
  case indDecl => rw [simpleHashes] at built; cases built
  case axiomDecl => rw [axiom_name good wf built h]; rfl
  case thmDecl => rw [simpleHashes] at built; rw [(theorem_name good wf built h).2]; rfl
  case quotDecl => rw [quotient_name good built h]; rfl
  all_goals
    rw [simpleHashes] at built
    obtain ⟨_, _, nameRun, tail⟩ := build_bind_iff.mp built
    obtain ⟨_, _, typeRun, tail⟩ := build_bind_iff.mp tail
    obtain ⟨values, _, bodyRun, tail⟩ := build_bind_iff.mp tail
    obtain ⟨addr, _, addrRun, tail⟩ := build_bind_iff.mp tail
    obtain ⟨info, last, infoRun, finish⟩ := build_bind_iff.mp tail
    have eq : ((addr, info), last) = ((a, i), f) := Option.some.inj finish
    obtain ⟨same, rfl⟩ := Prod.mk.inj eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    obtain ⟨prior, _⟩ := h.object infoRun
    obtain ⟨earlier, _, opened⟩ := logged_address addrRun prior
    have named := (preserves_nameHash _ wf nameRun).1
    have ty := preserves_termHash _ _ named typeRun
    have ex := (preserves_mapM _ (fun _ _ => preserves_exprHash _ _ _ _) ty.1 bodyRun).2
    obtain ⟨_, read⟩ := read_name good nameRun (earlier.restrict named (ex.trans ty.2))
    simp only [List.cons_append, List.nil_append] at opened
    rw [declNames]
    exact congrArg (fun x => [x]) (named_address good (by decide) opened read).symm

end VLean.EndToEnd.Encoder
