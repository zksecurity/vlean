import Proof.EndToEnd.Readback.Fixed.Member.Table
import Proof.K.Slot.Kind.Import

/-! The name behind each point address of the consumer.

An address of an axiom, a definition, a theorem or an opaque constant absorbs
the digest of its name directly after the header. The consumer computes this
digest with `nameHash`. The addresses of quotient constants and of family
members have other tags. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open Swirl
open K.Expressions (blocks blocks_of_absorb)
open K.Slot.Kind (tag)
open private BlockShape.members Member.address BlockShape.projection from
  Proof.EndToEnd.Encoder.Declaration
open private build_bind_iff Preserves preserves_bind preserves_pure preserves_liftOption
  preserves_foldlM preserves_encodeDeclaration preserves_theoremHashes empty_wellFormed
  preserves_memberInfo preserves_nameHash preserves_termHash preserves_exprHash preserves_mapM
  preserves_object from Proof.EndToEnd.EncodingSchedule
open private paired_at MemberAddress member_address from Proof.EndToEnd.Readback.Block
open private resolveClaim encodeDeclaration from Proof.EndToEnd.Encoder

variable {log : J0.Log} {s f : Schedule} {ds : Array Digest} {a i : Ref}
    {addresses table : Addresses} {b : BlockShape}

/-- The tags of the four point declarations. -/
def pointTags : List F := [48, 49, 50, 51]

/-- If the address has a point tag, then the block after its header is the
digest of the name. -/
def PointSpelled (log : J0.Log) (name : ConLeche.Name) (d : J0.Digest) : Prop :=
  tag log d ∈ pointTags → Spelled log name ((blocks log d).getD 1 [])

def TablePoints (log : J0.Log) (ds : Array Digest) (table : Addresses) : Prop :=
  ∀ p ∈ table, PointSpelled log p.1 (digestAt ds p.2.digest)

private def PointsBuilt (program : Build Addresses) : Prop :=
  ∀ {s f : Schedule} {table : Addresses} {log : J0.Log} {ds : Array Digest},
    ¬J0.Bad log → s.WellFormed → program.run s = some (table, f) → Logged log ds f →
    TablePoints log ds table

private theorem points_bind {α : Type} {x : Build α} {next : α → Build Addresses}
    (first : Preserves x) (rest : ∀ a, PointsBuilt (next a)) : PointsBuilt (x >>= next) := by
  intro s f table log ds good wf run h
  obtain ⟨a, _, step, tail⟩ := build_bind_iff.mp run
  exact rest a good (first wf step).1 tail h

private theorem points_members (b : BlockShape) (block : Ref) :
    PointsBuilt ((BlockShape.members b).mapM fun m => do
      let a ← object 54 m.fields [block]
      return (m.cv.name, Member.address m a (BlockShape.projection b m))) := by
  intro s f table log ds good wf built h pair mem point
  have indexed : List.Forall₂ (MemberAddress log ds block) (BlockShape.members b) (table.map id) :=
    mapM_logged wf (fun m =>
      preserves_bind (preserves_object _ _ _) fun _ => preserves_pure _)
      (fun _ step endLog => member_address good step endLog) built h
  rw [List.map_id] at indexed
  obtain ⟨_, _, _, _, opened⟩ := paired_at indexed mem
  rw [tag, opened] at point
  exact absurd (show (54 : F) ∈ pointTags from point) (by decide)

private theorem block_points (addresses : Addresses) (b : BlockShape) :
    PointsBuilt (blockAddresses addresses b) := by
  unfold blockAddresses
  apply points_bind (preserves_liftOption _)
  intro first
  apply points_bind
  · apply preserves_mapM
    rintro ⟨m, cs⟩ _
    apply preserves_bind (preserves_nameHash _)
    intro n
    apply preserves_bind (preserves_termHash _ _)
    intro t
    apply preserves_bind
    · apply preserves_mapM
      intro c _
      apply preserves_bind (preserves_nameHash _)
      intro cn
      apply preserves_bind (preserves_termHash _ _)
      intro ct
      apply preserves_pure
    · intro ctors
      apply preserves_object
  intro specs
  apply points_bind (preserves_object _ _ _)
  intro structureRoot
  apply points_bind
  · apply preserves_mapM
    intro m _
    exact preserves_bind (preserves_object _ _ _) fun _ => preserves_pure _
  intro relative
  apply points_bind
  · apply preserves_mapM
    intro m _
    exact preserves_bind (preserves_memberInfo _ _ _) fun _ => preserves_object _ _ _
  intro items
  apply points_bind (preserves_object _ _ _)
  intro root
  apply points_bind (preserves_object _ _ _)
  intro block
  exact points_members b block

private theorem pair_result {addr info : Ref} {last : Schedule}
    (done : (pure (addr, info) : Build (Ref × Ref)).run last = some ((a, i), f)) :
    addr = a ∧ info = i ∧ last = f := by
  obtain ⟨same, rfl⟩ := Prod.mk.inj (Option.some.inj done)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  exact ⟨rfl, rfl, rfl⟩

/-- An address that starts with the header and the digest of the name. -/
private theorem spelled_address {name : ConLeche.Name} {code n k infoTag : Nat} {rest xs : List Ref}
    {start mid t : Schedule} {x : Ref} (good : ¬J0.Bad log) (wf : start.WellFormed)
    (nameRun : (nameHash name).run start = some (x, mid)) (ext : t.Extends mid)
    (built : (do return (← object code [n] (x :: rest), ← object infoTag [k] xs) : Build _).run t =
      some ((a, i), f)) (h : Logged log ds f) : PointSpelled log name (digestAt ds a) := by
  intro _
  obtain ⟨addr, _, addrRun, tail⟩ := build_bind_iff.mp built
  obtain ⟨info, last, infoRun, done⟩ := build_bind_iff.mp tail
  obtain ⟨rfl, rfl, rfl⟩ := pair_result done
  obtain ⟨prior, _⟩ := h.object infoRun
  obtain ⟨earlier, _, opened⟩ := logged_scalar addrRun prior
  rw [blocks_of_absorb good opened]
  exact (spelled_of_run nameRun
    (earlier.restrict (preserves_nameHash _ wf nameRun).1 ext)).2

theorem simple_points {decl : ConLeche.Declaration} {n : ConLeche.Name}
    (good : ¬J0.Bad log) (wf : s.WellFormed)
    (built : (simpleHashes addresses decl).run s = some ((a, i), f)) (h : Logged log ds f)
    (named : ∀ cv, (decl = .axiomDecl cv ∨ (∃ v x, decl = .defnDecl cv v x) ∨
      (∃ v, decl = .thmDecl cv v) ∨ ∃ v, decl = .opaqueDecl cv v) → cv.name = n) :
    PointSpelled log n (digestAt ds a) := by
  cases decl
  case indDecl => rw [simpleHashes] at built; cases built
  case axiomDecl cv =>
    obtain rfl := named cv (.inl rfl)
    rw [simpleHashes] at built
    obtain ⟨⟨ty, obj⟩, middle, pre, tail⟩ := build_bind_iff.mp built
    obtain ⟨n, _, nameRun, tailPre⟩ := build_bind_iff.mp pre
    obtain ⟨t, afterType, typeRun, tailPre⟩ := build_bind_iff.mp tailPre
    obtain ⟨image, beforeAppend, imageRun, returned⟩ := build_bind_iff.mp tailPre
    have eq : ((t, image), beforeAppend) = ((ty, obj), middle) := Option.some.inj returned
    obtain ⟨same, rfl⟩ := Prod.mk.inj eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    obtain ⟨addr, afterAddr, addrRun, tail⟩ := build_bind_iff.mp tail
    have addrBuilt : (object 48 [cv.levelParams.length] [n, t]).run afterType =
        some (addr, afterAddr) := build_bind_iff.mpr ⟨_, _, imageRun, addrRun⟩
    have ext := (preserves_termHash _ _ (preserves_nameHash _ wf nameRun).1 typeRun).2
    exact spelled_address (code := 48) good wf nameRun ext
      (build_bind_iff.mpr ⟨_, _, addrBuilt, tail⟩) h
  case thmDecl cv v =>
    obtain rfl := named cv (.inr (.inr (.inl ⟨v, rfl⟩)))
    rw [simpleHashes, theoremHashes] at built
    obtain ⟨_, _, nameRun, tail⟩ := build_bind_iff.mp built
    obtain ⟨_, _, typeRun, tail⟩ := build_bind_iff.mp tail
    have ext := (preserves_termHash _ _ (preserves_nameHash _ wf nameRun).1 typeRun).2
    exact spelled_address (code := 50) good wf nameRun ext tail h
  case quotDecl =>
    rw [simpleHashes] at built
    obtain ⟨_, _, _, tail⟩ := build_bind_iff.mp built
    obtain ⟨_, _, _, tail⟩ := build_bind_iff.mp tail
    obtain ⟨_, _, _, tail⟩ := build_bind_iff.mp tail
    obtain ⟨_, _, _, tail⟩ := build_bind_iff.mp tail
    obtain ⟨addr, _, addrRun, tail⟩ := build_bind_iff.mp tail
    obtain ⟨info, last, infoRun, done⟩ := build_bind_iff.mp tail
    obtain ⟨rfl, rfl, rfl⟩ := pair_result done
    obtain ⟨prior, _⟩ := h.object infoRun
    intro point
    rw [tag, blocks_of_absorb good (logged_scalar addrRun prior).2.2] at point
    exact absurd (show (56 : F) ∈ pointTags from point) (by decide)
  case defnDecl cv v x =>
    obtain rfl := named cv (.inr (.inl ⟨v, x, rfl⟩))
    rw [simpleHashes] at built
    obtain ⟨_, _, nameRun, tail⟩ := build_bind_iff.mp built
    obtain ⟨_, _, typeRun, tail⟩ := build_bind_iff.mp tail
    obtain ⟨_, _, bodyRun, tail⟩ := build_bind_iff.mp tail
    have ty := preserves_termHash _ _ (preserves_nameHash _ wf nameRun).1 typeRun
    have ext := (preserves_mapM _ (fun _ _ => preserves_exprHash _ _ _ _) ty.1 bodyRun).2
    exact spelled_address (code := 49) good wf nameRun (ext.trans ty.2) tail h
  case opaqueDecl cv v =>
    obtain rfl := named cv (.inr (.inr (.inr ⟨v, rfl⟩)))
    rw [simpleHashes] at built
    obtain ⟨_, _, nameRun, tail⟩ := build_bind_iff.mp built
    obtain ⟨_, _, typeRun, tail⟩ := build_bind_iff.mp tail
    obtain ⟨_, _, bodyRun, tail⟩ := build_bind_iff.mp tail
    have ty := preserves_termHash _ _ (preserves_nameHash _ wf nameRun).1 typeRun
    have ext := (preserves_mapM _ (fun _ _ => preserves_exprHash _ _ _ _) ty.1 bodyRun).2
    exact spelled_address (code := 51) good wf nameRun (ext.trans ty.2) tail h

private theorem points_step {decl : ConLeche.Declaration}
    (good : ¬J0.Bad log) (wf : s.WellFormed) (named : TablePoints log ds addresses)
    (built : (encodeDeclaration addresses decl).run s = some (table, f))
    (h : Logged log ds f) : TablePoints log ds table := by
  cases decl
  case indDecl records params =>
    rw [encodeDeclaration] at built
    obtain ⟨b, _, inspect, tail⟩ := build_bind_iff.mp built
    obtain ⟨_, rfl⟩ := built_option inspect
    obtain ⟨new, last, step, done⟩ := build_bind_iff.mp tail
    have eq : (new ++ addresses, last) = (table, f) := Option.some.inj done
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    intro p hp
    exact (List.mem_append.mp hp).elim (block_points _ _ good wf step h p) (named p)
  all_goals
    rw [encodeDeclaration] at built
    obtain ⟨⟨a, info⟩, last, step, done⟩ := build_bind_iff.mp built
    simp only [StateT.run_pure, Option.pure_def] at done
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj done)
    intro p hp
    rcases List.mem_cons.mp hp with rfl | earlier
    · exact simple_points good wf step h (by simp)
    · exact named p earlier

private theorem points_fold {order : List ConLeche.Declaration}
    (good : ¬J0.Bad log) (wf : s.WellFormed) (named : TablePoints log ds addresses)
    (built : (order.foldlM encodeDeclaration addresses).run s = some (table, f))
    (h : Logged log ds f) : TablePoints log ds table := by
  induction order generalizing s addresses with
  | nil =>
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj built)
    exact named
  | cons decl tail ih =>
    rw [List.foldlM_cons] at built
    obtain ⟨next, mid, step, rest⟩ := build_bind_iff.mp built
    have well := (preserves_encodeDeclaration _ _ wf step).1
    have ext := (preserves_foldlM tail preserves_encodeDeclaration _ well rest).2
    exact ih well (points_step good wf named step (h.restrict well ext)) rest

theorem ClaimExecution.table_points {c : Claim} {address info : Digest}
    {order : List ConLeche.Declaration} {before : Schedule}
    (run : ClaimExecution log c a i f ds address info) (good : ¬J0.Bad log)
    (resolved : resolveClaim c = some order)
    (built : (order.foldlM encodeDeclaration []).run {} = some (table, before)) :
    TablePoints log ds table := by
  obtain ⟨_, _, _, resolved', built', target⟩ := claimProgram_resolvedBuild run.program
  obtain rfl := Option.some.inj (resolved'.symm.trans resolved)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (built'.symm.trans built))
  have wf := (preserves_foldlM _ preserves_encodeDeclaration [] empty_wellFormed built).1
  have ext := (preserves_theoremHashes _ _ wf target).2
  have last : Logged log ds f := ⟨run.wellFormed.1, run.logged⟩
  exact points_fold good empty_wellFormed (by intro p hp; contradiction) built (last.restrict wf ext)

end VLean.EndToEnd.Encoder

namespace VLean.EndToEnd

/-- If an address of the consumer has a point tag, then the block after its
header is the hash of the name that the consumer gives to the address. -/
theorem ContextAddress.point_spelled {log : J0.Log} {c : Claim} {d : J0.Digest}
    (context : ContextAddress log c d) (good : ¬J0.Bad log)
    (point : K.Slot.Kind.tag log d ∈ Encoder.pointTags) :
    Encoder.Spelled log (Encoder.addressName log d) ((K.Expressions.blocks log d).getD 1 []) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, n, record, run, resolved, built, found, rfl⟩ := context
  rw [(run.table_named good resolved built).lookup found]
  obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp found
  exact run.table_points good resolved built (n, record)
    (by rw [eq]; exact List.mem_append_right _ List.mem_cons_self) point

end VLean.EndToEnd
