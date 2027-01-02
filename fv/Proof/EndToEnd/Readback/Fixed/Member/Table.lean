import Proof.EndToEnd.Readback.Fixed.Member.Spelling
import Proof.K.Slot.FamilyIds

/-! The name behind each member address of the consumer.

The consumer computes the addresses of its declaration table. For an address
of a family member, the interface at its coordinates starts with the digest of
the name of the member. This is the digest that `nameHash` returns. An address
of another declaration has another tag, so it does not open as a member. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open Swirl
open K.Expressions (blocks blocks_of_absorb)
open K.Slot.FamilyIds (Names)
open private BlockShape.members Member.address BlockShape.projection from
  Proof.EndToEnd.Encoder.Declaration
open private build_bind_iff Preserves preserves_bind preserves_pure preserves_liftOption
  preserves_require preserves_forIn preserves_recRuleHash preserves_foldlM
  preserves_encodeDeclaration preserves_theoremHashes empty_wellFormed
  preserves_memberInfo preserves_nameHash preserves_termHash preserves_mapM preserves_object
  from Proof.EndToEnd.EncodingSchedule
open private hasFirst_bind hasFirst_failure hasFirst_object HasFirst_apply
  from Proof.EndToEnd.Readback.Member
open private paired_at MemberAddress member_address from Proof.EndToEnd.Readback.Block
open private resolveClaim encodeDeclaration from Proof.EndToEnd.Encoder

variable {log : J0.Log} {s f : Schedule} {ds : Array Digest} {a i : Ref}
    {addresses table : Addresses} {b : BlockShape} {m : Member}

/-- The interface of a member starts with the digest of its name. -/
theorem memberInfo_spelled (good : ¬J0.Bad log) (wf : s.WellFormed)
    (built : (memberInfo b addresses m).run s = some (i, f)) (h : Logged log ds f) :
    Spelled log m.cv.name ((blocks log (digestAt ds i))[1]?.getD []) := by
  unfold memberInfo at built
  obtain ⟨n, mid, nameRun, tail⟩ := build_bind_iff.mp built
  have well := (preserves_nameHash _ wf nameRun).1
  suffices later : Logged log ds mid ∧ (blocks log (digestAt ds i))[1]? = some (digestAt ds n) by
    rw [later.2, Option.getD_some]
    exact (spelled_of_run nameRun later.1).2
  refine HasFirst_apply (n := n) ?_ good well tail h
  apply hasFirst_bind (preserves_termHash _ _)
  intro
  split
  all_goals
    repeat first
      | apply hasFirst_failure
      | apply hasFirst_object
      | apply hasFirst_bind (preserves_liftOption _); intro _
      | split
  · apply hasFirst_bind
    · apply preserves_forIn
      intro rule state
      apply preserves_bind (preserves_liftOption _)
      intro hit
      apply preserves_bind (preserves_liftOption _)
      rintro ⟨ctor, fields⟩
      exact preserves_bind (preserves_require _) fun _ => preserves_pure _
    · intro
      apply hasFirst_bind (preserves_mapM _ (fun _ _ => preserves_recRuleHash _ _ _))
      intro
      apply hasFirst_object
  · apply hasFirst_bind (preserves_mapM _ (fun _ _ => preserves_recRuleHash _ _ _))
    intro
    apply hasFirst_object

/-- An interface item with the digest of the name of its member. -/
structure SpelledItem (log : J0.Log) (m : Member) (item : J0.Digest) : Prop where
  fits : m.Fits
  fields : ((blocks log item).headD []).tail = m.stamp
  name : Spelled log m.cv.name ((blocks log ((blocks log item)[1]?.getD []))[1]?.getD [])

theorem member_spelled (good : ¬J0.Bad log) (wf : s.WellFormed)
    (built : (memberInfo b addresses m >>= fun info => object 59 m.fields [info]).run s =
      some (i, f)) (h : Logged log ds f) : SpelledItem log m (digestAt ds i) := by
  obtain ⟨info, _, made, emitted⟩ := build_bind_iff.mp built
  obtain ⟨mid, fits, result⟩ := stamped [] good emitted h
  have named := memberInfo_spelled good wf made mid
  exact ⟨fits, by rw [result]; rfl, by rw [result]; exact named⟩

/-- Each name that a member address of the table exposes is the digest of the
name in the table. -/
def TableSpelled (log : J0.Log) (ds : Array Digest) (table : Addresses) : Prop :=
  ∀ p ∈ table, ∀ {name : J0.Digest}, Names log (digestAt ds p.2.digest) name → Spelled log p.1 name

private def SpellingBuilt (program : Build Addresses) : Prop :=
  ∀ {s f : Schedule} {table : Addresses} {log : J0.Log} {ds : Array Digest},
    ¬J0.Bad log → s.WellFormed → program.run s = some (table, f) → Logged log ds f →
    TableSpelled log ds table

private theorem spelling_bind {α : Type} {x : Build α} {next : α → Build Addresses}
    (first : Preserves x) (rest : ∀ a, SpellingBuilt (next a)) : SpellingBuilt (x >>= next) := by
  intro s f table log ds good wf run h
  obtain ⟨a, _, step, tail⟩ := build_bind_iff.mp run
  exact rest a good (first wf step).1 tail h

private theorem table_of_items {items : List J0.Digest} {block : Ref}
    {structureRoot root header : J0.Digest} (good : ¬J0.Bad log)
    (distinct : ((BlockShape.members b).map Member.fields).Nodup)
    (paired : List.Forall₂ (SpelledItem log) (BlockShape.members b) items)
    (indexed : List.Forall₂ (MemberAddress log ds block) (BlockShape.members b) table)
    (rootEq : blocks log root = header :: items)
    (blockEq : blocks log (digestAt ds block) = [J0.header 58, structureRoot, root]) :
    TableSpelled log ds table := by
  intro pair mem nd names
  obtain ⟨m, member, name, fits, opened⟩ := paired_at indexed mem
  obtain ⟨⟨r, k, j⟩, _, interfaces, bound, _, _, xs, addr, top, fold, x, hx, at_, _, _, named⟩ := names
  have outer := (blocks_of_absorb good addr).symm.trans opened
  simp only [List.cons.injEq, and_true, true_and] at outer
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := outer
  have inner := (blocks_of_absorb good top).symm.trans blockEq
  simp only [List.cons.injEq, and_true] at inner
  obtain ⟨_, _, rfl⟩ := inner
  have digests := (List.cons.inj ((blocks_of_absorb good fold.chain).symm.trans rootEq)).2
  have item : blocks log x.digest = _ := blocks_of_absorb good (fold.opens x hx)
  obtain ⟨m', member', link⟩ := paired_at paired (digests ▸ List.mem_map_of_mem hx)
  have same : m'.stamp = m.stamp := by
    rw [← link.fields, item, at_]
    rfl
  have fields : m'.fields = m.fields :=
    link.fits.symm.trans ((congrArg (fun s : J0.Digest => (s.take 3).map Fin.val) same).trans fits)
  obtain rfl := List.inj_on_of_nodup_map distinct member' member fields
  have spelled := link.name
  rw [item] at spelled
  change Spelled log _ ((blocks log x.info)[1]?.getD []) at spelled
  rw [blocks_of_absorb good named] at spelled
  rw [name]
  exact spelled

private theorem spelling_items (b : BlockShape) (structureRoot : Ref)
    (relative addresses : Addresses) (distinct : ((BlockShape.members b).map Member.fields).Nodup) :
    SpellingBuilt (do
      let items ← (BlockShape.members b).mapM fun m => do
        let info ← memberInfo b (relative ++ addresses) m
        object 59 m.fields [info]
      let interfaceRoot ← object 61 [items.length] items
      let block ← object 58 [] [structureRoot, interfaceRoot]
      (BlockShape.members b).mapM fun m => do
        let a ← object 54 (addressFields ++ m.fields) [block]
        return (m.cv.name, Member.address m a (BlockShape.projection b m))) := by
  intro s f table log ds good wf built h
  obtain ⟨items, afterItems, makeItems, tail⟩ := build_bind_iff.mp built
  obtain ⟨root, afterRoot, makeRoot, tail⟩ := build_bind_iff.mp tail
  obtain ⟨block, afterBlock, makeBlock, makeTable⟩ := build_bind_iff.mp tail
  have stepItems := preserves_mapM _ (fun m _ =>
    preserves_bind (preserves_memberInfo _ _ _) fun _ => preserves_object _ _ _) wf makeItems
  have stepRoot := preserves_object _ _ _ stepItems.1 makeRoot
  have stepBlock := preserves_object _ _ _ stepRoot.1 makeBlock
  have stepTable := preserves_mapM _ (fun m _ =>
    preserves_bind (preserves_object _ _ _) fun _ => preserves_pure _) stepBlock.1 makeTable
  obtain ⟨rootLog, blockHash⟩ := logged_hash makeBlock (h.restrict stepBlock.1 stepTable.2)
  obtain ⟨itemLog, _, rootHash⟩ := logged_scalar makeRoot rootLog
  have paired : List.Forall₂ (SpelledItem log) (BlockShape.members b) (items.map (digestAt ds)) :=
    mapM_logged wf (fun m =>
      preserves_bind (preserves_memberInfo _ _ _) fun _ => preserves_object _ _ _)
      (fun w step endLog => member_spelled good w step endLog) makeItems itemLog
  have indexed : List.Forall₂ (MemberAddress log ds block) (BlockShape.members b) (table.map id) :=
    mapM_logged stepBlock.1 (fun m =>
      preserves_bind (preserves_object _ _ _) fun _ => preserves_pure _)
      (fun _ step endLog => member_address good step endLog) makeTable h
  rw [List.map_id] at indexed
  exact table_of_items good distinct paired indexed (blocks_of_absorb good rootHash)
    (blocks_of_absorb good blockHash)

theorem block_spelled {records : List ConLeche.ConstantInfo} {params : Nat}
    (inspected : inspectBlock records params = some b)
    (good : ¬J0.Bad log) (wf : s.WellFormed)
    (built : (blockAddresses addresses b).run s = some (table, f))
    (h : Logged log ds f) : TableSpelled log ds table := by
  suffices claim : SpellingBuilt (blockAddresses addresses b) from claim good wf built h
  unfold blockAddresses
  apply spelling_bind (preserves_liftOption _)
  intro first
  apply spelling_bind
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
  apply spelling_bind (preserves_object _ _ _)
  intro structureRoot
  apply spelling_bind
  · apply preserves_mapM
    intro m _
    exact preserves_bind (preserves_object _ _ _) fun _ => preserves_pure _
  intro relative
  exact spelling_items b structureRoot relative addresses (inspectBlock_members_fields_nodup inspected)

/-- An address with another tag does not open as a member. -/
private theorem no_names {tag : Nat} {header : List F} {tail : List J0.Digest} {d name : J0.Digest}
    (good : ¬J0.Bad log) (other : (ofNat tag : F) ≠ 54)
    (opened : J0.Absorb log J0.zero ((ofNat tag :: header) :: tail) d) : ¬Names log d name := by
  rintro ⟨_, _, _, _, _, _, _, addr, _⟩
  have eq := (blocks_of_absorb good opened).symm.trans (blocks_of_absorb good addr)
  exact other (List.cons.inj (List.cons.inj eq).1).1

/-- A declaration outside a block does not have a member address. -/
theorem simple_not_member {decl : ConLeche.Declaration} (good : ¬J0.Bad log)
    (built : (simpleHashes addresses decl).run s = some ((a, i), f))
    (h : Logged log ds f) {name : J0.Digest} : ¬Names log (digestAt ds a) name := by
  have finish {tag infoTag n k : Nat} {xs ys : List Ref} {t : Schedule}
      (other : (ofNat tag : F) ≠ 54)
      (run : (do return (← object tag (addressFields ++ [n]) xs, ← object infoTag [k] ys) : Build _).run t =
        some ((a, i), f)) : ¬Names log (digestAt ds a) name := by
    obtain ⟨addr, _, addrRun, tail⟩ := build_bind_iff.mp run
    obtain ⟨info, last, infoRun, done⟩ := build_bind_iff.mp tail
    have eq : ((addr, info), last) = ((a, i), f) := Option.some.inj done
    obtain ⟨same, rfl⟩ := Prod.mk.inj eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    obtain ⟨prior, _⟩ := h.object infoRun
    exact no_names good other (logged_address addrRun prior).2.2
  cases decl
  case indDecl => rw [simpleHashes] at built; cases built
  case axiomDecl cv =>
    rw [simpleHashes] at built
    obtain ⟨⟨ty, obj⟩, middle, pre, tail⟩ := build_bind_iff.mp built
    obtain ⟨n, _, _, tailPre⟩ := build_bind_iff.mp pre
    obtain ⟨t, afterType, _, tailPre⟩ := build_bind_iff.mp tailPre
    obtain ⟨image, beforeAppend, imageRun, returned⟩ := build_bind_iff.mp tailPre
    have eq : ((t, image), beforeAppend) = ((ty, obj), middle) := Option.some.inj returned
    obtain ⟨same, rfl⟩ := Prod.mk.inj eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    obtain ⟨addr, afterAddr, addrRun, tail⟩ := build_bind_iff.mp tail
    have addrBuilt : (object 48 (addressFields ++ [cv.levelParams.length]) [n, t]).run afterType =
        some (addr, afterAddr) := build_bind_iff.mpr ⟨_, _, imageRun, addrRun⟩
    exact finish (tag := 48) (by decide) (build_bind_iff.mpr ⟨_, _, addrBuilt, tail⟩)
  case thmDecl =>
    rw [simpleHashes, theoremHashes] at built
    obtain ⟨_, _, _, tail⟩ := build_bind_iff.mp built
    obtain ⟨_, _, _, tail⟩ := build_bind_iff.mp tail
    exact finish (tag := 50) (by decide) tail
  case quotDecl =>
    rw [simpleHashes] at built
    obtain ⟨_, _, _, tail⟩ := build_bind_iff.mp built
    obtain ⟨_, _, _, tail⟩ := build_bind_iff.mp tail
    obtain ⟨_, _, _, tail⟩ := build_bind_iff.mp tail
    obtain ⟨_, _, _, tail⟩ := build_bind_iff.mp tail
    exact finish (tag := 56) (by decide) tail
  case defnDecl =>
    rw [simpleHashes] at built
    obtain ⟨_, _, _, tail⟩ := build_bind_iff.mp built
    obtain ⟨_, _, _, tail⟩ := build_bind_iff.mp tail
    obtain ⟨_, _, _, tail⟩ := build_bind_iff.mp tail
    exact finish (tag := 49) (by decide) tail
  case opaqueDecl =>
    rw [simpleHashes] at built
    obtain ⟨_, _, _, tail⟩ := build_bind_iff.mp built
    obtain ⟨_, _, _, tail⟩ := build_bind_iff.mp tail
    obtain ⟨_, _, _, tail⟩ := build_bind_iff.mp tail
    exact finish (tag := 51) (by decide) tail

private theorem table_step {decl : ConLeche.Declaration}
    (good : ¬J0.Bad log) (wf : s.WellFormed) (named : TableSpelled log ds addresses)
    (built : (encodeDeclaration addresses decl).run s = some (table, f))
    (h : Logged log ds f) : TableSpelled log ds table := by
  cases decl
  case indDecl records params =>
    rw [encodeDeclaration] at built
    obtain ⟨b, _, inspect, tail⟩ := build_bind_iff.mp built
    obtain ⟨ok, rfl⟩ := built_option inspect
    obtain ⟨new, last, step, done⟩ := build_bind_iff.mp tail
    have eq : (new ++ addresses, last) = (table, f) := Option.some.inj done
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    intro p hp _ names
    exact (List.mem_append.mp hp).elim (fun mem => block_spelled ok good wf step h p mem names)
      (fun mem => named p mem names)
  all_goals
    rw [encodeDeclaration] at built
    obtain ⟨⟨a, info⟩, last, step, done⟩ := build_bind_iff.mp built
    simp only [StateT.run_pure, Option.pure_def] at done
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj done)
    intro p hp _ names
    rcases List.mem_cons.mp hp with rfl | earlier
    · exact (simple_not_member good step h names).elim
    · exact named p earlier names

private theorem table_fold {order : List ConLeche.Declaration}
    (good : ¬J0.Bad log) (wf : s.WellFormed) (named : TableSpelled log ds addresses)
    (built : (order.foldlM encodeDeclaration addresses).run s = some (table, f))
    (h : Logged log ds f) : TableSpelled log ds table := by
  induction order generalizing s addresses with
  | nil =>
    have eq : (addresses, s) = (table, f) := Option.some.inj built
    obtain ⟨rfl, _⟩ := Prod.mk.inj eq
    exact named
  | cons decl tail ih =>
    rw [List.foldlM_cons] at built
    obtain ⟨next, mid, step, rest⟩ := build_bind_iff.mp built
    have well := (preserves_encodeDeclaration _ _ wf step).1
    have ext := (preserves_foldlM tail preserves_encodeDeclaration _ well rest).2
    exact ih well (table_step good wf named step (h.restrict well ext)) rest

theorem ClaimExecution.table_spelled {c : Claim} {address info : Digest}
    {order : List ConLeche.Declaration} {before : Schedule}
    (run : ClaimExecution log c a i f ds address info) (good : ¬J0.Bad log)
    (resolved : resolveClaim c = some order)
    (built : (order.foldlM encodeDeclaration []).run {} = some (table, before)) :
    TableSpelled log ds table := by
  obtain ⟨_, _, _, resolved', built', target⟩ := claimProgram_resolvedBuild run.program
  obtain rfl := Option.some.inj (resolved'.symm.trans resolved)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (built'.symm.trans built))
  have wf := (preserves_foldlM _ preserves_encodeDeclaration [] empty_wellFormed built).1
  have ext := (preserves_theoremHashes _ _ wf target).2
  have last : Logged log ds f := ⟨run.wellFormed.1, run.logged⟩
  exact table_fold good empty_wellFormed (by intro p hp; contradiction) built (last.restrict wf ext)

end VLean.EndToEnd.Encoder

namespace VLean.EndToEnd

/-- If an address of the consumer opens as a family member, then the name
digest of this member is the hash of the name that the consumer gives to the
address. -/
theorem ContextAddress.spelled {log : J0.Log} {c : Claim} {d name : J0.Digest}
    (context : ContextAddress log c d) (good : ¬J0.Bad log)
    (names : K.Slot.FamilyIds.Names log d name) :
    Encoder.Spelled log (Encoder.addressName log d) name := by
  obtain ⟨_, _, _, _, _, _, _, _, _, n, record, run, resolved, built, found, rfl⟩ := context
  rw [(run.table_named good resolved built).lookup found]
  obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp found
  exact run.table_spelled good resolved built (n, record)
    (by rw [eq]; exact List.mem_append_right _ List.mem_cons_self) names

end VLean.EndToEnd
