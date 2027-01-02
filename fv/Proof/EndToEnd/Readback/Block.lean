import Proof.EndToEnd.Readback.Member
import Proof.EndToEnd.BlockMembers

/-! Resolve a grouped declaration address through the common block and
interface roots. The index triples come from the inspected block. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open Swirl
open K.Expressions (blocks blocks_of_absorb)
open private BlockShape.members Member.address BlockShape.projection from
  Proof.EndToEnd.Encoder.Declaration
open private build_bind_iff Preserves preserves_bind preserves_pure preserves_liftOption
  preserves_memberInfo preserves_nameHash preserves_termHash preserves_mapM preserves_object
  from Proof.EndToEnd.EncodingSchedule

def TableNamed (log : J0.Log) (ds : Array Digest) (table : Addresses) : Prop :=
  ∀ p ∈ table, addressName log (digestAt ds p.2.digest) = p.1

variable {log : J0.Log} {s f : Schedule} {ds : Array Digest}
    {addresses table : Addresses} {b : BlockShape}

private def NamesBuilt (program : Build Addresses) : Prop :=
  ∀ {s f : Schedule} {table : Addresses} {log : J0.Log} {ds : Array Digest},
    ¬J0.Bad log → s.WellFormed → program.run s = some (table, f) → Logged log ds f →
    TableNamed log ds table

private theorem names_bind {α : Type} {x : Build α} {next : α → Build Addresses}
    (first : Preserves x) (rest : ∀ a, NamesBuilt (next a)) : NamesBuilt (x >>= next) := by
  intro s f table log ds good wf run h
  obtain ⟨a, _, step, tail⟩ := build_bind_iff.mp run
  exact rest a good (first wf step).1 tail h

private theorem paired_at {α β : Type} {P : α → β → Prop} {xs : List α} {ys : List β}
    (paired : List.Forall₂ P xs ys) {y : β} (hy : y ∈ ys) : ∃ x ∈ xs, P x y := by
  induction paired with
  | nil => contradiction
  | cons h _ ih =>
    rcases List.mem_cons.mp hy with rfl | rest
    · exact ⟨_, List.mem_cons_self .., h⟩
    obtain ⟨x, mem, px⟩ := ih rest
    exact ⟨x, List.mem_cons_of_mem _ mem, px⟩

private def MemberAddress (log : J0.Log) (ds : Array Digest) (block : Ref) (m : Member)
    (pair : ConLeche.Name × Address) : Prop :=
  pair.1 = m.cv.name ∧ m.Fits ∧
  blocks log (digestAt ds pair.2.digest) =
    [address![54, ofNat m.role, ofNat m.i, ofNat m.j], digestAt ds block]

private theorem member_address {m : Member} {block : Ref} {pair : ConLeche.Name × Address}
    (good : ¬J0.Bad log)
    (built : (do
      let a ← object 54 (addressFields ++ m.fields) [block]
      pure (m.cv.name, Member.address m a (BlockShape.projection b m)) : Build _).run s = some (pair, f))
    (h : Logged log ds f) : MemberAddress log ds block m pair := by
  obtain ⟨a, last, step, done⟩ := build_bind_iff.mp built
  have eq : ((m.cv.name, Member.address m a (BlockShape.projection b m)), last) = (pair, f) := Option.some.inj done
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  have facts := (stamped addressFields good step h).2
  exact ⟨rfl, facts.1, facts.2⟩

private theorem table_of_items {items : List J0.Digest} {block : Ref}
    {structureRoot root header : J0.Digest}
    (distinct : ((BlockShape.members b).map Member.fields).Nodup)
    (paired : List.Forall₂ (Item log) (BlockShape.members b) items)
    (indexed : List.Forall₂ (MemberAddress log ds block) (BlockShape.members b) table)
    (rootEq : blocks log root = header :: items)
    (blockEq : blocks log (digestAt ds block) = [J0.header 58, structureRoot, root]) :
    TableNamed log ds table := by
  intro pair mem
  obtain ⟨m, member, name, fits, opened⟩ := paired_at indexed mem
  obtain ⟨item, found, link⟩ := Item.find paired distinct member fits
  rw [addressName, opened, name]
  change memberName log m.stamp (digestAt ds block) = _
  rw [memberName, blockEq]
  change nameAt log ((blocks log ((blocks log
    (((blocks log root).tail.find? (fun x => ((blocks log x).headD []).tail == m.stamp)).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [rootEq, List.tail_cons, found, Option.getD_some]
  exact link.name

private theorem names_items (b : BlockShape) (structureRoot : Ref)
    (relative addresses : Addresses) (distinct : ((BlockShape.members b).map Member.fields).Nodup) :
    NamesBuilt (do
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
  have paired : List.Forall₂ (Item log) (BlockShape.members b) (items.map (digestAt ds)) :=
    mapM_logged wf (fun m =>
      preserves_bind (preserves_memberInfo _ _ _) fun _ => preserves_object _ _ _)
      (fun w step endLog => member_item good w step endLog) makeItems itemLog
  have indexed : List.Forall₂ (MemberAddress log ds block) (BlockShape.members b) (table.map id) :=
    mapM_logged stepBlock.1 (fun m =>
      preserves_bind (preserves_object _ _ _) fun _ => preserves_pure _)
      (fun _ step endLog => member_address good step endLog) makeTable h
  rw [List.map_id] at indexed
  exact table_of_items distinct paired indexed (blocks_of_absorb good rootHash)
    (blocks_of_absorb good blockHash)

theorem block_names {records : List ConLeche.ConstantInfo} {params : Nat}
    (inspected : inspectBlock records params = some b)
    (good : ¬J0.Bad log) (wf : s.WellFormed)
    (built : (blockAddresses addresses b).run s = some (table, f))
    (h : Logged log ds f) : TableNamed log ds table := by
  suffices claim : NamesBuilt (blockAddresses addresses b) from claim good wf built h
  unfold blockAddresses
  apply names_bind (preserves_liftOption _)
  intro first
  apply names_bind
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
  apply names_bind (preserves_object _ _ _)
  intro structureRoot
  apply names_bind
  · apply preserves_mapM
    intro m _
    exact preserves_bind (preserves_object _ _ _) fun _ => preserves_pure _
  intro relative
  exact names_items b structureRoot relative addresses (inspectBlock_members_fields_nodup inspected)

end VLean.EndToEnd.Encoder
