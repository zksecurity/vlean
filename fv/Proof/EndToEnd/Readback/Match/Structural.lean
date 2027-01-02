import Proof.EndToEnd.Readback.Match.Scope.Address
import Proof.EndToEnd.Readback.Unique
import Proof.EndToEnd.Selection.Basis.Block
import Proof.K.Nested.Formation.SourceGroup.Join

/-! Structural roots in a single submitted context.

The first specification commits to the first former's name. The final
context table has one address at that name. Opening this address recovers
the same bound root for every block with that structural root. This gives
interface agreement on submitted members, without a join on bound roots.
It requires both observations to belong to the same consumer context. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open Swirl J0 K.Expressions
open K.Nested.Formation.SourceGroup (MemberAddress bound_eq)
open private declNames resolveClaim encodeDeclaration from Proof.EndToEnd.Encoder
open private build_bind_iff Preserves preserves_bind preserves_pure preserves_nameHash
  preserves_termHash preserves_mapM preserves_object from Proof.EndToEnd.EncodingSchedule

namespace Encoder
open Selection.Basis (specHash)
open private BlockShape.members Member.address BlockShape.projection from
  Proof.EndToEnd.Encoder.Declaration
open private preserves_entry preserves_item from Proof.EndToEnd.Readback.Match.Block

variable {log : J0.Log} {s f : Schedule} {ds : Array Digest} {mode : TermMode}

private def SpecName (log : J0.Log) (spec : J0.Digest) (n : ConLeche.Name) : Prop :=
  ∃ h name tail, Absorb log J0.zero (h :: name :: tail) spec ∧ ReadsName log name n

private def FirstName (log : J0.Log) (root : J0.Digest) (n : ConLeche.Name) : Prop :=
  ∃ h spec tail, Absorb log J0.zero (h :: spec :: tail) root ∧ SpecName log spec n

private theorem FirstName.unique {root : J0.Digest} {n m : ConLeche.Name} (good : ¬Bad log)
    (left : FirstName log root n) (right : FirstName log root m) : n = m := by
  obtain ⟨_,_,_,l,_,_,_,hl,nl⟩ := left
  obtain ⟨_,_,_,r,_,_,_,hr,nr⟩ := right
  have eq := (blocks_of_absorb good l).symm.trans (blocks_of_absorb good r)
  cases (List.cons.inj (List.cons.inj eq).2).1
  have eq := (blocks_of_absorb good hl).symm.trans (blocks_of_absorb good hr)
  cases (List.cons.inj (List.cons.inj eq).2).1
  exact nl.eq.symm.trans nr.eq

private theorem ctor_step (mode : TermMode) (c : Member) :
    Preserves (do return [← nameHash c.cv.name, ← termHash mode c.cv]) :=
  preserves_bind (preserves_nameHash _) fun _ =>
    preserves_bind (preserves_termHash _ _) fun _ => preserves_pure _

private theorem spec_step (mode : TermMode) (x : Member × List Member) :
    Preserves (specHash mode x) :=
  preserves_bind (preserves_nameHash _) fun _ =>
    preserves_bind (preserves_termHash _ _) fun _ =>
      preserves_bind (preserves_mapM _ (fun c _ => ctor_step mode c)) fun _ =>
        preserves_object _ _ _

private theorem spec_name {x : Member × List Member} {i : Ref}
    (good : ¬Bad log) (wf : s.WellFormed)
    (built : (specHash mode x).run s = some (i,f)) (done : Logged log ds f) :
    SpecName log (digestAt ds i) x.1.cv.name := by
  unfold specHash at built
  obtain ⟨_,_,name,rest⟩ := build_bind_iff.mp built
  obtain ⟨_,_,type,rest⟩ := build_bind_iff.mp rest
  obtain ⟨_,_,ctors,last⟩ := build_bind_iff.mp rest
  have n := preserves_nameHash _ wf name
  have t := preserves_termHash _ _ n.1 type
  have c := preserves_mapM _ (fun c _ => ctor_step mode c) t.1 ctors
  obtain ⟨early,hash⟩ := done.object last
  have named := (read_name good name ((early.restrict t.1 c.2).restrict n.1 t.2)).2
  simp only [List.cons_append, List.nil_append, List.map_cons] at hash
  exact ⟨_,_,_,hash,named⟩

private theorem entries {b : BlockShape} {block : Ref} {xs : List Member} {ys : Addresses}
    (made : List.Forall₂ (TableEntry log ds b 54 addressFields [block]) xs ys) :
    ∀ a ∈ ys, ∃ header, Absorb log J0.zero [header, digestAt ds block] (digestAt ds a.2.digest) := by
  induction made with
  | nil => simp
  | cons one _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact ⟨_,one.opened⟩
    exact ih _ h

private theorem first_name {addresses table : Addresses} {b : BlockShape}
    (good : ¬Bad log) (numbered : b.Numbered) (wf : s.WellFormed)
    (built : (blockAddresses addresses b).run s = some (table, f)) (h : Logged log ds f) :
    ∃ root interfaces bound n a, FirstName log root n ∧ (n,a) ∈ table ∧
      Hash log 58 [root,interfaces] bound ∧
      ∀ p ∈ table, ∃ header, Absorb log J0.zero [header,bound] (digestAt ds p.2.digest) := by
  unfold blockAddresses at built
  obtain ⟨first, _, makeFirst, tail⟩ := build_bind_iff.mp built
  obtain ⟨head, rfl⟩ := built_option makeFirst
  clear built makeFirst
  obtain ⟨specs, _, makeSpecs, tail⟩ := build_bind_iff.mp tail
  obtain ⟨structureRoot, _, makeStructure, tail⟩ := build_bind_iff.mp tail
  obtain ⟨relative, _, makeRelative, tail⟩ := build_bind_iff.mp tail
  obtain ⟨items, _, makeItems, tail⟩ := build_bind_iff.mp tail
  obtain ⟨interfaceRoot, _, makeRoot, tail⟩ := build_bind_iff.mp tail
  obtain ⟨block, _, makeBlock, makeTable⟩ := build_bind_iff.mp tail
  let mode : TermMode := ⟨addresses, b.formers.map (fun m => (m.cv.name, m.i, first.cv.levelParams.length))⟩
  have stepSpecs := preserves_mapM _ (fun x _ => spec_step mode x) wf makeSpecs
  have stepStructure := preserves_object _ _ _ stepSpecs.1 makeStructure
  have stepRelative := preserves_mapM _ (fun m _ => preserves_entry m 60 [] []) stepStructure.1 makeRelative
  have stepItems := preserves_mapM _ (fun m _ => preserves_item m _) stepRelative.1 makeItems
  have stepRoot := preserves_object _ _ _ stepItems.1 makeRoot
  have stepBlock := preserves_object _ _ _ stepRoot.1 makeBlock
  have stepTable := preserves_mapM _ (fun m _ => preserves_entry m 54 addressFields [block]) stepBlock.1 makeTable
  obtain ⟨rootLog, blockHash⟩ := logged_hash makeBlock (h.restrict stepBlock.1 stepTable.2)
  obtain ⟨itemLog, _, _⟩ := logged_scalar makeRoot rootLog
  have relativeLog := itemLog.restrict stepRelative.1 stepItems.2
  obtain ⟨specLog, structureHash⟩ := (relativeLog.restrict stepStructure.1 stepRelative.2).object makeStructure
  have builtSpecs := mapM_logged (view := id) (P := fun (x : Member × List Member) i =>
    SpecName log (digestAt ds i) x.1.cv.name) wf (spec_step mode)
    (fun w step endLog => spec_name good w step endLog) makeSpecs specLog
  have outer := mapM_logged (view := id) stepBlock.1 (fun m => preserves_entry m 54 addressFields [block])
    (fun _ step endLog => entry_of_run addressFields step endLog) makeTable h
  rw [List.map_id] at builtSpecs outer
  have all := entries outer
  obtain ⟨ms,heads⟩ := List.head?_eq_some_iff.mp head
  obtain ⟨cs,css,groups⟩ := List.exists_cons_of_ne_nil (show b.constructors ≠ [] from by
    intro no
    have eq := numbered.groups
    simp [heads,no] at eq)
  simp only [heads,groups,List.zip_cons_cons] at builtSpecs
  simp only [BlockShape.members,heads,List.cons_append] at outer
  cases builtSpecs with
  | cons named _ =>
    cases outer with
    | cons paired _ =>
      refine ⟨_,_,_,_,_,?_,List.mem_cons_self,blockHash,all⟩
      rw [paired.name]
      exact ⟨_,_,_,structureHash,named⟩

private theorem first_of_member {claim : Claim} {root x z : J0.Digest} {i : F}
    (good : ¬Bad log) (functional : Functional log) (context : ContextAddress log claim z)
    (member : MemberAddress log root x i z) :
    ∃ a bound header, ContextAddress log claim a ∧ FirstName log root (addressName log a) ∧
      Hash log 58 [root,x] bound ∧ Absorb log J0.zero [header,bound] a := by
  obtain ⟨_, _, _, ds, _, _, _, table, _, n, record, run, resolved, built, found, rfl⟩ := context
  obtain ⟨bound,hashed,opened⟩ := member
  obtain ⟨d,mem,owns⟩ := List.mem_flatMap.mp
    ((run.table_lookup_iff good resolved built).mp ⟨record,found⟩)
  obtain ⟨_,_,_,_,at_⟩ := run.encoded_at good resolved built mem
  have point {tag : F} (kind : pointTag d = some tag)
      (declared : declNames d = [(pointHeader d).name]) : False := by
    obtain ⟨own, hit, _, _, _, _, _, pointHash, _⟩ :=
      at_.point good (contextNames_of_log claim good run resolved built) kind
    rw [declared, List.mem_singleton] at owns
    obtain rfl := Option.some.inj (hit.symm.trans (owns ▸ found))
    have impossible := (blocks_of_absorb good opened).symm.trans (blocks_of_absorb good pointHash)
    simp only [List.cons.injEq, List.nil_eq, reduceCtorEq, and_false] at impossible
  cases d with
  | axiomDecl | defnDecl | thmDecl | opaqueDecl => exact (point rfl rfl).elim
  | quotDecl kind cv =>
    obtain ⟨_, all⟩ := run.quotient_package good functional resolved built
    obtain ⟨_, _, own, hit, quot⟩ := all mem
    obtain rfl := List.mem_singleton.mp owns
    obtain rfl := Option.some.inj (hit.symm.trans found)
    have impossible := (blocks_of_absorb good opened).symm.trans (blocks_of_absorb good quot)
    exact absurd (List.cons.inj (List.cons.inj impossible).1).1 (by decide)
  | indDecl records params =>
    have made := at_.built
    rw [encodeDeclaration] at made
    obtain ⟨b, _, inspect, tail⟩ := build_bind_iff.mp made
    obtain ⟨inspected, rfl⟩ := built_option inspect
    obtain ⟨new, last, step, done⟩ := build_bind_iff.mp tail
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done)
    obtain ⟨rows, _, _, _, _, reading⟩ :=
      block_reading inspected at_.wellFormed step at_.logged
    obtain ⟨r, row, rfl⟩ := reading.row_of_name inspected owns
    obtain rfl := Option.some.inj ((reading.lookup_final at_ row).symm.trans found)
    obtain ⟨s,y,k,m,a,hname,inside,hb,all⟩ :=
      first_name good reading.numbered at_.wellFormed step at_.logged
    have here : r.outer ∈ new := reading.table ▸ List.mem_map_of_mem row
    obtain ⟨_,this⟩ := all _ here
    have eq := (blocks_of_absorb good this).symm.trans (blocks_of_absorb good opened)
    obtain rfl := (List.cons.inj (List.cons.inj eq).2).1
    obtain ⟨rfl,rfl⟩ := bound_eq good hb hashed
    obtain ⟨h,head⟩ := all _ inside
    have lookup := at_.lookup (List.mem_append_left _ inside)
    refine ⟨_,_,h,⟨_,_,_,_,_,_,_,_,_,_,_,run,resolved,built,lookup,rfl⟩,?_,hb,head⟩
    rwa [(run.table_named good resolved built).lookup lookup]

end Encoder

open J0.Encoding (logOf)
open Encoder (addressName)

variable {p : Equiv.Perm Block} {seen : Finset Block} {claim : Claim}
  {root x y a b : J0.Digest} {i j : F}

/-- Two former addresses in one consumer context with a shared structural
root have a shared interface, even at different positions. -/
theorem ContextAddress.interface_eq (good : ¬Bad (logOf p seen))
    (left : ContextAddress (logOf p seen) claim a) (right : ContextAddress (logOf p seen) claim b)
    (one : MemberAddress (logOf p seen) root x i a)
    (two : MemberAddress (logOf p seen) root y j b) : x = y := by
  have functional := functional_logOf p seen
  obtain ⟨_,_,_,here,first,h1,opened⟩ := Encoder.first_of_member good functional left one
  obtain ⟨_,_,_,there,second,h2,opened'⟩ := Encoder.first_of_member good functional right two
  obtain rfl := here.unique there good (first.unique good second)
  have eq := (blocks_of_absorb good opened).symm.trans (blocks_of_absorb good opened')
  cases (List.cons.inj (List.cons.inj eq).2).1
  exact (bound_eq good h1 h2).2

open K.Nested.Formation.SourceGroup.Join (Requests Compatible)

/-- It suffices to find one submitted former for each interface observed
under the structural root. Its position may differ from the requested one. -/
theorem compatible_of_context (good : ¬Bad (logOf p seen))
    {R : Requests} {slot : J0.Digest → Nat} {typed : Nat → Prop}
    (covered : ∀ {x i a}, R x i a → ∃ j d,
      ContextAddress (logOf p seen) claim d ∧ MemberAddress (logOf p seen) root x j d) :
    Compatible R slot typed := by
  intro x y i j a b left right _
  obtain ⟨_,_,first,one⟩ := covered left
  obtain ⟨_,_,second,two⟩ := covered right
  exact first.interface_eq good second one two

end VLean.EndToEnd

#print axioms VLean.EndToEnd.ContextAddress.interface_eq
#print axioms VLean.EndToEnd.compatible_of_context
