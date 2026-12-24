import Proof.K.Nested.SealMembers.Inventory
import Proof.K.Nested.Occur
import Proof.K.Nested.Tele
import Proof.K.Nested.Typing.Normalized
import Proof.K.Nested.Recursor.Common
import Proof.K.Judgment.Projection.Tail

/-! The readings which the member and constructor checks make of the other
certificate families, and the inputs that their interpretations share.

`EntryReads` states what a header, member, constructor or recursor entry
denotes in the public block and the witness, beyond `View.BlockTables`.
`SealMembers/Header.lean` derives it from the header rows of the same batch.
`FieldReads` is the lookup of the field sorts (bus 293, `NpFields`), which the
walk family provides. Neither states a clause that these rules check. -/

set_option autoImplicit false
namespace VLean.K.Nested.SealMembers
open Swirl Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open CoreSoundness (Names term level)
open Shift (readTerm readTerms)
open Substitution (substExpr positionalLookup)
open Typing (levelNames Request)

/-! ### Entries of the certificate -/

/-- The entries read by these rules at one certificate key, beyond
`View.BlockTables`. -/
structure EntryReads (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (b first : F) (p : PublicBlock) (w : RelaxedWitness) : Prop where
  header : ∀ {q nu np l nm nr na ns nc nmin nrt nt rp sort isProp rec},
    Request events 222 [b, first, q, nu, np, l, nm, nr, na, ns, nc, nmin, nrt, nt, rp, sort, isProp, rec] →
    p.original.members.length = nm.val ∧ p.recPrefix = rp.val ∧
      w.sort = level (levelNames p.original.large) (d.readLevel sort) ∧
      isProp = Occur.bit (shape p w.sort).isProp ∧ p.original.recursive = (rec != 0)
  arrays : ∀ {ps holes tHoles phs chs idLv shLv recLv elim names recs apps},
    Request events 223 [b, first, ps, holes, tHoles, phs, chs, idLv, shLv, recLv, elim, names, recs, apps] →
    w.params = readTerms (levelNames p.original.large) d traces ps ∧
      d.readLevels idLv = universes p.original.numUniverses 0 ∧
      d.readLevels shLv = universes p.original.numUniverses p.original.large.toNat
  slots : Occur.readSlots d traces b = p.original.members.map (·.former.index)
  member : ∀ {t slot ni nc ty tyR}, Request events 226 [b, first, t, slot, ni, nc, ty, tyR] →
    readExpr d traces tyR = substExpr
      (positionalLookup (universes p.original.numUniverses p.original.large.toNat)) (readExpr d traces ty)
  ctor : ∀ {t j slot nf ty tyR}, Request events 227 [b, first, t, j, slot, nf, ty, tyR] →
    readExpr d traces tyR = substExpr
      (positionalLookup (universes p.original.numUniverses p.original.large.toNat)) (readExpr d traces ty)
  recursor : ∀ {t slot ni tgt nr ty cls gty m},
    Request events 228 [b, first, t, slot, ni, tgt, nr, ty, cls, gty] →
    p.original.members[t.val]? = some m → m.recursor.type = readExpr d traces ty

/-- `NpFields` (bus 293) at the bundle of the constructor types, from the
first field on: the sorts of the opened fields `fvs`, against the index
arguments `idx` (`docs/nested-public/contract.md` §1.11). -/
def FieldReads (events : List Event) (d : Decoders) (traces : List (Option Trace)) (b first : F)
    (source : Environment) (large : Bool) (S : StageBundle) : Prop :=
  ∀ {isProp elim : Bool} {s np fvs idx : F},
    Request events 293 [b, first, 1, Occur.bit isProp, Occur.bit elim, s, np, fvs, idx, 0] →
    FieldsAt source S.stage S.formals S.view isProp elim (level (levelNames large) (d.readLevel s)) np.val
      (readTerms (levelNames large) d traces fvs) (readTerms (levelNames large) d traces idx)

/-! ### The layouts of the providers used -/

/-- The layout checks of the K providers whose proofs these rules use, besides
the typing family. -/
structure HelperChecks (key : OracleCircuit) : Prop where
  get : Arrays.checkGet key = true
  concat : Judgment.Stuck.checkConcat key = true
  spine : Spine.checkInventory key = true
  tail : Judgment.Projection.checkTail key = true
  strip : Tele.checkStrip key = true
  piAll : Tele.checkPiAll key = true
  opened : Tele.checkOpen key = true
  one : Shift.checkOne key = true
  bvarSeq : Tele.checkBvarSeq key = true
  drop : Tele.checkDrop key = true
  take : ArrayOps.checkTake key = true
  mention : Occur.checkMent key = true
  piMention : Occur.checkPiDomMent key = true

/-- The inputs shared by the rules at one certificate key. -/
structure Setting (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (heights : List (Option Nat)) (traces : List (Option Trace)) (events : List Event)
    (d : Decoders) (b first : F) (p : PublicBlock) (w : RelaxedWitness) : Prop where
  store : Store key params pvs heights traces events d
  checked : checkInventory key = true
  helpers : HelperChecks key
  members : Occur.IndMemberReads events d.slot (Arrays.readArray d traces)
  block : View.BlockTables events d traces b first p w
  entries : EntryReads events d traces b first p w
  bounds : ∀ e ∈ p.original.formers ++ p.original.constructors,
    Syntax p.original.numUniverses e.constant.type

/-! ### Reading terms -/

/-- The universe arguments of a former or constructor at the certificate's
names are the block's parameters. -/
theorem level_universes (n : Nat) (large : Bool) :
    (universes n large.toNat).map (level (levelNames large)) = (formals n).map .param := by
  cases large <;>
    simp [universes, formals, level, levelNames, indexNames, Function.comp_def, Nat.add_comm 1]

/-- The type of an entry, as the certificate reads its stored shifted copy. -/
theorem shifted_type {p : PublicBlock} {ty tyR : F} {d : Decoders} {traces : List (Option Trace)}
    (small : exprLpb (readExpr d traces ty) ≤ p.original.numUniverses)
    (shifted : readExpr d traces tyR = substExpr
      (positionalLookup (universes p.original.numUniverses p.original.large.toNat)) (readExpr d traces ty)) :
    readTerm (levelNames p.original.large) d traces tyR =
      encode (formals p.original.numUniverses) (readExpr d traces ty) := by
  rw [Shift.readTerm, shifted]
  exact Typing.term_shifted (by simp [universes, Nat.add_comm]) small

theorem piBinders_term (names : Names) (e : VLean.Expr) :
    (term names id e).piBinders =
      ((fieldPiSpine e).1.map (term names id), term names id (fieldPiSpine e).2) := by
  induction e <;> simp_all [term, ConLeche.Expr.piBinders, fieldPiSpine]

theorem sort_of_term {names : Names} {e : VLean.Expr} {u : ConLeche.Level}
    (read : term names id e = .sort u) : ∃ v, e = .sort v := by
  cases e <;> simp_all [term]

/-- The entries of the original block, at the positions of the loops. -/
theorem former_bound {p : PublicBlock} {nu t : Nat} {m : Member}
    (bounds : ∀ e ∈ p.original.formers ++ p.original.constructors, Syntax nu e.constant.type)
    (hit : p.original.members[t]? = some m) : exprLpb m.former.type ≤ nu := by
  refine (bounds ⟨m.former, .former t, p.original.numUniverses⟩ (List.mem_append_left _ ?_)).2.2
  exact List.mem_map.mpr ⟨(m, t), List.mem_zipIdx_iff_getElem?.mpr hit, rfl⟩

theorem ctor_bound {p : PublicBlock} {nu t j : Nat} {m : Member} {x : Constructor}
    (bounds : ∀ e ∈ p.original.formers ++ p.original.constructors, Syntax nu e.constant.type)
    (hit : p.original.members[t]? = some m) (hitCtor : m.ctors[j]? = some x) : exprLpb x.type ≤ nu := by
  refine (bounds ⟨x.toConstant, .ctor t j, p.original.numUniverses⟩ (List.mem_append_right _ ?_)).2.2
  exact List.mem_flatMap.mpr ⟨(m, t), List.mem_zipIdx_iff_getElem?.mpr hit,
    List.mem_map.mpr ⟨(x, j), List.mem_zipIdx_iff_getElem?.mpr hitCtor, rfl⟩⟩

/-- The entry that a unit Get request reads from an array. -/
theorem get_term {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {d : Decoders}
    (store : Store key params pvs heights traces events d) (get : Arrays.checkGet key = true)
    (names : Names) {xs i x : F} (sent : Request events 8 [xs, i, x]) :
    (readTerms names d traces xs)[i.val]? = some (readTerm names d traces x) := by
  have index {xs : List VLean.Expr} {i : Nat} {e : VLean.Expr} (h : Core.Get xs i e) : xs[i]? = some e := by
    induction h with
    | get_last p x i len =>
      obtain rfl : i = p.length := by simpa using len.symm
      simp
    | get_prev p x tail i before _ ih =>
      rw [List.getElem?_append_left (by simpa using before)]
      exact ih
  have at_ := index (Arrays.get store.batch store.arrays get sent (readExpr d traces))
  simp only [readTerms, readTerm, List.getElem?_map]
  exact congrArg (Option.map (term names id)) at_

end VLean.K.Nested.SealMembers
