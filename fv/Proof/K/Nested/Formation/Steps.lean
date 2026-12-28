import Proof.K.Nested.Formation.Traversal
import Proof.K.Nested.Formation.WalkTables

/-! The walk's table-independent inputs. The constructor normalization
request sees the same sequence of applied constants as the frame stack. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation
open Swirl Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Infer (Bundle Unit readA readE)
open Walk (holesOf readProg holeOf keyOf)
open RootWalk (keyTerm certificateBlock walkBundle)
open Select (name readL)
variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {B : Bundle} {K : RootWalk.Block} {block first : F}
  {before : Context} {groups : List SourceGroup} {roles : Roles}
  {src : Sources before groups} {p : PublicBlock} {w : RelaxedWitness}

theorem stackKeys {keys holes bases : List ConLeche.Expr}
    (hs : holes.length = keys.length) (bs : bases.length = keys.length)
    (keyed : ∀ x ∈ keys, ∃ n us, x.getAppFn = .const n us) :
    keys = (holesOf keys holes bases).map keyTerm := by
  induction keys generalizing holes bases with
  | nil => simp [holesOf]
  | cons x xs ih =>
    cases holes with
    | nil => simp at hs
    | cons h hs' =>
      cases bases with
      | nil => simp at bs
      | cons b bs' =>
        obtain ⟨n, us, fn⟩ := keyed x List.mem_cons_self
        rw [holesOf, List.map_cons]
        refine congrArg₂ List.cons ?_ (ih (Nat.succ.inj hs) (Nat.succ.inj bs)
          (fun y mem => keyed y (List.mem_cons_of_mem _ mem)))
        simpa only [keyTerm, holeOf, keyOf, fn] using (ConLeche.Expr.mkAppN_getApp x).symm

theorem ctorNormalization (set : Compare.Setting key params pvs heights traces events d)
    (inv : Checks key) (outside : RootWalk.Outside events d traces block first B K)
    {pK pH pB hi us ds i nds cur rds rty : F}
    (sent : Unit events 291 [block, first, pK, pH, pB, hi, us, ds, i, nds, cur, rds, rty])
    (stack : Walk.Stack B d traces pK pH pB) :
    ∀ cv : ConLeche.ConstantVal, cv.name = name d i →
      ConLeche.nestCtorNf K.ctx (readProg B d traces pK pH pB) hi.val (readL B traces us)
          (readA B d traces ds) cv (readA B d traces nds) (readE B d traces cur) =
        ⟨name d i, readL B traces us, readA B d traces rds, readE B d traces rty⟩ := by
  have layout := inv.walkRows
  simp only [RootWalk.checkInventory, Bool.and_eq_true] at layout
  have same := Typing.withLevels_eq set.readLevel set.readLevels
  refine RootWalk.npCtorNf_of_request (same.symm ▸ set.store) inv.walk (by simp only [layout])
    (by simp only [layout]) outside sent _ ?_
  rw [readProg, List.reverse_reverse]
  exact stackKeys stack.holes stack.bases stack.keyed

theorem walkIndex (entries : View.BlockTables events d traces block first p w)
    {t slot nIdx nCtors ty tyR : F}
    (sent : Unit events 226 [block, first, t, slot, nIdx, nCtors, ty, tyR]) :
    (relaxedCtx src p w).nIdxs[t.val]? = some nIdx.val := by
  obtain ⟨m, found, _, count, _⟩ := entries.members sent
  simp only [relaxedCtx, ConLeche.BlockShape.nestCtx, ConLeche.BlockShape.nIdxs, shape, List.getElem?_map, found, Option.map_some]
  exact congrArg some count

theorem walkNamed (src : Sources before groups) (p : PublicBlock) (w : RelaxedWitness) :
    .anonymous ∉ (relaxedCtx src p w).names := by
  simp only [relaxedCtx, ConLeche.BlockShape.nestCtx, ConLeche.BlockShape.memberNames, shape,
    List.map_map, List.mem_map]
  rintro ⟨m, _, eq⟩
  contradiction

theorem walkNorm (set : Compare.Setting key params pvs heights traces events d)
    (normal : Typing.Normalized events d traces block first roles src p w)
    {h e nf : F} (sent : Unit events 260 [block, first, 1, h, e, nf]) :
    let B := walkBundle roles src p
    NormalAt B.stage B.params B.view (readE B d traces e) (readE B d traces nf) := by
  have same := Typing.withLevels_eq set.readLevel set.readLevels
  dsimp only [readE]
  rw [same]
  exact normal.normal sent

end VLean.K.Nested.Formation
