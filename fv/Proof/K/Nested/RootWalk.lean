import Proof.K.Nested.RootWalk.Certificate
import Proof.K.Nested.RootWalk.Container
import Proof.K.Nested.RootWalk.Seed
import Proof.K.Nested.RootWalk.View

/-! Interpretation of the second half of the `walk` family of the nested public
certificate (`docs/nested-public/walk.md`) on a checked production batch: the
39 rules from `NpImgArr` on, with the container traversals. A unit request on
any of their eighteen buses denotes the corresponding con-leche function or
predicate of `Spec/Rules/Families/NestedPublicPositiveWalk.lean`. Lookups in
the first half of the family and in other families are the fields of
`Outside`, `Views` and `Walk`. -/

set_option autoImplicit false
namespace VLean.K.Nested.RootWalk
open Swirl Expressions CoreSoundness
open Core.Families Core.Families.Nested
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Infer (Bundle Unit readE readA)
open Select (name readL)
open J0 (Digest)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {B : Bundle} {K : Block} {block first : F}

/-- The meanings of the eighteen buses at one certificate key. The root frame
opens the parameters and the holes, so the rules which abstract over them have
their meaning when these are free variables; a root request gives both facts. -/
structure Meaning (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first : F) (B : Bundle) (K : Block) : Prop where
  entry : ∀ {C i ok nPc nF : F}, Unit events 284 [block, first, C, i, ok, nPc, nF] →
    (ok = 1 ∧ ∃ cv, entryOf K.find? (name d C) (name d i) = some (cv, nPc.val, nF.val)) ∨
      (ok = 0 ∧ entryOf K.find? (name d C) (name d i) = none)
  container : ∀ {C i acc nPc : F}, Unit events 285 [block, first, C, i, acc, nPc] →
    ∃ cv caps, K.find? (name d C) = some (.indInfo cv caps) ∧
      Lists K.find? (name d C) (readN B d traces acc)
        (keptFrom K.find? (name d C) caps.ctors i.val) ∧
      nPc.val = ((keptFrom K.find? (name d C) caps.ctors i.val).head?.map (·.2.1)).getD 0
  containerRes : ∀ {C nPc cs : F}, Unit events 286 [block, first, C, nPc, cs] →
    ∃ L, ConLeche.nestContainer K.ctx (name d C) =
        some (nPc.val, L.map fun e => (e.1, e.2.2)) ∧
      Lists K.find? (name d C) (readN B d traces cs) L
  images : ∀ {pK pH pB i arr : F}, Unit events 290 [block, first, pK, pH, pB, i, arr] →
    ∀ prog : List ConLeche.NestHole, readA B d traces pK = prog.reverse.map keyTerm →
      i.val ≤ K.ctx.hiAt prog.length ∧ readA B d traces arr = RootWalk.images K prog i.val
  ctorNf : ∀ {pK pH pB hi us ds i nds cur rds rty : F},
    Unit events 291 [block, first, pK, pH, pB, hi, us, ds, i, nds, cur, rds, rty] →
    ∀ prog : List ConLeche.NestHole, readA B d traces pK = prog.reverse.map keyTerm →
      ∀ cv : ConLeche.ConstantVal, cv.name = name d i →
        ConLeche.nestCtorNf K.ctx prog hi.val (readL B traces us) (readA B d traces ds) cv
            (readA B d traces nds) (readE B d traces cur) =
          ⟨name d i, readL B traces us, readA B d traces rds, readE B d traces rty⟩
  uniform : ∀ {i : F}, Unit events 292 [block, first, i] →
    ∃ M ∈ K.shape.members, ∃ x ∈ M.ctors, x.1.name = name d i ∧
      ConLeche.nestUniformOk K.ctx x.1 = true
  fields : ∀ {isProp large s nP fvs idx j : F},
    Unit events 293 [block, first, 1, isProp, large, s, nP, fvs, idx, j] →
    ∀ {prop elim : Bool}, isProp = Occur.bit prop → large = Occur.bit elim →
      ∀ l, j.val ≤ l → ∀ fv, (readA B d traces fvs)[l]? = some fv →
        FieldOk B prop elim (level B.names (Levels.read traces s)) nP.val (readA B d traces idx) l fv
  absCtor : ∀ {i nF nf : F}, Unit events 294 [block, first, i, nF, nf] →
    ∀ x : ConLeche.ConstantVal × Nat, x.2 = nF.val →
      AbsCtorAt B.source B.stage B.params B.view K.ctx x (readE B d traces nf)
  rootTele : Openers K.params → Openers K.holes → ∀ {t j : F},
    Unit events 295 [block, first, t, j] →
    ∃ M x, K.shape.members[t.val]? = some M ∧ M.ctors[j.val]? = some x ∧
      RootTeleAt B.source B.stage B.params B.view K.rows K.ctx K.holes x
  rootFuel : Openers K.params → Openers K.holes → ∀ {t j n : F},
    Unit events 296 [block, first, t, j, n] →
    ∀ M, K.shape.members[t.val]? = some M → ∀ l, j.val ≤ l → ∀ x, M.ctors[l]? = some x →
      ∀ crest, K.crest x = some crest → n.val ≤ ConLeche.whnfWalkFuel crest
  rootWalk : Openers K.params → Openers K.holes → ∀ {t : F}, Unit events 297 [block, first, t] →
    ∃ M, K.shape.members[t.val]? = some M ∧ MemberWalk B K M
  rootLoop : Openers K.params → Openers K.holes → ∀ {t j : F},
    Unit events 298 [block, first, t, j] →
    (∀ l < t.val, ∃ M, K.shape.members[l]? = some M ∧ ∀ x ∈ M.ctors, CtorOk B K x) ∧
      ∀ i < j.val, ∃ M x, K.shape.members[t.val]? = some M ∧ M.ctors[i]? = some x ∧ CtorOk B K x
  holes : ∀ {t : F}, Unit events 299 [block, first, t] → ∀ l < t.val, HoleAt K l
  root : Unit events 300 [block, first] → RootOk B K
  seedFuel : ∀ {ds j acc : F}, Unit events 301 [block, first, ds, j, acc] →
    acc.val = RootWalk.seedFuel ((readA B d traces ds).take j.val)
  seed : Openers K.params → Openers K.holes → ∀ {i : F}, Unit events 302 [block, first, i] →
    ∃ M, K.classes[i.val]? = some M ∧
      SeedCertAt B.source B.stage B.params B.view K.rows K.ctx
        (ConLeche.nestSeedOf K.ctx K.holes M.ind M.lvls M.ds M.nPc)
  rootWalkAll : Openers K.params → Openers K.holes → ∀ {t : F},
    Unit events 303 [block, first, t] →
    ∀ l < t.val, ∃ M, K.shape.members[l]? = some M ∧ MemberWalk B K M
  seedMap : Openers K.params → ∀ {hs xs ys : F}, Unit events 304 [block, first, hs, xs, ys] →
    Openers (readA B d traces hs) →
      readA B d traces ys = (readA B d traces xs).map (seedParam K (readA B d traces hs))

theorem meaning_of_inventory
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkInventory key = true)
    (slots : Function.Injective d.slot) (reads : Outside events d traces block first B K)
    (views : Views events d traces block first B K.find?)
    (walk : Walk events d traces block first B K) (own : K.Own) :
    Meaning events d traces block first B K := by
  simp only [checkInventory, Bool.and_eq_true] at inventory
  have recordedSlots : SlotEquality events d := SlotEquality.of_injective slots
  have entries : checkEntry key = true := by simp only [inventory]
  have containers : checkContainer key = true := by simp only [inventory]
  have results : checkRes key = true := by simp only [inventory]
  have arrays : checkImg key = true := by simp only [inventory]
  have normal : checkCtorNf key = true := by simp only [inventory]
  have uniform : checkUniform key = true := by simp only [inventory]
  have fields : checkFields key = true := by simp only [inventory]
  have abs : checkAbsCtor key = true := by simp only [inventory]
  have loops : LoopChecks key := ⟨uniform, fields, abs, by simp only [inventory],
    by simp only [inventory]⟩
  have roots : RootChecks key := ⟨loops, by simp only [inventory], by simp only [inventory],
    by simp only [inventory], by simp only [inventory], by simp only [inventory]⟩
  have seeds : SeedChecks key := ⟨by simp only [inventory], by simp only [inventory],
    by simp only [inventory]⟩
  exact {
    entry := npCtorEntry_of_request store checks entries recordedSlots views
    container := npContainer_of_request store checks entries containers recordedSlots views
    containerRes := npContainerRes_of_request store checks entries containers results recordedSlots views
    images := npImgArr_of_request store checks arrays reads
    ctorNf := npCtorNf_of_request store checks arrays normal reads
    uniform := npUniform_of_request store checks uniform slots reads
    fields := fun sent _ _ prop elim _ later _ found =>
      npFields_of_request store checks fields reads.infer sent prop elim later found
    absCtor := npAbsCtor_of_request store checks fields abs reads
    rootTele := fun openP openH =>
      npRootTele_of_request store checks fields abs loops.tele reads walk openP openH
    rootFuel := fun openP openH => npRootFuel_of_request store checks roots.fuel reads walk openP openH
    rootWalk := fun openP openH =>
      npRootWalk_of_request store checks roots.fuel roots.walk reads walk own openP openH
    rootLoop := fun openP openH =>
      npRootLoop_of_request store checks loops slots reads walk own openP openH
    holes := npHoles_of_request store checks roots.holes reads
    root := npRootOk_of_request store checks roots slots reads walk own
    seedFuel := fun sent => (npSeedFuel_of_request store checks seeds.fuel sent).1
    seed := fun openP openH => npSeedOk_of_request store checks seeds slots reads walk openP openH
    rootWalkAll := fun openP openH =>
      npRootWalkAll_of_request store checks roots.fuel roots.walk roots.walks reads walk own openP openH
    seedMap := fun openP _ _ _ sent openH =>
      npSeedMap_of_request store checks seeds.map slots reads openP openH sent }

/-- All eighteen meanings on a checked production batch. Slots are numbered by
their identifiers in the batch. -/
theorem meaning_of_checked_batch {p : Equiv.Perm EndToEnd.Block} {seen : Finset EndToEnd.Block}
    {w : EndToEnd.Witness} {imports exports : EndToEnd.Digest} {trace : Trace}
    (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen w imports exports events trace)
    (stores : Stores.checkInventory key = true) (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (checks : HelperChecks key)
    (inventory : checkInventory key = true) (slot : Digest → Nat) (d : Decoders)
    (decoder : d = numbered (Judgment.decoder key params events slot w.traces))
    (reads : Outside events d w.traces block first B K)
    (views : Views events d w.traces block first B K.find?)
    (walk : Walk events d w.traces block first B K) (own : K.Own) :
    Meaning events d w.traces block first B K := by
  subst decoder
  have exprBatch := batch.expressionBatch keyChecks stores
  exact meaning_of_inventory
    ⟨exprBatch, expressions, arrays, Arrays.agrees exprBatch checks.apart.infer.levels arrays _⟩
    checks inventory (fun _ _ same => Fin.ext same) reads views walk own

/-! ## The walk facts of a relaxed certificate -/

section Certificate
variable {before : Context} {groups : List SourceGroup} {roles : Roles}
  {src : Sources before groups} {p : PublicBlock} {w : RelaxedWitness}

/-- At the former bundle of a public block, a root request gives the fields
`root` and `rootSites` of `RelaxedCertificate`. -/
theorem Meaning.root_certificate
    (meaning : Meaning events d traces block first (walkBundle roles src p)
      (certificateBlock roles src p w)) (sent : Unit events 300 [block, first]) :
    RootCertAt before.1 (formerBundle roles src p).stage (formerBundle roles src p).formals
      (formerBundle roles src p).view (RelaxedRows roles src p w) (shape p w.sort)
      (relaxedCtx src p w) w.params w.holes ∧
    RootSites (shape p w.sort) (relaxedCtx src p w) w.holes :=
  ⟨(meaning.root sent).cert, (meaning.root sent).sites⟩

/-- With a seed request for each class outside the block, a root request also
gives the field `seeds` of `RelaxedCertificate`. -/
theorem Meaning.seed_certificates
    (meaning : Meaning events d traces block first (walkBundle roles src p)
      (certificateBlock roles src p w)) (sent : Unit events 300 [block, first])
    (seeds : ∀ (i : Nat) M, w.classes[i]? = some M → M.member = none →
      ∃ code : F, code.val = i ∧ Unit events 302 [block, first, code]) :
    ∀ seed ∈ ConLeche.classSeeds (relaxedCtx src p w) w.holes w.classes,
      SeedCertAt before.1 (formerBundle roles src p).stage (formerBundle roles src p).formals
        (formerBundle roles src p).view (RelaxedRows roles src p w) (relaxedCtx src p w) seed := by
  intro seed mem
  obtain ⟨M, listed, made⟩ := List.mem_filterMap.mp mem
  split at made
  · rename_i outside
    obtain ⟨i, at'⟩ := List.getElem?_of_mem listed
    obtain ⟨code, index, request⟩ := seeds i M at' (Option.isNone_iff_eq_none.mp outside)
    obtain ⟨M', found, cert⟩ := meaning.seed (meaning.root sent).params (meaning.root sent).holes
      request
    obtain rfl : M' = M := Option.some.inj (found.symm.trans (index ▸ at'))
    exact Option.some.inj made ▸ cert
  · cases made

end Certificate

end VLean.K.Nested.RootWalk
