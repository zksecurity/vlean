import Proof.Families.NestedRelaxedValidator

/-!
# The finite producer of the full relaxed certificate

`relaxedBuild` computes the witness of a public block from its raw records alone: the result sort of
the first former, the canonical parameters, the class reading and the classes (con-leche's pure readers),
the holes, the root and seed walks (`rootCertB`, `seedB`, whose returned rows select, in the walk's own
order and by the public literal match, each class constructor's walked datum), the generator over that
data, the generated recursor types and right-hand sides, and the projection tables. It returns the witness
with the four equalities the gate's soundness reads (the class reading, the generator, the classes, the
tables), each by construction.

`relaxedCheck` then runs `relaxedGateB`. `relaxedCheck_sound`: success, together with the positive
source premises of the gate, is `RelaxedCertificate … (p.published before roles)`. No checker operation is
evaluated and no field is taken from a checker run.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRelaxedBuild
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested VLean.Core.Families.Nested.PublicCheck
open VLean.FamilySoundness.NestedRelaxedGeometry VLean.FamilySoundness.NestedRelaxedPure
  VLean.FamilySoundness.NestedRelaxedGate VLean.FamilySoundness.NestedRelaxedValidator
  VLean.FamilySoundness.NestedDecodeView VLean.FamilySoundness.NestedPublicWalkProducer
  VLean.FamilySoundness.NestedPublicRootProducer VLean.FamilySoundness.NestedPublicRowCertificate

section Build
variable {before : Context} {groups : List SourceGroup} (roles : Roles) (p : PublicBlock)
  (src : Sources before groups) (G : GateCfg)

/-- The four equalities of a built witness. -/
structure BuiltEqs (w : RelaxedWitness) : Prop where
  read : ConLeche.classRead (shape p w.sort).nP
    (ConLeche.classNPcOf (shape p w.sort) (ConLeche.mkFEnv src.environment)) (shape p w.sort).recs =
      some w.read
  gen : pubGenWithData (ConLeche.mkFEnv src.environment) (shape p w.sort) w.params w.read w.data = some w.gen
  cls : w.classes = w.gen.cls
  tables : ConLeche.blockTables (shape p w.sort) (shape p w.sort).members = some w.tables

/-- The walked datum of each class constructor: the first returned row of that constructor matching the
class literally. -/
def dataOf (sh : ConLeche.BlockShape) (view : ConLeche.Env) (rows : List ConLeche.NestCtorNf)
    (Ms : List ConLeche.TargetMajor) : Option (List (List ConLeche.Expr)) :=
  Ms.mapM fun M => M.ctors.mapM fun ctor =>
    ((rows.filter fun e => e.ctor == ctor.1.name &&
      keyMatchAtB view sh (sh.formers.map (·.type)) M e.lvls e.ds).head?).map (·.ty)

/-- **The witness, computed.** -/
def relaxedBuild : Option { w : RelaxedWitness // BuiltEqs p src w } :=
  match (shape p .zero).members.head? with
  | none => none
  | some m0 =>
  match  m0.cvT.type.stripPis ((shape p .zero).nP + m0.nIdx) with
  | some (_, .sort sort) =>
    match  ConLeche.openPisAtFvars (shape p sort).nP m0.cvT.type 0 with
    | some (params, _) =>
      match hr : ConLeche.classRead (shape p sort).nP
          (ConLeche.classNPcOf (shape p sort) (ConLeche.mkFEnv src.environment)) (shape p sort).recs with
      | some read =>
        match  pubMajors (ConLeche.mkFEnv src.environment) (shape p sort) params read with
        | some Ms =>
          match  ConLeche.nestHoles ((shape p sort).nestCtx params src.environment.find?) with
          | some holes =>
            let C : Cfg := ⟨G.natSlot, G.strSlot, (formerBundle roles src p).stage,
              (formerBundle roles src p).view, (formerBundle roles src p).formals, G.nfuel, G.ifuel, G.wfuel,
              (shape p sort).nestCtx params src.environment.find?⟩
            match rootCertB C G.gas G.mfuel (nselOf (shape p sort) params holes) (shape p sort) params holes with
            | none => none
            | some r1 =>
              match ((ConLeche.classSeeds C.ctx holes Ms).mapM fun s => seedB C G.gas (seedFuelOf s) s) with
              | none => none
              | some r2 =>
                match  dataOf (shape p sort) (ctorView src p) (r1 ++ r2.flatten) Ms with
                | none => none
                | some data =>
                  match hg : pubGenWithData (ConLeche.mkFEnv src.environment) (shape p sort) params read data with
                  | none => none
                  | some gen =>
                    match ht : ConLeche.blockTables (shape p sort) (shape p sort).members with
                    | none => none
                    | some tables =>
                      match (shape p sort).recs.zipIdx.mapM fun (_, r) =>
                          read.recCls[r]?.bind fun c => ConLeche.classGenRecTy gen c with
                      | none => none
                      | some gtys =>
                        match (shape p sort).recs.zipIdx.mapM fun (rc, r) =>
                            read.recCls[r]?.bind fun c => (gen.ctors.getD c []).mapM fun x =>
                              ConLeche.classGenRule gen
                                (ConLeche.classRecOf read.recCls (generatedConsts (shape p sort).recs gtys))
                                (rc.cvR.levelParams.map .param) c x with
                        | none => none
                        | some gens =>
                          some ⟨{ sort := sort, params := params, holes := holes, read := read,
                                  classes := gen.cls, gen := gen, tables := tables, data := data,
                                  gtys := gtys, gens := gens }, ⟨hr, hg, rfl, ht⟩⟩
          | none => none
        | none => none
      | none => none
    | none => none
  | _ => none

variable (annotations : Nat → Option Nat) (cd : Nat → Nat → Nat → Bool)

/-- **Build the witness and run the gate.** -/
def relaxedCheck : Option RelaxedWitness :=
  (relaxedBuild roles p src G).bind fun w =>
    if relaxedGateB roles annotations p src w.1 G cd = true then some w.1 else none

/-- **The finite producer is sound to the full relaxed certificate**, under the positive source premises
of the gate. -/
theorem relaxedCheck_sound
    (E : Entries before.1 G)
    (headsB : HeadSupport (beforeBundle src p).stage (beforeBundle src p).view)
    (headsF : HeadSupport (formerBundle roles src p).stage (formerBundle roles src p).view)
    (headsR : HeadSupport (ctorRowBundle roles src p).stage (ctorRowBundle roles src p).view)
    (headsC : HeadSupport (ctorRecBundle roles src p).stage (ctorRecBundle roles src p).view)
    (headsU : ∀ w : RelaxedWitness,
      HeadSupport (rulesBundle roles src p w).stage (rulesBundle roles src p w).view)
    (fresh : ∀ c ∈ p.constants, before.1.slotPrivate c.index = false ∧
      ∀ u t q, ¬before.1.constType c.index u t q)
    (hcd : ∀ i np nf, cd i np nf = true → ∃ q, before.2.ctorData i np nf q)
    {w : RelaxedWitness} (h : relaxedCheck roles p src G annotations cd = some w) :
    RelaxedCertificate roles annotations groups before p src w (p.published before roles) := by
  unfold relaxedCheck at h
  cases hb : relaxedBuild roles p src G with
  | none => simp [hb] at h
  | some q =>
    obtain ⟨w0, eqs⟩ := q
    simp only [hb, Option.bind_some] at h
    split at h
    · rename_i hg
      simp only [Option.some.injEq] at h
      subst h
      exact relaxedGate_sound roles annotations p src w0 G cd E headsB headsF headsR headsC (headsU w0)
        fresh hcd eqs.read eqs.gen eqs.cls eqs.tables hg
    · simp at h

end Build

end VLean.FamilySoundness.NestedRelaxedBuild
