import Proof.K.Nested.Formation.Classes
import Proof.K.Nested.Generator
import Proof.K.Nested.Recursor
import Proof.K.Nested.HeaderRest

/-! The generator and the recursor checker use the same class and constructor tables.
Here the elimination universe is recovered from the header's level lookup. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation
open Swirl J0 Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open CoreSoundness (level)
open Typing (levelNames)
open Shift (readTerm)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d d' : Decoders} {block first : F} {before : Context} {groups : List SourceGroup}
  {src : Sources before groups} {p : PublicBlock} {w : RelaxedWitness} {r : Frame} {j : Nat}
  {H : Header.Tables} {T : HeaderRest.Tables}

def input (src : Sources before groups) (p : PublicBlock) (w : RelaxedWitness) : Generator.Cert :=
  ⟨src.environment, shape p w.sort, w.read, w.params, w.classes, w.gen.formerTys, w.gen.ctors,
    w.gen.pre, generatedConsts (shape p w.sort).recs w.gtys⟩

structure Columns (src : Sources before groups) (p : PublicBlock) (w : RelaxedWitness) : Prop where
  gen : w.gen = (input src p w).gen
  walked : w.data = (input src p w).walked

theorem elimination (batch : Batch key params pvs heights traces events)
    (levelAir : K.Levels.checkAir key = true) (check : HeaderRest.checkInventory key = true)
    (row : Header.Row key params pvs traces events Header.hdr j r)
    (large : p.original.large.toNat = (cell r.cur 102).val) :
    level (levelNames p.original.large) (K.Levels.read traces (cell r.cur 70)) =
      ConLeche.structElimLevel (shape p w.sort).elim (shape p w.sort).large := by
  have live := (HeaderRest.genHdr_row batch check row).active
  have view := (LevelMax.record batch levelAir
    (live.record (bus := 4) (start := 70) (width := 7) (by decide))).shape
  have tag : cell r.cur 71 = cell r.cur 102 := live.column (rhs := Swirl.Expr.cur 102) (by decide)
  have zero : cell r.cur 72 = 0 := live.poly (e := Swirl.Expr.cur 72) (by decide)
  cases eq : p.original.large with
  | false =>
    rw [eq] at large
    have read := view.isZero (tag.trans (Fin.ext large.symm))
    rw [read]
    change _ = ConLeche.structElimLevel (if p.original.large then motiveName else .anonymous) p.original.large
    rw [eq]
    rfl
  | true =>
    rw [eq] at large
    have read := view.isParam (tag.trans (Fin.ext large.symm))
    rw [read, zero]
    change _ = ConLeche.structElimLevel (if p.original.large then motiveName else .anonymous) p.original.large
    rw [eq]
    rfl

theorem columns_of_header (batch : Batch key params pvs heights traces events)
    (levelAir : K.Levels.checkAir key = true) (check : HeaderRest.checkInventory key = true)
    (row : Header.Row key params pvs traces events Header.hdr j r)
    (reader : d.readLevel = K.Levels.read traces)
    (decl : Nat → List ConLeche.Name × ConLeche.Expr)
    (data : Header.Represents d traces r H p (T.witness H d traces r p decl)) :
    Columns src p (T.witness H d traces r p decl) := by
  have elim := elimination (w := T.witness H d traces r p decl) batch levelAir check row data.large
  rw [← reader] at elim
  constructor
  · apply congrArg₂ (fun n u => ConLeche.ClassGen.mk n _ _ _ _ _ u _)
    · exact data.numParams.symm
    · exact elim
  · simp [Generator.Cert.walked, input, HeaderRest.Tables.witness, HeaderRest.GenCtorData.ctor,
      Function.comp_def]

theorem Columns.agree (columns : Columns src p w) : w.classes.map stripM = w.gen.cls.map stripM := by
  rw [columns.gen]
  rfl

theorem Columns.generated (columns : Columns src p w)
    (rows : Generator.Interprets events d traces block first (input src p w))
    (sent : Typing.Request events 371 [block, first]) :
    pubGenWithData (ConLeche.mkFEnv src.environment) (shape p w.sort) w.params w.read
      w.data = some w.gen := by
  rw [columns.gen, columns.walked]
  exact rows.gen sent

private theorem ctor_at {α : Type} {xs : List (List α)} {i j : Nat} {x : α}
    (hit : (xs.getD i [])[j]? = some x) : xs[i]?.bind (·[j]?) = some x := by
  simp only [List.getD_eq_getElem?_getD] at hit
  cases h : xs[i]? <;> simp_all

/-- Only decoded expressions and levels cross this boundary. In particular
the generator may give unused slots distinct indices. -/
theorem Columns.generatorReads (columns : Columns src p w)
    (rows : Generator.Interprets events d' traces block first (input src p w))
    (expr : ∀ i, readExpr (Arrays.withLevels d' traces) traces i = readExpr d traces i)
    (levels : d.readLevels = Arrays.readLevels traces) :
    Recursor.GeneratorReads events d traces block first p w where
  type := by
    intro i out sent
    rw [columns.gen, readTerm, ← expr]
    exact rows.genRecTy sent
  rule := by
    intro i j us out x sent hit
    obtain ⟨y, atY, result⟩ := rows.genRule sent
    have same : y = x := Option.some.inj (atY.symm.trans (ctor_at hit))
    subst y
    rw [columns.gen, levels, readTerm, ← expr]
    exact result

end VLean.K.Nested.Formation
