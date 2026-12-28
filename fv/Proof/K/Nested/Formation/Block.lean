import Proof.K.Nested.Formation.GeneratorReads
import Proof.K.Nested.SealMembers.Reads

/-! Block-side generator inputs. The recursor names survive replacing their
types by the generated ones because both lists have the header's length. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation
open Swirl J0 Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {before : Context} {groups : List SourceGroup} {src : Sources before groups}
  {p : PublicBlock} {w : RelaxedWitness} {r : Frame} {j : Nat} {H : Header.Tables} {T : HeaderRest.Tables}

private theorem generated_names {rs : List ConLeche.RecShape} {ts : List ConLeche.Expr}
    (length : rs.length = ts.length) :
    (generatedConsts rs ts).map (·.name) = rs.map (·.cvR.name) := by
  induction rs generalizing ts with
  | nil => simp [generatedConsts]
  | cons r rs ih =>
    cases ts with
    | nil => simp at length
    | cons t ts =>
      simp only [List.length_cons, Nat.succ.injEq] at length
      simpa [generatedConsts] using ih length

/-- Both the table rows and the public entries refer to the unshifted
declaration types. The syntax bounds therefore transfer to every entry. -/
theorem memberBounds (data : Header.Represents d traces r H p w)
    (scope : Typing.BlockScope before p) :
    ∀ x ∈ H.members,
      exprLpb (readExpr d traces x.type) ≤ (cell r.cur 136).val ∧
      ∀ y ∈ x.ctors, exprLpb (readExpr d traces y.type) ≤ (cell r.cur 136).val := by
  intro x mem
  have found := List.mem_map_of_mem (f := Header.MemData.fields d traces) mem
  rw [← data.members] at found
  obtain ⟨m, hm, eq⟩ := List.mem_map.mp found
  obtain ⟨i, hit⟩ := List.getElem?_of_mem hm
  simp only [Header.memberFields, Header.MemData.fields, Prod.mk.injEq] at eq
  rw [← data.numUniverses, ← eq.2.2.1]
  refine ⟨SealMembers.former_bound scope.bounds hit, ?_⟩
  intro y hy
  have member := List.mem_map_of_mem (f := Header.CtorData.fields d traces) hy
  rw [← eq.2.2.2] at member
  obtain ⟨c, hc, same⟩ := List.mem_map.mp member
  obtain ⟨k, hitCtor⟩ := List.getElem?_of_mem hc
  have ty := congrArg (·.2.2) same
  change c.type = readExpr d traces y.type at ty
  rw [← ty]
  exact SealMembers.ctor_bound scope.bounds hit hitCtor

theorem matches_of_header (data : Header.Represents d traces r H p w)
    (rep : HeaderRest.Represents d traces r H T p w)
    (levels : HeaderRest.HeaderLevels traces r) (scope : Typing.BlockScope before p)
    (reader : Arrays.withLevels d traces = d)
    {names : Nat → ConLeche.Name} {isK : Nat → Bool} (block : p = H.publicBlock d traces r names isK) :
    Generator.Matches d traces r H names isK w.sort (input src p w) where
  shape := by rw [reader, ← block]; rfl
  recs := by
    refine generated_names ?_
    have size := congrArg List.length data.recursors
    simp only [List.length_map] at size
    change (shape p w.sort).recs.length = w.gtys.length
    rw [data.gtys]
    simp [shape, size]
  classes := rep.recCls
  shift := by
    change _ = (List.range _).map (fun i => Level.param (i + p.original.large.toNat))
    rw [data.large]
    exact levels.shifted
  bounded := by rw [reader]; exact memberBounds data scope

end VLean.K.Nested.Formation
