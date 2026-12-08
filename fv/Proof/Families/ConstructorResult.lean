import Proof.Families.FieldOpening
import ConLeche.Model.Inductives.StructBody
import ConLeche.Semantics.EvalGen

set_option autoImplicit false
namespace VLean.TermAdmission
open ConLeche (Name)
open ConLeche.Sem ConLeche.Model

-- Closing the fresh parameter restores the raw term. At the terminal
-- of the whole constructor no bound variable lies outside its telescope.
private theorem closeFresh {d : Nat} (e : ConLeche.Expr) (k : Nat)
    (fv : e.fvarsBelow d) (bv : e.looseBVarsBounded (k+1) = true) :
    (e.instantiate1 (.fvar d (.sort .zero)) k).abstract1 d k = e := by
  induction e generalizing k <;> simp_all [ConLeche.Expr.fvarsBelow,ConLeche.Expr.looseBVarsBounded,
    ConLeche.Expr.instantiate1,ConLeche.Expr.abstract1]
  case bvar i =>
    by_cases h : i = k
    · simp [h,ConLeche.Expr.abstract1]
    · have lt : i < k := by omega
      simp [h,Nat.not_lt_of_ge (Nat.le_of_lt lt),ConLeche.Expr.abstract1]
  case fvar => omega

private theorem closeApps (f : ConLeche.Expr) (xs : List ConLeche.Expr) (d k : Nat) :
    (ConLeche.Expr.mkAppN f xs).abstract1 d k =
      ConLeche.Expr.mkAppN (f.abstract1 d k) (xs.map (·.abstract1 d k)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (.app f x)

private theorem paramStep (nf n : Nat) :
    ConLeche.structPsAt nf (n+1) = .bvar (n+nf) :: ConLeche.structPsAt nf n := by
  simp only [ConLeche.structPsAt,List.range_succ_eq_map,List.map_cons,List.map_map]
  congr 1
  · congr 1; omega
  · apply List.map_congr_left
    intro i hi
    simp only [Function.comp_apply]; congr 1; omega

private theorem closeResult (name : Name) (us : List ConLeche.Level) (nf d rem : Nat) :
    (ConLeche.Expr.mkAppN (.const name us) (ConLeche.nestPhs (d+1) ++ ConLeche.structPsAt nf rem)).abstract1 d (rem+nf) =
      ConLeche.Expr.mkAppN (.const name us) (ConLeche.nestPhs d ++ ConLeche.structPsAt nf (rem+1)) := by
  rw [closeApps,paramStep]
  congr 1
  simp only [ConLeche.nestPhs,List.range_succ,List.map_append,List.map_cons,List.map_nil,List.map_map,List.append_assoc]
  have pre : ((List.range d).map (fun i => (ConLeche.Expr.fvar i (.sort .zero)).abstract1 d (rem+nf))) =
      (List.range d).map (fun i => ConLeche.Expr.fvar i (.sort .zero)) := by
    apply List.map_congr_left
    intro i hi
    simp [ConLeche.Expr.abstract1,Nat.ne_of_lt (List.mem_range.mp hi)]
  have tail : (ConLeche.structPsAt nf rem).map (·.abstract1 d (rem+nf)) = ConLeche.structPsAt nf rem := by
    simp [ConLeche.structPsAt,List.map_map,Function.comp_def,ConLeche.Expr.abstract1]
  simp only [Function.comp_def,pre,tail,List.singleton_append]
  simp [ConLeche.Expr.abstract1]

private def variables (d n : Nat) := (List.range' d n).map fun i => ConLeche.Expr.fvar i (.sort .zero)

private theorem recoverIndexedParams (name : Name) (us : List ConLeche.Level) {nf : Nat}
    (rem d : Nat) {T B : ConLeche.Expr} {ds indices : List ConLeche.Expr}
    (fv : T.fvarsBelow d) (bv : T.looseBVarsBounded 0 = true)
    (openP : ConLeche.instPisWith (variables d rem) T = some B)
    (closedFields : B.stripPis nf = some (ds,ConLeche.Expr.mkAppN (.const name us) (ConLeche.nestPhs (d+rem) ++ indices))) :
    ∃ bs rawIndices, T.stripPis (rem+nf) = some (bs,ConLeche.Expr.mkAppN (.const name us)
      (ConLeche.nestPhs d ++ ConLeche.structPsAt nf rem ++ rawIndices)) ∧ rawIndices.length = indices.length := by
  induction rem generalizing d T with
  | zero =>
    obtain rfl : T = B := Option.some.inj openP
    exact ⟨ds,indices,by simpa [ConLeche.structPsAt] using closedFields,rfl⟩
  | succ rem ih =>
    cases T <;> try contradiction
    case forallE a body =>
      let x := ConLeche.Expr.fvar d (.sort .zero)
      have op : ConLeche.instPisWith (variables (d+1) rem) (body.instantiate1 x) = some B := openP
      have hfv : (body.instantiate1 x).fvarsBelow (d+1) := ConLeche.Expr.fvarsBelow_instantiate1 0 fv.2
      have closed : body.looseBVarsBounded 1 = true := (Bool.and_eq_true_iff.mp bv).2
      have hbv : (body.instantiate1 x).looseBVarsBounded 0 = true :=
        ConLeche.looseBVarsBounded_instantiate1 body 0 closed
      obtain ⟨bs,previous,read,count⟩ := ih (d+1) hfv hbv op (by simpa [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using closedFields)
      have someRaw := ConLeche.Verify.stripPis_instantiate1_fvar_isSome_rev (rem+nf) (e := body) 0 (by rw [read]; rfl)
      obtain ⟨⟨raw,r⟩,strip⟩ := Option.isSome_iff_exists.mp someRaw
      have terminal := (ConLeche.Expr.stripPis_instantiate1_eq _ 0 strip read).1
      have tail := stripPis_snd_eq_piBody _ strip
      have rfv : r.fvarsBelow d := tail ▸ fvarsBelow_piBodyE _ fv.2
      have rbv : r.looseBVarsBounded (rem+nf+1) = true := by
        rw [tail]; simpa [Nat.add_comm] using piBody_bounded (rem+nf) (k := 1) closed
      have recovered := congrArg (fun e => ConLeche.Expr.abstract1 e d (rem+nf)) terminal
      simp only [Nat.zero_add] at recovered
      have unroll (indices : List ConLeche.Expr) :
          ((ConLeche.Expr.mkAppN (.const name us)
            (ConLeche.nestPhs (d+1) ++ ConLeche.structPsAt nf rem ++ indices))).abstract1 d (rem+nf) =
          ConLeche.Expr.mkAppN (.const name us) (ConLeche.nestPhs d ++ ConLeche.structPsAt nf (rem+1) ++
            indices.map (·.abstract1 d (rem+nf))) := by
        rw [mkAppN_append_spine,closeApps,closeResult,← mkAppN_append_spine]
      rw [unroll,closeFresh r _ rfv rbv] at recovered
      refine ⟨a :: raw,previous.map (·.abstract1 d (rem+nf)),?_,by simpa using count⟩
      rw [Nat.succ_add,ConLeche.Expr.stripPis,strip,← recovered]; rfl

theorem storedIndexedSpine {T B : ConLeche.Expr} {ds indices : List ConLeche.Expr}
    (n : Name) (us : List ConLeche.Level) (np nf : Nat)
    (fv : T.hasFvar = false) (bv : T.looseBVarsBounded 0 = true)
    (opening : ConLeche.instPisWith (ConLeche.nestPhs np) T = some B)
    (result : B.stripPis nf = some (ds,ConLeche.Expr.mkAppN (.const n us) (ConLeche.nestPhs np ++ indices))) :
    ∃ bs rawIndices, T.stripPis (np+nf) =
      some (bs,ConLeche.Expr.mkAppN (.const n us) (ConLeche.structPsAt nf np ++ rawIndices)) ∧
      rawIndices.length = indices.length := by
  obtain ⟨bs,is,read,count⟩ := recoverIndexedParams n us np 0
    (ConLeche.Expr.WScoped.of_not_hasFvar fv).fvarsBelow bv
    (by simpa [variables,ConLeche.nestPhs,List.range_eq_range'] using opening) (by simpa using result)
  exact ⟨bs,is,by simpa [ConLeche.nestPhs] using read,count⟩

-- The LfpCaps law requires the original constructor result to use the
-- parameters in de Bruijn order, before any substitution or reduction.
theorem storedParameterSpine {T B : ConLeche.Expr} {ds : List ConLeche.Expr}
    (n : Name) (us : List ConLeche.Level) (np nf : Nat)
    (fv : T.hasFvar = false) (bv : T.looseBVarsBounded 0 = true)
    (opening : ConLeche.instPisWith (ConLeche.nestPhs np) T = some B)
    (result : B.stripPis nf = some (ds,ConLeche.Expr.mkAppN (.const n us) (ConLeche.nestPhs np))) :
    ∃ bs, T.stripPis (np+nf) = some (bs,ConLeche.Expr.mkAppN (.const n us) (ConLeche.structPsAt nf np)) := by
  have indexed : B.stripPis nf =
      some (ds,ConLeche.Expr.mkAppN (.const n us) (ConLeche.nestPhs np ++ [])) := by simpa using result
  obtain ⟨bs,is,read,count⟩ := storedIndexedSpine n us np nf fv bv opening indexed
  have empty : is = [] := List.length_eq_zero_iff.mp count
  exact ⟨bs,by simpa [empty] using read⟩

end VLean.TermAdmission
