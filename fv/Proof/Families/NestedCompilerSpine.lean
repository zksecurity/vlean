import Proof.Families.NestedCompiledCopies
import Proof.CoreSoundness.Substitution
import Proof.Families.SwitchedTelescopes

set_option autoImplicit false
namespace VLean.Core.Families.Nested
open VLean.CoreSoundness (lookupExpr)

/-- Number of syntactically exposed Pi binders, before any reduction. -/
def rawPiCount : Expr → Nat
  | .pi _ body => rawPiCount body + 1
  | _ => 0

private theorem abs_piCount {e s d k out} (h : Abs e s d k out) : rawPiCount out = rawPiCount e := by
  induction h <;> simp_all [rawPiCount]

private theorem localInst_piCount {e A d k out} (h : Inst e [.fvar d A] k out) :
    rawPiCount out = rawPiCount e := by
  generalize hs : [Expr.fvar d A] = s at h
  induction h with
  | inst_var _ x _ _ _ _ _ hit =>
    rw [← hs] at hit
    rw [List.mem_singleton.mp (List.mem_of_getElem? (lookupExpr hit))]
    rfl
  | _ => simp_all [rawPiCount]

private theorem levelInst_piCount {e us out} (h : LInst e us out) :
    rawPiCount out = rawPiCount e := by
  induction h <;> simp_all [rawPiCount]

theorem closePi_piCount {body params ty} (h : ClosePi Abs body params ty) :
    rawPiCount ty = params.length + rawPiCount body := by
  induction h with
  | close_pi_nil => simp
  | close_pi_snoc _ _ _ _ _ _ _ abs _ _ _ ih =>
    rw [ih,List.length_append]
    simp only [rawPiCount,List.length_cons,List.length_nil,Nat.zero_add,abs_piCount abs]
    omega

private theorem apps_count {e : Expr} {args : List Expr} :
    rawPiCount (apps e args) = if args.isEmpty then rawPiCount e else 0 := by
  cases args with
  | nil => rfl
  | cons a args =>
    have zero : ∀ (head : Expr) (xs : List Expr), rawPiCount head = 0 →
        rawPiCount (apps head xs) = 0 := by
      intro head xs
      induction xs generalizing head with
      | nil => exact id
      | cons a args ih => intro _; exact ih (.app head a) rfl
    exact zero (.app e a) args rfl

private theorem Site.piCount {c e slot us args tail} (h : Site c e slot us args tail) :
    rawPiCount e = 0 := by
  have app : IsApp e := by cases h <;> assumption
  cases e <;> simp_all [IsApp,rawPiCount]

theorem Expand.rawPiCount_eq {c params before e shadow after}
    (h : Expand c params before e shadow after) : rawPiCount shadow = rawPiCount e := by
  induction h with
  | reuse _ _ _ _ _ _ _ _ site _ _ _ =>
    rw [apps_count,site.piCount]
    split <;> rfl
  | discover =>
    rw [apps_count]
    split <;> exact (Site.piCount (by assumption)).symm
  | _ => simp_all [rawPiCount]

theorem rawOpens_piCount {ann G added shared e xs ds endpoint}
    (h : OpensWith ann G true added shared e xs ds endpoint) :
    rawPiCount e = xs.length + rawPiCount endpoint := by
  induction h with
  | nil => simp
  | @pi t A X B body z d shared xs ds head _ _ _ _ _ _ inst _ ih =>
    obtain rfl | ⟨bad,_⟩ := head
    · have eq := localInst_piCount inst
      simp only [rawPiCount,List.length_cons]
      omega
    · contradiction

/-- A scan links each original constructor record to a private constructor
with the same number of syntactically exposed Pi binders. -/
theorem ScanConstructors.rawPiCount_at {c original raws ctors before after}
    (h : ScanConstructors c original raws ctors before after) {i : Nat} {raw : Expr} {ctor : Constructor}
    (rawAt : raws[i]? = some raw) (ctorAt : ctors[i]? = some ctor) :
    rawPiCount raw = rawPiCount ctor.type := by
  induction h generalizing i with
  | nil => simp at rawAt
  | cons _ opened rewritten _ _ _ params _ _ _ _ _ openRaw _ _ exp close _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at rawAt ctorAt
      subst raw ctor
      rw [closePi_piCount openRaw,closePi_piCount close,exp.rawPiCount_eq]
    | succ i =>
      simp only [List.getElem?_cons_succ] at rawAt ctorAt
      exact ih rawAt ctorAt

private theorem mutualCtor_piCount {ann G m b params pre cl added}
    {c : Constructor} (h : MutualConstructorOpeningWith ann G b m c params pre cl added) :
    rawPiCount c.type = params.length + c.numFields := by
  have read := rawOpens_piCount h.telescope
  have shifted := levelInst_piCount h.shift
  rw [shifted,List.length_append,h.fieldCount,apps_count] at read
  split at read <;> simpa [rawPiCount,recursiveFamily] using read

/-- The private opening and the raw source scan determine the constructor
arity used by the public recogniser. The next readback step is to identify
the terminal head, including its original member's universe list. -/
theorem Certificate.originalCtor_piCount {roles ann c p shadow layout aux after}
    (cert : Certificate roles ann c p shadow layout aux after)
    {i j : Nat} {m : Member} {ctor : Constructor}
    (mAt : p.original.members[i]? = some m) (ctorAt : m.ctors[j]? = some ctor) :
    rawPiCount ctor.type = p.original.numParams + ctor.numFields := by
  obtain ⟨_,origScan,_⟩ := cert.compiled
  have mAt₀ : c.publicBlock.members[i]? = some m := by rwa [cert.original]
  have iBound := (List.getElem?_eq_some_iff.mp mAt₀).1
  have iShadow : i < c.originalShadows.length := origScan.length_eq ▸ iBound
  let s := c.originalShadows[i]
  have sAt : c.originalShadows[i]? = some s := List.getElem?_eq_getElem iShadow
  obtain ⟨_,len,_,_,_,scan⟩ := origScan.pairs i m s mAt₀ sAt
  have jBound := (List.getElem?_eq_some_iff.mp ctorAt).1
  have jShadow : j < s.ctors.length := len ▸ jBound
  let k := s.ctors[j]
  have kAt : s.ctors[j]? = some k := List.getElem?_eq_getElem jShadow
  have rawAt : (m.ctors.map (·.type))[j]? = some ctor.type := by simp [ctorAt]
  have count := scan.rawPiCount_at rawAt kAt
  have sAt' : shadow.members[i]? = some s := by
    rw [cert.shadowMembers,List.getElem?_append,ite_eq_left iShadow,sAt]
  have li : i < layout.members.length := cert.shadowCheck.memberCount.symm ▸
    (List.getElem?_eq_some_iff.mp sAt').1
  let ml := layout.members[i]
  have mlAt : layout.members[i]? = some ml := List.getElem?_eq_getElem li
  have read := cert.shadowCheck.members i s ml sAt' mlAt
  have jL : j < ml.ctors.length := read.ctorCount.symm ▸ jShadow
  let cl := ml.ctors[j]
  have clAt : ml.ctors[j]? = some cl := List.getElem?_eq_getElem jL
  have openCtor := (read.ctors j k cl kAt clAt).opening
  have fieldCount : k.numFields = ctor.numFields := by
    let r : RecursorRecord := ⟨m.recursor,m.numIndices,m.ctors.map (fun d => ⟨d.index,d.numFields,d.rhs⟩)⟩
    have ip := (List.getElem?_eq_some_iff.mp mAt).1
    have recAt : p.recursors[i]? = some r := by
      rw [PublicBlock.recursors,List.getElem?_append,List.length_map,ite_eq_left ip,List.getElem?_map,mAt]
      rfl
    have keyAt : (ctorKeys p aux)[i]? = some (m.ctors.map (·.index)) := by
      rw [ctorKeys,List.getElem?_append,List.length_map,ite_eq_left ip,List.getElem?_map,mAt]
      rfl
    have itemAt : r.rules[j]? = some ⟨ctor.index,ctor.numFields,ctor.rhs⟩ := by simp [r,ctorAt]
    exact ((cert.restored i s r _ sAt' recAt keyAt).rules j k _ kAt itemAt).2.1.symm
  rw [count,mutualCtor_piCount openCtor,read.former.paramCount,cert.headers.2.1,fieldCount]

end VLean.Core.Families.Nested
