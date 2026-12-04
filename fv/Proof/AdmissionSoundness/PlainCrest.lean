import Proof.AdmissionSoundness.FieldOccurrence
import ConLeche.Model.Inductives.BlockRun
import ConLeche.Model.Inductives.StructBody
import ConLeche.Model.Inductives.BlockEvalKit
import ConLeche.Model.Inductives.BlockHoleRead
import ConLeche.Verify.Inductives.HoleBack

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open ConLeche (Name)
open ConLeche.Model ConLeche.Sem

-- Raw domains without a member constant cannot hit the whole-application
-- replacement, at any parameter arity or position in a mutual block.
private theorem clearHole {names : List Name} {us : List ConLeche.Level} {np : Nat}
    (e : ConLeche.Expr) (clear : e.nestOcc names 0 0 = false) :
    e.appHole? (ConLeche.nestCanonSub names us np) 0 np = none := by
  unfold ConLeche.Expr.appHole?
  cases hp : e.phApp? 0 np with
  | none => rfl
  | some pair =>
    obtain ⟨c,vs⟩ := pair
    obtain ⟨args,rfl,_,_⟩ := ConLeche.Expr.phApp?_spine _ hp
    have hc := nestOcc_mkAppN_fn args clear
    change names.contains c = false at hc
    cases hs : ConLeche.nestCanonSub names us np c vs with
    | none => exact hs
    | some x =>
      obtain ⟨_,_,hit,_,_⟩ := ConLeche.nestCanonSub_some hs
      have : names.contains c = true := List.contains_iff_mem.mpr (List.mem_of_getElem? hit)
      simp_all

theorem plainDomainUnchanged {names : List Name} (us : List ConLeche.Level) (np : Nat)
    (e : ConLeche.Expr) (clear : e.nestOcc names 0 0 = false) :
    e.replaceApps (ConLeche.nestCanonSub names us np) 0 np = e := by
  induction e with
  | app f a ihf iha =>
    rw [ConLeche.Expr.replaceApps_app, clearHole _ clear]
    simp only [ConLeche.Expr.nestOcc,Bool.or_eq_false_iff] at clear
    rw [ihf clear.1,iha clear.2]
  | const => rw [ConLeche.Expr.replaceApps_const,clearHole _ clear]
  | _ => simp_all [ConLeche.Expr.replaceApps,ConLeche.Expr.nestOcc]

-- The raw field telescope survives canonical abstraction. The terminal spine
-- may also carry indices; each index must be clear of member constants.
theorem abstractPlainFields {names : List Name} {us : List ConLeche.Level} {np : Nat}
    {e : ConLeche.Expr} {k : Nat} {ds params indices : List ConLeche.Expr} {n : Name} {m : Nat}
    (member : ConLeche.nestCanonSub names us np n us = some (.fvar (np+m) (.sort .zero)))
    (args : (ConLeche.Expr.mkAppN (.const n us) params).phApp? 0 np = some (n,us))
    (raw : e.stripPis k = some (ds,ConLeche.Expr.mkAppN (.const n us) (params ++ indices)))
    (clear : ∀ a ∈ ds, a.nestOcc names 0 0 = false) (clearIx : ∀ x ∈ indices, x.nestOcc names 0 0 = false) :
    (e.replaceApps (ConLeche.nestCanonSub names us np) 0 np).stripPis k =
      some (ds,ConLeche.Expr.mkAppN (.fvar (np+m) (.sort .zero)) indices) := by
  induction k generalizing e ds with
  | zero =>
    simp only [ConLeche.Expr.stripPis,Option.some.injEq,Prod.mk.injEq] at raw
    obtain ⟨rfl,rfl⟩ := raw
    rw [ConLeche.Expr.replaceApps_mkAppN_hit member args]
    have unchanged : indices.map (·.replaceApps (ConLeche.nestCanonSub names us np) 0 np) = indices := by
      apply List.map_eq_iff.mpr
      intro i
      cases h : indices[i]? with
      | none => rfl
      | some x => simp [plainDomainUnchanged us np x (clearIx _ (List.mem_of_getElem? h))]
    rw [unchanged]; rfl
  | succ k ih =>
    cases e <;> try contradiction
    case forallE a b =>
      simp only [ConLeche.Expr.stripPis,Option.map_eq_some_iff] at raw
      obtain ⟨⟨tail,rest⟩,ht,h⟩ := raw
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      rw [ConLeche.Expr.replaceApps,ConLeche.Expr.stripPis,
        plainDomainUnchanged us np a (clear _ List.mem_cons_self),
        ih ht (fun x hx => clear x (List.mem_cons_of_mem _ hx))]
      rfl

private theorem clearSpine {names : List Name} (xs : List ConLeche.Expr) (f : ConLeche.Expr)
    (head : f.nestOcc names 0 0 = false) (args : ∀ x ∈ xs, x.nestOcc names 0 0 = false) :
    (ConLeche.Expr.mkAppN f xs).nestOcc names 0 0 = false := by
  induction xs generalizing f with
  | nil => exact head
  | cons x xs ih =>
    apply ih (.app f x) (by simp [ConLeche.Expr.nestOcc,head,args x List.mem_cons_self])
    exact fun y hy => args y (List.mem_cons_of_mem _ hy)

private theorem clearPis {names : List Name} {e body : ConLeche.Expr} {ds : List ConLeche.Expr} {k : Nat}
    (raw : e.stripPis k = some (ds,body)) (clear : ∀ x ∈ ds, x.nestOcc names 0 0 = false)
    (hb : body.nestOcc names 0 0 = false) : e.nestOcc names 0 0 = false := by
  induction k generalizing e ds with
  | zero => obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj raw); exact hb
  | succ k ih =>
    cases e <;> try contradiction
    case forallE a b =>
      simp only [ConLeche.Expr.stripPis,Option.map_eq_some_iff] at raw
      obtain ⟨⟨tail,rest⟩,ht,h⟩ := raw
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      simp only [ConLeche.Expr.nestOcc,clear a List.mem_cons_self,
        ih ht (fun x hx => clear x (List.mem_cons_of_mem _ hx)),Bool.false_or]

-- The uniform parameter spine is opened at the same placeholders used by
-- BlockData.ofStored. Result indices survive abstraction in their original order.
theorem parameterizedPlainCrest {p : ConLeche.BlockShape} (nodup : p.memberNames.Nodup)
    {c : Nat} (hc : c < p.memberNames.length) (j : Nat)
    {opened : ConLeche.Expr} {ds indices : List ConLeche.Expr}
    (params : ConLeche.instPisWith (ConLeche.nestPhs p.nP) (blkCtor p c j).1.type = some opened)
    (raw : opened.stripPis (blkCtor p c j).2 = some (ds,
      ConLeche.Expr.mkAppN (.const (p.memberNames.getD c .anonymous) (p.lps.map .param))
        (ConLeche.nestPhs p.nP ++ indices)))
    (clear : ∀ a ∈ ds, a.nestOcc p.memberNames 0 0 = false)
    (clearIx : ∀ a ∈ indices, a.nestOcc p.memberNames 0 0 = false) :
    ConLeche.nestCanonCrest p.memberNames (p.lps.map .param) p.nP (blkCtor p c j).1.type =
      some (blkCrest p c j) ∧
    (blkCrest p c j).stripPis (blkCtor p c j).2 =
      some (ds,ConLeche.Expr.mkAppN (.fvar (p.nP+c) (.sort .zero)) indices) ∧
    (blkCrest p c j).nestOcc p.memberNames 0 0 = false ∧ blkIdxArgs p c j = indices := by
  have abstraction := abstractPlainFields (m := c) (by
    simp only [ConLeche.nestCanonSub,beq_self_eq_true,ite_true,findIdx?_beq_of_nodup nodup hc,Option.map_some])
    (phApp?_mkAppN_params p.nP _ (nestPhs_length _) (fun i x hx => by
      have hi := (List.getElem?_eq_some_iff.mp hx).1
      rw [nestPhs_length] at hi
      exact ⟨_,by simpa using Option.some.inj (hx.symm.trans (nestPhs_getElem? hi))⟩))
    raw clear clearIx
  have crest : blkCrest p c j = opened.replaceApps (ConLeche.nestCanonSub p.memberNames (p.lps.map .param) p.nP) 0 p.nP := by
    unfold blkCrest ConLeche.nestCanonCrest
    rw [params]
    rfl
  rw [← crest] at abstraction
  refine ⟨by rw [crest,ConLeche.nestCanonCrest,params]; rfl,abstraction,
    clearPis abstraction clear (clearSpine _ _ (by simp [ConLeche.Expr.nestOcc]) clearIx),?_⟩
  rw [blkIdxArgs,← stripPis_snd_eq_piBody _ abstraction,ConLeche.Expr.getAppArgs_mkAppN]
  rfl

theorem plainCrest {p : ConLeche.BlockShape} {n : Name} (members : p.memberNames = [n])
    (params : p.nP = 0) (c j : Nat) {ds : List ConLeche.Expr}
    (raw : (blkCtor p c j).1.type.stripPis (blkCtor p c j).2 =
      some (ds,.const n (p.lps.map .param))) (clear : ∀ a ∈ ds, a.nestOcc [n] 0 0 = false) :
    ConLeche.nestCanonCrest p.memberNames (p.lps.map .param) p.nP (blkCtor p c j).1.type =
      some (blkCrest p c j) ∧
    (blkCrest p c j).stripPis (blkCtor p c j).2 = some (ds,.fvar 0 (.sort .zero)) ∧
    (blkCrest p c j).nestOcc [n] 0 0 = false ∧ blkIdxArgs p c j = [] := by
  have opened : ConLeche.instPisWith (ConLeche.nestPhs p.nP) (blkCtor p c j).1.type =
      some (blkCtor p c j).1.type := by rw [params]; rfl
  -- With a single former the hole is always at position zero, independently
  -- of which constructor list supplied the stored type.
  have st := abstractPlainFields (names := [n]) (np := 0) (m := 0) (params := []) (indices := [])
    (by simp [ConLeche.nestCanonSub]) rfl raw clear (by simp)
  have crest : blkCrest p c j = (blkCtor p c j).1.type.replaceApps
      (ConLeche.nestCanonSub [n] (p.lps.map .param) 0) 0 0 := by
    rw [blkCrest,ConLeche.nestCanonCrest,opened,members,params]; rfl
  rw [← crest] at st
  refine ⟨by rw [ConLeche.nestCanonCrest,opened,members,params,crest]; rfl,st,
    clearPis st clear rfl,?_⟩
  rw [blkIdxArgs,← stripPis_snd_eq_piBody _ st]
  rfl

end VLean.AdmissionSoundness
