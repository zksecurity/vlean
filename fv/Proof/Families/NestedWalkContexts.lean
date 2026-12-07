import Proof.Families.NestedWalkNames

/-!
Only the stored family fields used by the public positivity walk are
related here. In particular no equality of eta flags, never-zero flags,
projection tables or recursor records is required.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedWalkContexts
open ConLeche VLean.TermAdmission.PublicRename
  VLean.FamilySoundness.NestedGeneratorRename VLean.FamilySoundness.NestedLiteralRename
  VLean.FamilySoundness.NestedWalkNames

def renameCtor (c : Name → Name) (x : ConstantVal × Nat) : ConstantVal × Nat :=
  (renameConstantVal c id x.1,x.2)

def renameKey (c : Name → Name) (key : NestKey) : NestKey :=
  ⟨c key.cname,key.lvls,key.ds.map (renameExpr c id)⟩

def renameHole (c : Name → Name) (hole : NestHole) : NestHole :=
  ⟨renameKey c hole.key,hole.base,hole.nIdx⟩

def renameCtx (c : Name → Name) (find? : Name → Option ConstantInfo) (ctx : NestCtx) : NestCtx :=
  { names := ctx.names.map c, lps := ctx.lps, nP := ctx.nP, nIdxs := ctx.nIdxs,
    params := ctx.params.map (renameExpr c id), sort := ctx.sort, find?,
    formers := ctx.formers.map (renameConstantVal c id) }

structure FamilyLookups (c : Name → Name) (source target : Name → Option ConstantInfo) : Prop where
  former : ∀ n cv caps, source n = some (.indInfo cv caps) →
    ∃ caps', target (c n) = some (.indInfo (renameConstantVal c id cv) caps') ∧
      caps'.all = caps.all.map c ∧ caps'.ctors = caps.ctors.map c ∧ caps'.nparams = caps.nparams
  ctor : ∀ n cv np nf parent, source n = some (.ctorInfo cv np nf parent) →
    target (c n) = some (.ctorInfo (renameConstantVal c id cv) np nf (c parent))

def ConstructorsResolve (source : Name → Option ConstantInfo) : Prop :=
  ∀ n cv caps, source n = some (.indInfo cv caps) → ∀ k ∈ caps.ctors,
    ∃ v np nf parent, source k = some (.ctorInfo v np nf parent)

private theorem filterMap_congr {α β : Type} (f g : α → Option β) :
    ∀ xs : List α, (∀ x ∈ xs, f x = g x) → xs.filterMap f = xs.filterMap g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filterMap_cons,h x (List.mem_cons_self ..)]
    have tail := filterMap_congr f g xs (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [tail]

theorem ctorEntry_rename (c : Name → Name) (inj : Function.Injective c)
    (C : Name) (cv : ConstantVal) (np nf : Nat) (parent : Name) :
    nestCtorEntry (c C) (.ctorInfo (renameConstantVal c id cv) np nf (c parent)) =
      (nestCtorEntry C (.ctorInfo cv np nf parent)).map
        (fun x => (renameConstantVal c id x.1,x.2)) := by
  simp only [nestCtorEntry,renameConstantVal,renameExpr_stripPis]
  cases hstrip : cv.type.stripPis (np+nf) with
  | none => rfl
  | some pair =>
    rcases pair with ⟨ds,body⟩
    simp only [Option.map_some,renameExpr_getAppFn]
    cases hfn : body.getAppFn <;>
      simp [renameExpr,renameLevels_id,inj.eq_iff]

theorem container_rename (c : Name → Name) (inj : Function.Injective c)
    {ctx : NestCtx} {find? : Name → Option ConstantInfo}
    (lookups : FamilyLookups c ctx.find? find?) (resolved : ConstructorsResolve ctx.find?)
    {C : Name} {cv : ConstantVal} {caps : IndCaps} (found : ctx.find? C = some (.indInfo cv caps)) :
    nestContainer (renameCtx c find? ctx) (c C) =
      (nestContainer ctx C).map (fun q => (q.1,q.2.map (renameCtor c))) := by
  obtain ⟨caps',target,all,ctors,np⟩ := lookups.former C cv caps found
  have filtered : (caps.ctors.map c).filterMap
      (fun n => (find? n).bind (nestCtorEntry (c C))) =
      (caps.ctors.filterMap (fun n => (ctx.find? n).bind (nestCtorEntry C))).map
        (fun x => (renameConstantVal c id x.1,x.2)) := by
    rw [List.filterMap_map,List.map_filterMap]
    apply filterMap_congr
    intro k hk
    obtain ⟨v,npc,nfc,parent,hk⟩ := resolved C cv caps found k hk
    have htarget := lookups.ctor k v npc nfc parent hk
    simp only [Function.comp_apply,hk,htarget,Option.bind_some]
    exact ctorEntry_rename c inj C v npc nfc parent
  simp only [nestContainer,renameCtx,found,target,Option.map_some,ctors,np,filtered]
  cases es : caps.ctors.filterMap (fun n => (ctx.find? n).bind (nestCtorEntry C)) with
  | nil => rfl
  | cons x xs =>
    simp [List.map_map,Function.comp_def,renameCtor]

end VLean.FamilySoundness.NestedWalkContexts
