import Proof.Families.NestedInferredStages
import Proof.Families.NestedHeadReduction
import Proof.Families.NestedLiteralWalkRows
import Proof.Families.NestedLiteralRules

/-!
The finite public walk, with typing, normalization and family-key leaves
kept as separate positive judgments. Its proof-side run interfaces are
proved once for each concrete judgment; they are not admission premises.
Unlike the literal walk, an input field may reduce to the classified field.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedTypedWalk
open ConLeche VLean.FamilySoundness.NestedInferredStages
  VLean.Families.NestedLiteralWalk VLean.Families.NestedLiteralWalkRows

abbrev Normalization := Env → Nat → ConLeche.Expr → ConLeche.Expr → Prop
abbrev KeyTyping := NestCtx → Env → Nat → Name → List ConLeche.Level → List ConLeche.Expr → Prop

def NormalizationRun (NF : Normalization) : Prop :=
  ∀ env d e nf, NF env d e nf → (pureOps .verified).whnf env d e = .ok nf

def KeyTypingRun (KT : KeyTyping) : Prop :=
  ∀ ctx env d c us ds, KT ctx env d c us ds →
    familyKeyCheck (pureOps .verified) env ctx.find? d c us ds = .ok ()

inductive TypedWalk (Ty : Typing) (NF : Normalization) (KT : KeyTyping)
    (P : NestCtorNf → Prop) (env : Env) (ctx : NestCtx) : Nat → PosJR → Prop where
  | const {n : Nat} {act : List NestKey} {prog : List NestHole} {dep kb : Nat} {e w : ConLeche.Expr}
      (hw : NF env dep e w)
      (hocc : w.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) :
      TypedWalk Ty NF KT P env ctx (n + 1)
        (.field act prog dep kb e .ordinary
          (if e.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) then w else e))
  | pi {n m : Nat} {act : List NestKey} {prog : List NestHole} {dep kb : Nat} {e a b : ConLeche.Expr}
      {k : NestFieldKind} {nb : ConLeche.Expr}
      (hw : NF env dep e (.forallE a b))
      (hocc : (ConLeche.Expr.forallE a b).nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true)
      (ha : a.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false)
      (hm : m < n)
      (hb : TypedWalk Ty NF KT P env ctx m
        (.field act prog (dep + 1) (kb + 1) (b.instantiate1 (.fvar dep a)) k nb)) :
      TypedWalk Ty NF KT P env ctx n (.field act prog dep kb e k (.forallE a (nb.abstract1 dep)))
  | hole {n : Nat} {act : List NestKey} {prog : List NestHole} {dep kb : Nat} {e w : ConLeche.Expr} {i : Nat}
      {ty : ConLeche.Expr}
      (hw : NF env dep e w)
      (hocc : w.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true)
      (hfn : w.getAppFn = .fvar i ty) (hlo : ctx.nP ≤ i) (hhi : i < ctx.hiAt 0)
      (hlen : w.getAppArgs.length = ctx.nIdxs.getD (i - ctx.nP) 0)
      (hfree : ∀ x ∈ w.getAppArgs, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) :
      TypedWalk Ty NF KT P env ctx (n + 1)
        (.field act prog dep kb e
          (if kb = 0 then .recursive (i - ctx.nP) else .reflexive (i - ctx.nP)) w)
  | frameHole {n : Nat} {act : List NestKey} {prog : List NestHole} {dep kb : Nat} {e w : ConLeche.Expr}
      {i : Nat} {ty : ConLeche.Expr} {h : NestHole}
      (hw : NF env dep e w)
      (hocc : w.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true)
      (hfn : w.getAppFn = .fvar i ty) (hlo : ctx.hiAt 0 ≤ i) (hhi : i < ctx.hiAt prog.length)
      (hk : prog.reverse[i - ctx.hiAt 0]? = some h)
      (hfree : ∀ x ∈ w.getAppArgs, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false)
      (har : w.getAppArgs.length = h.nIdx) :
      TypedWalk Ty NF KT P env ctx (n + 1) (.field act prog dep kb e .inProgress w)
  /-- a container at a concrete instantiation: FRESH (in no frame of `prog`,
  not in progress), its frame derived at the run's walk stack -/
  | cont {n m : Nat} {act : List NestKey} {prog : List NestHole} {dep kb : Nat} {e w : ConLeche.Expr}
      {c : Name} {us : List ConLeche.Level} {L : List (ConstantVal × Nat)} {nPc nI : Nat} {cty : ConLeche.Expr}
      {grp : List (Name × ConLeche.Expr)}
      (hw : NF env dep e w)
      (hocc : w.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true)
      (hfn : w.getAppFn = .const c us) (hnm : ctx.names.contains c = false)
      (hC : nestContainer ctx c = some (nPc, L)) (hlen : w.getAppArgs.length = nPc + nI)
      (hquot : c ≠ quotName)
      (hidx : ∀ x ∈ w.getAppArgs.drop nPc,
        x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false)
      (hds : ∀ x ∈ w.getAppArgs.take nPc,
        x.bvarB = 0 ∧ x.fvarB ≤ ctx.hiAt prog.length)
      (hdsw : ∀ x ∈ w.getAppArgs.take nPc, ConLeche.Expr.WScoped (ctx.hiAt prog.length) x)
      (hsc : ProgScoped ctx prog)
      (hnI : NestInstLit ctx (ctx.hiAt prog.length)
        ⟨c, us, w.getAppArgs.take nPc⟩ nI cty)
      (hact : ⟨c, us, w.getAppArgs.take nPc⟩ ∉ act)
      (hhead : (grp.headD default).1 = c)
      (hm : m < n)
      (hfr : TypedWalk Ty NF KT P env ctx m
        (.frame act (nestWalkStack ctx prog (w.getAppArgs.take nPc)) us (w.getAppArgs.take nPc)
          grp)) :
      TypedWalk Ty NF KT P env ctx n (.field act prog dep kb e (.nested (kb != 0)) w)
  /-- a container frame: the container's whole recorded block, its
  constructors walked with the group in progress; the instantiation
  itself typed at the frame's depth (K.52, as `PosD.frame`) -/
  | frame {n m : Nat} {act : List NestKey} {prog : List NestHole} {us : List ConLeche.Level}
      {ds : List ConLeche.Expr} {grp : List (Name × ConLeche.Expr)} {ctors : List (ConstantVal × Nat)}
      (hne : grp ≠ [])
      (hhd : ctx.names.contains (grp.headD default).1 = false ∧ (grp.headD default).1 ≠ quotName)
      (hhdC : ∃ L, nestContainer ctx (grp.headD default).1 = some (ds.length, L))
      (hnd : (grp.map (·.1)).Nodup)
      (hinst : ∀ p ∈ grp, ∃ nI, NestInstLit ctx (ctx.hiAt prog.length)
        ⟨p.1, us, ds⟩ nI p.2)
      (hblk : ∀ p ∈ grp.tail, (nestBlockOf ctx (grp.headD default).1).contains p.1 = true)
      (hgrp : grp.map (·.1) = (grp.headD default).1 :: nestFrameMates ctx (grp.headD default).1)
      (hctors : groupCtors ctx ds.length (grp.map (·.1)) = some ctors)
      (hkty : ∀ p ∈ grp, KT ctx env (ctx.hiAt prog.length) p.1 us ds)
      (hm : m ≤ n)
      (hwalk : TypedWalk Ty NF KT P env ctx m
        (.ctors (grpKeys us ds grp ++ act)
          ((grpNews us ds (ctx.hiAt prog.length) grp).reverse ++ prog)
          (ctx.hiAt prog.length + grp.length) us ds (grp.map (·.1))
          (grpHoles (ctx.hiAt prog.length) grp) ctors)) :
      TypedWalk Ty NF KT P env ctx n (.frame act prog us ds grp)
  | ctorsNil {n : Nat} {act : List NestKey} {prog : List NestHole} {hi : Nat} {us : List ConLeche.Level}
      {ds : List ConLeche.Expr} {names : List Name} {holes : List ConLeche.Expr} :
      TypedWalk Ty NF KT P env ctx n (.ctors act prog hi us ds names holes [])
  | ctorsCons {n m₁ m₂ : Nat} {act : List NestKey} {prog : List NestHole} {hi : Nat}
      {us : List ConLeche.Level} {ds : List ConLeche.Expr} {names : List Name} {holes : List ConLeche.Expr} {cv : ConstantVal}
      {nF : Nat} {cs : List (ConstantVal × Nat)} {crest : ConLeche.Expr} {sv : ConLeche.Level}
      {ks : List NestFieldKind} {nds : List ConLeche.Expr} {cur : ConLeche.Expr}
      (hnd : Name.nodup cv.levelParams = true)
      (hcrest : nestCrest names us ds holes (cv.type.instantiateLevelParams cv.levelParams us)
        = some crest)
      (hty : Ty env hi crest (.sort sv))
      (hrow : P (nestCtorNf ctx prog hi us ds cv nds cur))
      (hm₁ : m₁ ≤ n)
      (htele : TypedWalk Ty NF KT P env ctx m₁ (.tele act prog hi nF 0 crest ks nds cur))
      (hu4 : ((List.range nF).any fun i => ks.getD i .ordinary != .ordinary &&
        structUsedLater (closeTelescope nds hi cur) 0 i) = false)
      (hres : nestResHead cur = true)
      (hidx : cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP hi) = true)
      (hm₂ : m₂ ≤ n)
      (hrest : TypedWalk Ty NF KT P env ctx m₂ (.ctors act prog hi us ds names holes cs)) :
      TypedWalk Ty NF KT P env ctx n (.ctors act prog hi us ds names holes ((cv, nF) :: cs))
  | teleNil {n : Nat} {act : List NestKey} {prog : List NestHole} {base j : Nat} {cur : ConLeche.Expr} :
      TypedWalk Ty NF KT P env ctx n (.tele act prog base 0 j cur [] [] cur)
  /-- one field: its walk, then the rest -/
  | teleCons {n m₁ m₃ : Nat} {act : List NestKey} {prog : List NestHole} {base nF j : Nat}
      {a b : ConLeche.Expr} {k : NestFieldKind} {nd : ConLeche.Expr} {ks : List NestFieldKind}
      {nds : List ConLeche.Expr} {res : ConLeche.Expr}
      (hm₁ : m₁ ≤ n)
      (ha : TypedWalk Ty NF KT P env ctx m₁ (.field act prog (base + j) 0 a k nd))
      (hm₃ : m₃ ≤ n)
      (hb : TypedWalk Ty NF KT P env ctx m₃
        (.tele act prog base nF (j + 1) (b.instantiate1 (.fvar (base + j) a)) ks nds res)) :
      TypedWalk Ty NF KT P env ctx n
        (.tele act prog base (nF + 1) j (.forallE a b) (k :: ks) (nd :: nds) res)


theorem TypedWalk.toPosDR {Ty : Typing} {NF : Normalization} {KT : KeyTyping}
    (typed : TypingRun Ty) (normal : NormalizationRun NF) (keys : KeyTypingRun KT)
    {P : NestCtorNf → Prop} {env : Env} {ctx : NestCtx} {n : Nat} {J : PosJR}
    (h : TypedWalk Ty NF KT P env ctx n J) : PosDR (pureOps .verified) env ctx n J := by
  induction h with
  | const hw hocc => exact .const (normal _ _ _ _ hw) hocc
  | pi hw hocc ha hm _ ih => exact .pi (normal _ _ _ _ hw) hocc ha hm ih
  | hole hw hocc hfn hlo hhi hlen hfree =>
    exact .hole (normal _ _ _ _ hw) hocc hfn hlo hhi hlen hfree
  | frameHole hw hocc hfn hlo hhi hk hfree har =>
    exact .frameHole (normal _ _ _ _ hw) hocc hfn hlo hhi hk hfree har
  | cont hw hocc hfn hnm hC hlen hquot hidx hds hdsw hsc hnI hact hhead hm _ ih =>
    exact .cont (normal _ _ _ _ hw) hocc hfn hnm hC hlen hquot hidx hds hdsw hsc
      (hnI.run _ _) hact hhead hm ih
  | frame hne hhd hhdC hnd hinst hblk hgrp hctors hkty hm _ ih =>
    exact .frame hne hhd hhdC hnd (fun p hp => let ⟨nI, hI⟩ := hinst p hp; ⟨nI, hI.run _ _⟩)
      hblk hgrp hctors (fun p hp => keys _ _ _ _ _ _ (hkty p hp)) hm ih
  | ctorsNil => exact .ctorsNil
  | ctorsCons hnd hcrest hty hrow hm₁ _ hu4 hres hidx hm₂ _ ihtele ihrest =>
    exact .ctorsCons hnd hcrest (typed _ _ _ _ hty) (ensureSort_sort .verified _ _ _)
      hm₁ ihtele hu4 hres hidx hm₂ ihrest
  | teleNil => exact .teleNil
  | teleCons hm₁ _ hm₃ _ iha ihb => exact .teleCons hm₁ iha hm₃ ihb

end VLean.FamilySoundness.NestedTypedWalk
