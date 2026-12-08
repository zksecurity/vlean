import Proof.Families.NestedPublicWalkProducer
import Proof.Families.NestedPublicRootProducer
set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicWalkProducer
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested.PublicCheck
open ConLeche (NestKey NestHole NestFieldKind NestCtorNf)
open VLean.FamilySoundness.NestedPublicWalkDecide VLean.FamilySoundness.NestedPublicStageCertificate

variable (C : Cfg)

theorem ctorsP_nil (g n : Nat) (act : List NestKey) (prog : List NestHole) (hi : Nat)
    (us : List ConLeche.Level) (ds : List ConLeche.Expr) (names : List ConLeche.Name)
    (holes : List ConLeche.Expr) :
    ctorsP C (g + 1) n act prog hi us ds names holes [] = some [] := by
  simp [ctorsP]

theorem ctorsP_split (g n : Nat) (act : List NestKey) (prog : List NestHole) (hi : Nat)
    (us : List ConLeche.Level) (ds : List ConLeche.Expr) (names : List ConLeche.Name)
    (holes : List ConLeche.Expr) (c : ConLeche.ConstantVal × Nat)
    (cs : List (ConLeche.ConstantVal × Nat)) :
    ctorsP C (g + 2) n act prog hi us ds names holes (c :: cs) =
      (ctorsP C (g + 2) n act prog hi us ds names holes [c]).bind fun s =>
        (ctorsP C (g + 1) n act prog hi us ds names holes cs).map (s ++ ·) := by
  obtain ⟨cv, nF⟩ := c
  simp only [ctorsP]
  split <;> (try simp) <;> (repeat' split) <;> simp_all

theorem fieldP_cont (g n : Nat) (act : List NestKey) (prog : List NestHole) (dep kb : Nat)
    (e w : ConLeche.Expr) (us : List ConLeche.Level) (ds : List ConLeche.Expr)
    (grp : List (ConLeche.Name × ConLeche.Expr))
    (h1 : fieldConst C prog e = none) (h2 : piPre C prog e = none)
    (h3 : holePre C kb prog e = none) (h4 : frameHolePre C prog e = none)
    (h5 : contPre C act prog e = some (w, us, ds, grp)) :
    fieldP C (g + 1) (n + 1) act prog dep kb e =
      (frameP C g n act (ConLeche.nestWalkStack C.ctx prog ds) us ds grp).map
        fun rows => (.nested (kb != 0), w, rows) := by
  simp [fieldP, h1, h2, h3, h4, h5]

theorem frameP_step (g n : Nat) (act : List NestKey) (prog : List NestHole)
    (us : List ConLeche.Level) (ds : List ConLeche.Expr) (grp : List (ConLeche.Name × ConLeche.Expr))
    (ctors : List (ConLeche.ConstantVal × Nat))
    (h1 : frameCtorsOf C.ctx (C.ctx.hiAt prog.length) us ds grp = some ctors)
    (h2 : (grp.all fun p => keyAtB C.natSlot C.strSlot C.stage C.view C.ps C.nfuel C.ifuel C.ctx
          (C.ctx.hiAt prog.length) p.1 us ds) = true) :
    frameP C (g + 1) n act prog us ds grp =
      ctorsP C g n (ConLeche.grpKeys us ds grp ++ act)
          ((ConLeche.grpNews us ds (C.ctx.hiAt prog.length) grp).reverse ++ prog)
          (C.ctx.hiAt prog.length + grp.length) us ds (grp.map (·.1))
          (ConLeche.grpHoles (C.ctx.hiAt prog.length) grp) ctors := by
  simp [frameP, h1, h2]

theorem teleP_zero (g n : Nat) (act : List NestKey) (prog : List NestHole) (base j : Nat)
    (cur : ConLeche.Expr) : teleP C (g + 1) n act prog base 0 j cur = some ([], [], cur, []) := by
  simp [teleP]

theorem teleP_succ (g n : Nat) (act : List NestKey) (prog : List NestHole) (base nF j : Nat)
    (a b : ConLeche.Expr) (k : NestFieldKind) (nd : ConLeche.Expr) (r1 : List NestCtorNf)
    (ks : List NestFieldKind) (nds : List ConLeche.Expr) (res : ConLeche.Expr) (r2 : List NestCtorNf)
    (h1 : fieldP C g n act prog (base + j) 0 a = some (k, nd, r1))
    (h2 : teleP C g n act prog base nF (j + 1) (b.instantiate1 (.fvar (base + j) a)) =
      some (ks, nds, res, r2)) :
    teleP C (g + 1) n act prog base (nF + 1) j (.forallE a b) =
      some (k :: ks, nd :: nds, res, r1 ++ r2) := by
  simp [teleP, h1, h2]


theorem collect_single {α : Type} (f : α → Option (List NestCtorNf)) (a : α) :
    NestedPublicRootProducer.collect f [a] = (f a).map (· ++ []) := by
  cases h : f a <;> simp [NestedPublicRootProducer.collect, h]

theorem ctorsP_one (g n : Nat) (act : List NestKey) (prog : List NestHole) (hi : Nat)
    (us : List ConLeche.Level) (ds : List ConLeche.Expr) (names : List ConLeche.Name)
    (holes : List ConLeche.Expr) (cv : ConLeche.ConstantVal) (nF : Nat) (crest u : _)
    (ks : List NestFieldKind) (nds : List ConLeche.Expr) (cur : ConLeche.Expr) (r1 : List NestCtorNf)
    (h0 : ConLeche.Name.nodup cv.levelParams = true)
    (h1 : ConLeche.nestCrest names us ds holes (cv.type.instantiateLevelParams cv.levelParams us) =
      some crest)
    (h2 : NestedPublicInferCertificate.inferAtTypeG C.natSlot C.strSlot C.stage C.view C.ps C.nfuel
      C.ifuel hi crest = some (.sort u))
    (h3 : teleP C (g + 1) n act prog hi nF 0 crest = some (ks, nds, cur, r1))
    (h4 : (((List.range nF).any fun i => ks.getD i .ordinary != .ordinary &&
                  ConLeche.structUsedLater (ConLeche.closeTelescope nds hi cur) 0 i) = false ∧
                ConLeche.nestResHead cur = true ∧
                (cur.getAppArgs.all fun x => !x.nestOcc C.ctx.names C.ctx.nP hi) = true)) :
    ctorsP C (g + 2) n act prog hi us ds names holes [(cv, nF)] =
      some (r1 ++ ConLeche.nestCtorNf C.ctx prog hi us ds cv nds cur :: []) := by
  simp only [ctorsP, h0, h1, h2, h3, ↓reduceIte]
  obtain ⟨a, b, c⟩ := h4
  simp only [a, b, c, and_self, ↓reduceIte]

/-! ## The same steps over a gas given as a numeral -/

theorem ctorsP_split_g (G g g1 n : Nat) (hG : G = g + 2) (hg1 : g1 = g + 1) (act : List NestKey)
    (prog : List NestHole)
    (hi : Nat) (us : List ConLeche.Level) (ds : List ConLeche.Expr) (names : List ConLeche.Name)
    (holes : List ConLeche.Expr) (c : ConLeche.ConstantVal × Nat)
    (cs : List (ConLeche.ConstantVal × Nat)) :
    ctorsP C G n act prog hi us ds names holes (c :: cs) =
      (ctorsP C G n act prog hi us ds names holes [c]).bind fun s =>
        (ctorsP C g1 n act prog hi us ds names holes cs).map (s ++ ·) := by
  subst hG hg1; exact ctorsP_split C g n act prog hi us ds names holes c cs

theorem ctorsP_one_g (G g n : Nat) (hG : G = g + 2) (act : List NestKey) (prog : List NestHole)
    (hi : Nat) (us : List ConLeche.Level) (ds : List ConLeche.Expr) (names : List ConLeche.Name)
    (holes : List ConLeche.Expr) (cv : ConLeche.ConstantVal) (nF : Nat) (crest u : _)
    (ks : List NestFieldKind) (nds : List ConLeche.Expr) (cur : ConLeche.Expr) (r1 : List NestCtorNf)
    (h0 : ConLeche.Name.nodup cv.levelParams = true)
    (h1 : ConLeche.nestCrest names us ds holes (cv.type.instantiateLevelParams cv.levelParams us) =
      some crest)
    (h2 : NestedPublicInferCertificate.inferAtTypeG C.natSlot C.strSlot C.stage C.view C.ps C.nfuel
      C.ifuel hi crest = some (.sort u))
    (h3 : teleP C (g + 1) n act prog hi nF 0 crest = some (ks, nds, cur, r1))
    (h4 : (((List.range nF).any fun i => ks.getD i .ordinary != .ordinary &&
                  ConLeche.structUsedLater (ConLeche.closeTelescope nds hi cur) 0 i) = false ∧
                ConLeche.nestResHead cur = true ∧
                (cur.getAppArgs.all fun x => !x.nestOcc C.ctx.names C.ctx.nP hi) = true)) :
    ctorsP C G n act prog hi us ds names holes [(cv, nF)] =
      some (r1 ++ ConLeche.nestCtorNf C.ctx prog hi us ds cv nds cur :: []) := by
  subst hG; exact ctorsP_one C g n act prog hi us ds names holes cv nF crest u ks nds cur r1 h0 h1 h2 h3 h4

theorem fieldP_cont_g (G g N n : Nat) (hG : G = g + 1) (hN : N = n + 1) (act : List NestKey)
    (prog : List NestHole) (dep kb : Nat)
    (e w : ConLeche.Expr) (us : List ConLeche.Level) (ds : List ConLeche.Expr)
    (grp : List (ConLeche.Name × ConLeche.Expr))
    (h1 : fieldConst C prog e = none) (h2 : piPre C prog e = none)
    (h3 : holePre C kb prog e = none) (h4 : frameHolePre C prog e = none)
    (h5 : contPre C act prog e = some (w, us, ds, grp)) :
    fieldP C G N act prog dep kb e =
      (frameP C g n act (ConLeche.nestWalkStack C.ctx prog ds) us ds grp).map
        fun rows => (.nested (kb != 0), w, rows) := by
  subst hG hN; exact fieldP_cont C g n act prog dep kb e w us ds grp h1 h2 h3 h4 h5

theorem frameP_step_g (G g n : Nat) (hG : G = g + 1) (act : List NestKey) (prog : List NestHole)
    (us : List ConLeche.Level) (ds : List ConLeche.Expr) (grp : List (ConLeche.Name × ConLeche.Expr))
    (ctors : List (ConLeche.ConstantVal × Nat))
    (h1 : frameCtorsOf C.ctx (C.ctx.hiAt prog.length) us ds grp = some ctors)
    (h2 : (grp.all fun p => keyAtB C.natSlot C.strSlot C.stage C.view C.ps C.nfuel C.ifuel C.ctx
          (C.ctx.hiAt prog.length) p.1 us ds) = true) :
    frameP C G n act prog us ds grp =
      ctorsP C g n (ConLeche.grpKeys us ds grp ++ act)
          ((ConLeche.grpNews us ds (C.ctx.hiAt prog.length) grp).reverse ++ prog)
          (C.ctx.hiAt prog.length + grp.length) us ds (grp.map (·.1))
          (ConLeche.grpHoles (C.ctx.hiAt prog.length) grp) ctors := by
  subst hG; exact frameP_step C g n act prog us ds grp ctors h1 h2

theorem teleP_zero_g (G g n : Nat) (hG : G = g + 1) (act : List NestKey) (prog : List NestHole)
    (base j : Nat) (cur : ConLeche.Expr) :
    teleP C G n act prog base 0 j cur = some ([], [], cur, []) := by
  subst hG; exact teleP_zero C g n act prog base j cur

theorem teleP_succ_g (G g N n : Nat) (hG : G = g + 1) (nF : Nat) (hN : N = nF + 1)
    (act : List NestKey) (prog : List NestHole) (base j : Nat)
    (a b b' : ConLeche.Expr) (hb : b.instantiate1 (.fvar (base + j) a) = b')
    (k : NestFieldKind) (nd : ConLeche.Expr) (r1 : List NestCtorNf)
    (ks : List NestFieldKind) (nds : List ConLeche.Expr) (res : ConLeche.Expr) (r2 : List NestCtorNf)
    (h1 : fieldP C g n act prog (base + j) 0 a = some (k, nd, r1))
    (h2 : teleP C g n act prog base nF (j + 1) b' = some (ks, nds, res, r2)) :
    teleP C G n act prog base N j (.forallE a b) =
      some (k :: ks, nd :: nds, res, r1 ++ r2) := by
  subst hG hN hb; exact teleP_succ C g n act prog base nF j a b k nd r1 ks nds res r2 h1 h2

theorem rootTeleB_of (gas m : Nat) (holes : List ConLeche.Expr) (ctor : ConLeche.ConstantVal × Nat)
    (crest : ConLeche.Expr) (ks : List NestFieldKind) (nds : List ConLeche.Expr) (cur : ConLeche.Expr)
    (rows : List NestCtorNf)
    (h1 : ConLeche.nestCrest C.ctx.names (C.ctx.lps.map .param) C.ctx.params holes
      (ctor.1.type.instantiateLevelParams ctor.1.levelParams (C.ctx.lps.map .param)) = some crest)
    (h2 : teleP C gas m [] [] (C.ctx.hiAt 0) ctor.2 0 crest = some (ks, nds, cur, rows))
    (h3 : NestedPublicRootProducer.absCtorB C ctor (ConLeche.closeTelescope nds (C.ctx.hiAt 0) cur) = true) :
    NestedPublicRootProducer.rootTeleB C gas m holes ctor = some rows := by
  simp only [NestedPublicRootProducer.rootTeleB, h1, h2, h3, ↓reduceIte]

theorem rootCertB_of (gas m : Nat) (nsel : List (ConLeche.ConstantVal × Nat) → Nat)
    (p : ConLeche.BlockShape) (params holes : List ConLeche.Expr) (cv : ConLeche.ConstantVal)
    (ps0 body : _) (r1 r2 : List NestCtorNf)
    (h1 : p.formers.head? = some cv)
    (h2 : ConLeche.openPisAtFvars p.nP cv.type 0 = some (ps0, body))
    (h3 : ps0 = params ∧ ConLeche.nestHoles C.ctx = some holes ∧
          (p.memberCtors.all fun cs => cs.all fun x => ConLeche.nestUniformOk C.ctx x.1) = true ∧
          (p.memberCtors.all fun cs => NestedPublicRootProducer.walkBoundB p params holes (nsel cs) cs) = true)
    (h4 : NestedPublicRootProducer.collect (fun cs => ctorsP C gas (nsel cs) [] [] (C.ctx.hiAt 0)
            (p.lps.map .param) params p.memberNames holes cs) p.memberCtors = some r1)
    (h5 : NestedPublicRootProducer.collect (fun cs => NestedPublicRootProducer.collect
            (NestedPublicRootProducer.rootTeleB C gas m holes) cs) p.memberCtors = some r2) :
    NestedPublicRootProducer.rootCertB C gas m nsel p params holes = some (r1 ++ r2) := by
  simp only [NestedPublicRootProducer.rootCertB, h1, h2]
  simp only [h3, and_self, ↓reduceIte, h4, h5]

theorem fieldP_const_g (G g N n : Nat) (hG : G = g + 1) (hN : N = n + 1) (act : List NestKey)
    (prog : List NestHole) (dep kb : Nat) (e nb : ConLeche.Expr) (k : NestFieldKind)
    (h : fieldConst C prog e = some (k, nb)) :
    fieldP C G N act prog dep kb e = some (k, nb, []) := by
  subst hG hN; simp [fieldP, h]

theorem fieldP_hole_g (G g N n : Nat) (hG : G = g + 1) (hN : N = n + 1) (act : List NestKey)
    (prog : List NestHole) (dep kb : Nat) (e nb : ConLeche.Expr) (k : NestFieldKind)
    (h1 : fieldConst C prog e = none) (h2 : piPre C prog e = none)
    (h3 : holePre C kb prog e = some (k, nb)) :
    fieldP C G N act prog dep kb e = some (k, nb, []) := by
  subst hG hN; simp [fieldP, h1, h2, h3]

theorem fieldP_frameHole_g (G g N n : Nat) (hG : G = g + 1) (hN : N = n + 1) (act : List NestKey)
    (prog : List NestHole) (dep kb : Nat) (e nb : ConLeche.Expr) (k : NestFieldKind)
    (h1 : fieldConst C prog e = none) (h2 : piPre C prog e = none)
    (h3 : holePre C kb prog e = none) (h4 : frameHolePre C prog e = some (k, nb)) :
    fieldP C G N act prog dep kb e = some (k, nb, []) := by
  subst hG hN; simp [fieldP, h1, h2, h3, h4]

/-- A frame of two constructors, each walked on its own; the frame's fresh-hole index is given as a number. -/
theorem frameP_two (G gc g2 g1 n : Nat) (hG : G = gc + 1) (hgc : gc = g2 + 2) (hg1 : g1 = g2 + 1)
    (act : List NestKey) (prog : List NestHole) (us : List ConLeche.Level) (ds : List ConLeche.Expr)
    (grp : List (ConLeche.Name × ConLeche.Expr)) (ctors : List (ConLeche.ConstantVal × Nat))
    (c0 c1 : ConLeche.ConstantVal × Nat) (R0 R1 : List NestCtorNf) (hi : Nat)
    (hhi : hi = C.ctx.hiAt prog.length + grp.length)
    (h1 : frameCtorsOf C.ctx (C.ctx.hiAt prog.length) us ds grp = some ctors) (hc : ctors = [c0, c1])
    (h2 : (grp.all fun p => keyAtB C.natSlot C.strSlot C.stage C.view C.ps C.nfuel C.ifuel C.ctx
          (C.ctx.hiAt prog.length) p.1 us ds) = true)
    (e0 : ctorsP C gc n (ConLeche.grpKeys us ds grp ++ act)
          ((ConLeche.grpNews us ds (C.ctx.hiAt prog.length) grp).reverse ++ prog)
          hi us ds (grp.map (·.1))
          (ConLeche.grpHoles (C.ctx.hiAt prog.length) grp) [c0] = some R0)
    (e1 : ctorsP C g1 n (ConLeche.grpKeys us ds grp ++ act)
          ((ConLeche.grpNews us ds (C.ctx.hiAt prog.length) grp).reverse ++ prog)
          hi us ds (grp.map (·.1))
          (ConLeche.grpHoles (C.ctx.hiAt prog.length) grp) [c1] = some R1) :
    frameP C G n act prog us ds grp = some (R0 ++ R1) := by
  subst hhi
  have h := frameP_step_g C G gc n hG act prog us ds grp ctors h1 h2
  have e := ctorsP_split_g C gc g2 g1 n hgc hg1 (ConLeche.grpKeys us ds grp ++ act)
    ((ConLeche.grpNews us ds (C.ctx.hiAt prog.length) grp).reverse ++ prog)
    (C.ctx.hiAt prog.length + grp.length) us ds (grp.map (·.1))
    (ConLeche.grpHoles (C.ctx.hiAt prog.length) grp) c0 [c1]
  rw [e0, e1] at e
  rw [h, hc]
  exact e

theorem collect_nil {α : Type} (f : α → Option (List NestCtorNf)) :
    NestedPublicRootProducer.collect f [] = some [] := by
  simp [NestedPublicRootProducer.collect]

theorem collect_cons {α : Type} (f : α → Option (List NestCtorNf)) (a : α) (l : List α)
    (r1 r2 : List NestCtorNf) (h1 : f a = some r1) (h2 : NestedPublicRootProducer.collect f l = some r2) :
    NestedPublicRootProducer.collect f (a :: l) = some (r1 ++ r2) := by
  simp [NestedPublicRootProducer.collect, h1, h2]

theorem seedB_of (gas n : Nat) (s : ConLeche.NestKey × Nat) (q : Nat × ConLeche.Expr)
    (grp : List (ConLeche.Name × ConLeche.Expr)) (rows : List NestCtorNf)
    (h1 : instLitOf C.ctx (C.ctx.hiAt 0) s.1 = some q)
    (h2 : s.1.ds.length = s.2 ∧
      n ≤ s.1.ds.foldl (fun a d => max a (ConLeche.whnfWalkFuel d)) ConLeche.fuelSlack)
    (h3 : grpTypes C.ctx (C.ctx.hiAt 0) s.1.lvls s.1.ds
      (s.1.cname :: ConLeche.nestFrameMates C.ctx s.1.cname) = some grp)
    (h4 : frameP C gas n [] [] s.1.lvls s.1.ds grp = some rows) :
    NestedPublicRootProducer.seedB C gas n s = some rows := by
  simp only [NestedPublicRootProducer.seedB, h1, h3, h4, h2, and_self, ↓reduceIte]

end VLean.FamilySoundness.NestedPublicWalkProducer
