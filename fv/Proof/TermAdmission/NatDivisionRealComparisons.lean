/- Nat.ble and the comparison proofs used by the exported division proofs.
   Replay terms come from the recorded typing and reduction rows.
   The final example in each namespace checks its source type and value. -/
import Proof.TermAdmission.NatDivisionLtSuccReal
import Proof.TermAdmission.NatBoolDispatchAt
import Spec.ArithmeticCertificate.Data

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofNatLe_of_ble_eq_true
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open CoreSoundness
variable {G : Context}

local syntax "lv" : tactic
local macro_rules | `(tactic| lv) => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | exact .lget_last [_] _ _ rfl
  | exact .lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl)
  | exact .lget_last [_,_] _ _ rfl
  | exact .lget_prev [_,_] _ _ 0 (by decide) (.lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl))
  | exact .lget_prev [_,_] _ _ 1 (by decide) (.lget_last [_] _ _ rfl)
  | exact .lmax_same _
  | exact .lmax_zero_r _
  | exact .linstls_skip _ _ rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_proj <;> try rfl
  | apply LInstS.linsts_let <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstLS.linstls_param
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_max <;> first | rfl | decide | skip
  | apply LInstS.linsts_const <;> try rfl
  | refine LInstAS.linstas_snoc [_,_] [_,_] _ _ _ ?_ ?_
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | exact .linstas_nil _
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_)

local macro "exactAbs" : tactic => `(tactic|
  exact bindCorrect _ _ _ _ (by simp [agrees, Expr.fvb]))

private theorem relax {a b : Expr} (h : Core.DefEq G.1 G.2 a b true)
    (la : a.lbr = 0) (lb : b.lbr = 0) : Core.DefEq G.1 G.2 a b false :=
  baseFull (.defeq_symm a b true false (baseFull (.defeq_symm b a true true h ⟨lb,la,.inr rfl⟩))
    ⟨la,lb,.inl rfl⟩)


private abbrev e0 : Expr := (Expr.sort (Level.succ Level.zero))
private abbrev e2 : Expr := (Expr.sort (Level.succ (Level.param 0)))
private abbrev e4 : Expr := (Expr.const 71 [(Level.param 0)])
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e6 : Expr := (Expr.app e4 e5)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e10 : Expr := (Expr.pi e8 e9)
private abbrev e11 : Expr := (Expr.pi e7 e10)
private abbrev e12 : Expr := (Expr.pi e6 e11)
private abbrev e13 : Expr := (Expr.pi e2 e12)
private abbrev e19 : Expr := (Expr.const 71 [Level.zero])
private abbrev e1 : Expr := (Expr.const 0 [])
private abbrev e20 : Expr := (Expr.app e19 e1)
private abbrev e256 : Expr := (Expr.sort (Level.param 0))
private abbrev e335 : Expr := (Expr.pi e1 e256)
private abbrev e369 : Expr := (Expr.const 10 [(Level.param 0)])
private abbrev e370 : Expr := (Expr.app e369 e8)
private abbrev e371 : Expr := (Expr.app e370 e5)
private abbrev e45 : Expr := (Expr.bvar 3)
private abbrev e360 : Expr := (Expr.app e45 e7)
private abbrev e372 : Expr := (Expr.pi e371 e360)
private abbrev e373 : Expr := (Expr.pi e1 e372)
private abbrev e90 : Expr := (Expr.app e8 e7)
private abbrev e374 : Expr := (Expr.pi e373 e90)
private abbrev e375 : Expr := (Expr.pi e1 e374)
private abbrev e376 : Expr := (Expr.pi e335 e375)
private abbrev e574 : Expr := (Expr.const 10 [Level.zero])
private abbrev e576 : Expr := (Expr.const 170 [(Level.succ Level.zero)])
private abbrev e577 : Expr := (Expr.const 15 [])
private abbrev e578 : Expr := (Expr.app e576 e577)
private abbrev e660 : Expr := (Expr.const 21 [])
private abbrev e661 : Expr := (Expr.app e660 e7)
private abbrev e662 : Expr := (Expr.app e661 e5)
private abbrev e663 : Expr := (Expr.app e578 e662)
private abbrev e636 : Expr := (Expr.const 17 [])
private abbrev e664 : Expr := (Expr.app e663 e636)
private abbrev e17 : Expr := (Expr.const 74 [Level.zero])
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e32 : Expr := (Expr.const 75 [])
private abbrev e33 : Expr := (Expr.app e18 e32)
private abbrev e109 : Expr := (Expr.app e33 e8)
private abbrev e665 : Expr := (Expr.app e109 e7)
private abbrev e666 : Expr := (Expr.pi e664 e665)
private abbrev e667 : Expr := (Expr.pi e1 e666)
private abbrev e668 : Expr := (Expr.lam e1 e667)
private abbrev e669 : Expr := (Expr.app e574 e668)
private abbrev e670 : Expr := (Expr.app e669 e5)
private abbrev e671 : Expr := (Expr.app e660 e8)
private abbrev e672 : Expr := (Expr.app e671 e5)
private abbrev e673 : Expr := (Expr.app e578 e672)
private abbrev e674 : Expr := (Expr.app e673 e636)
private abbrev e46 : Expr := (Expr.app e33 e45)
private abbrev e675 : Expr := (Expr.app e46 e7)
private abbrev e676 : Expr := (Expr.pi e674 e675)
private abbrev e677 : Expr := (Expr.pi e1 e676)
private abbrev e678 : Expr := (Expr.pi e670 e677)
private abbrev e679 : Expr := (Expr.pi e1 e678)
private abbrev e21 : Expr := (Expr.pi e7 e9)
private abbrev e22 : Expr := (Expr.pi e5 e21)
private abbrev e575 : Expr := (Expr.pi e256 e22)
private abbrev e579 : Expr := (Expr.pi e1 e577)
private abbrev e580 : Expr := (Expr.pi e1 e579)
private abbrev e4977 : Expr := (Expr.app e19 e5)
private abbrev e4978 : Expr := (Expr.pi e4977 e11)
private abbrev e4979 : Expr := (Expr.pi e0 e4978)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e4980 : Expr := (Expr.pi e20 e29)
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e4965 : Expr := (Expr.app e33 e4964)
private abbrev e4972 : Expr := (Expr.fvar 1 e1)
private abbrev e4973 : Expr := (Expr.app e4965 e4972)
private abbrev e5950 : Expr := (Expr.pi e0 e22)
private abbrev e1808 : Expr := (Expr.pi e577 e9)
private abbrev e4145 : Expr := (Expr.pi e577 e1808)
private abbrev e5937 : Expr := (Expr.app e660 e4964)
private abbrev e5946 : Expr := (Expr.app e5937 e4972)
private abbrev e5947 : Expr := (Expr.app e578 e5946)
private abbrev e5948 : Expr := (Expr.app e5947 e636)
private abbrev e5949 : Expr := (Expr.pi e5948 e4973)
private abbrev e5951 : Expr := (Expr.fvar 2 e5948)
private abbrev e5938 : Expr := (Expr.app e5937 e5)
private abbrev e5939 : Expr := (Expr.app e578 e5938)
private abbrev e5940 : Expr := (Expr.app e5939 e636)
private abbrev e5941 : Expr := (Expr.app e4965 e7)
private abbrev e5942 : Expr := (Expr.pi e5940 e5941)
private abbrev e5943 : Expr := (Expr.pi e1 e5942)
private abbrev e6143 : Expr := (Expr.app e668 e4964)
private abbrev e749 : Expr := (Expr.pi e1 e667)
private abbrev e6625 : Expr := (Expr.app e574 e8)
private abbrev e6626 : Expr := (Expr.app e6625 e5)
private abbrev e6627 : Expr := (Expr.pi e6626 e360)
private abbrev e6628 : Expr := (Expr.pi e1 e6627)
private abbrev e6629 : Expr := (Expr.pi e6628 e90)
private abbrev e6630 : Expr := (Expr.pi e1 e6629)
private abbrev e6631 : Expr := (Expr.pi e28 e6630)
private abbrev e750 : Expr := (Expr.const 14 [Level.zero])
private abbrev e6093 : Expr := (Expr.app e668 e7)
private abbrev e6632 : Expr := (Expr.pi e670 e6093)
private abbrev e6633 : Expr := (Expr.pi e1 e6632)
private abbrev e6634 : Expr := (Expr.pi e6633 e6093)
private abbrev e6635 : Expr := (Expr.pi e1 e6634)
private abbrev e751 : Expr := (Expr.app e750 e668)
private abbrev e6636 : Expr := (Expr.pi e6633 e6143)
private abbrev e6615 : Expr := (Expr.app e751 e4964)
private abbrev e753 : Expr := (Expr.const 946 [])
private abbrev e5936 : Expr := (Expr.app e669 e4964)
private abbrev e6637 : Expr := (Expr.pi e5936 e6143)
private abbrev e5944 : Expr := (Expr.pi e5936 e5943)
private abbrev e5952 : Expr := (Expr.fvar 1 e5936)
private abbrev e6616 : Expr := (Expr.app e6615 e753)
private abbrev e6621 : Expr := (Expr.app e6616 e4972)
private abbrev e6624 : Expr := (Expr.app e6621 e5951)
private abbrev e6622 : Expr := (Expr.app e6621 e5)
private abbrev e6623 : Expr := (Expr.lam e5948 e6622)
private abbrev e6617 : Expr := (Expr.app e6616 e7)
private abbrev e6618 : Expr := (Expr.app e6617 e5)
private abbrev e6619 : Expr := (Expr.lam e5940 e6618)
private abbrev e6620 : Expr := (Expr.lam e1 e6619)
private abbrev e752 : Expr := (Expr.app e751 e8)
private abbrev e754 : Expr := (Expr.app e752 e753)
private abbrev e755 : Expr := (Expr.app e754 e7)
private abbrev e756 : Expr := (Expr.app e755 e5)
private abbrev e757 : Expr := (Expr.lam e664 e756)
private abbrev e758 : Expr := (Expr.lam e1 e757)
private abbrev e759 : Expr := (Expr.lam e1 e758)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 74 1 e13 0
  c4 : G.1.constType 75 0 e20 0
  c26 : G.1.constType 14 1 e376 0
  c42 : G.1.constType 946 0 e679 0
  c43 : G.1.constType 170 1 e575 0
  c44 : G.1.constType 15 0 e0 0
  c45 : G.1.constType 21 0 e580 0
  c48 : G.1.constType 17 0 e577 0

private theorem h1 (s : Reads G) : Core.Check G.1 G.2 e1 e0 :=
  baseFull (.check_const 0 0 0 [] e0 e0 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h40 (s : Reads G) : Core.Check G.1 G.2 e17 e4979 :=
  baseFull (.check_const 74 1 0 [Level.zero] e13 e4979 rfl s.c2 (by lv) ⟨by decide, by decide⟩)

private theorem h51 (s : Reads G) : Core.Check G.1 G.2 e18 e4980 :=
  baseFull (.check_app e17 e1 e4979 e0 e4978 e0 e4980 (h40 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e4978 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h53 (s : Reads G) : Core.Check G.1 G.2 e32 e20 :=
  baseFull (.check_const 75 0 0 [] e20 e20 rfl s.c4 (by lv) ⟨by decide, by decide⟩)

private theorem h55 (s : Reads G) : Core.Check G.1 G.2 e33 e29 :=
  baseFull (.check_app e18 e32 e4980 e20 e29 e20 e29 (h51 s) (.inl rfl) (h53 s) (fun h => (h rfl).elim) (by exact plugCorrect [e32] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h56 (s : Reads G) : Core.Check G.1 G.2 e4964 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h58 (s : Reads G) : Core.Check G.1 G.2 e4965 e28 :=
  baseFull (.check_app e33 e4964 e29 e1 e28 e1 e28 (h55 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h59 (s : Reads G) : Core.Check G.1 G.2 e4972 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h61 (s : Reads G) : Core.Check G.1 G.2 e4973 e9 :=
  baseFull (.check_app e4965 e4972 e28 e1 e9 e1 e9 (h58 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2467 (s : Reads G) : Core.Check G.1 G.2 e576 e5950 :=
  baseFull (.check_const 170 1 0 [(Level.succ Level.zero)] e575 e5950 rfl s.c43 (by lv) ⟨by decide, by decide⟩)

private theorem h2468 (s : Reads G) : Core.Check G.1 G.2 e577 e0 :=
  baseFull (.check_const 15 0 0 [] e0 e0 rfl s.c44 (by lv) ⟨by decide, by decide⟩)

private theorem h2475 (s : Reads G) : Core.Check G.1 G.2 e578 e4145 :=
  baseFull (.check_app e576 e577 e5950 e0 e22 e0 e4145 (h2467 s) (.inl rfl) (h2468 s) (fun h => (h rfl).elim) (by exact plugCorrect [e577] rfl e22 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2477 (s : Reads G) : Core.Check G.1 G.2 e660 e580 :=
  baseFull (.check_const 21 0 0 [] e580 e580 rfl s.c45 (by lv) ⟨by decide, by decide⟩)

private theorem h2479 (s : Reads G) : Core.Check G.1 G.2 e5937 e579 :=
  baseFull (.check_app e660 e4964 e580 e1 e579 e1 e579 (h2477 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e579 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2481 (s : Reads G) : Core.Check G.1 G.2 e5946 e577 :=
  baseFull (.check_app e5937 e4972 e579 e1 e577 e1 e577 (h2479 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e577 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2483 (s : Reads G) : Core.Check G.1 G.2 e5947 e1808 :=
  baseFull (.check_app e578 e5946 e4145 e577 e1808 e577 e1808 (h2475 s) (.inl rfl) (h2481 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5946] rfl e1808 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2485 (s : Reads G) : Core.Check G.1 G.2 e636 e577 :=
  baseFull (.check_const 17 0 0 [] e577 e577 rfl s.c48 (by lv) ⟨by decide, by decide⟩)

private theorem h2487 (s : Reads G) : Core.Check G.1 G.2 e5948 e9 :=
  baseFull (.check_app e5947 e636 e1808 e577 e9 e577 e9 (h2483 s) (.inl rfl) (h2485 s) (fun h => (h rfl).elim) (by exact plugCorrect [e636] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2489 (s : Reads G) : Core.Check G.1 G.2 e5949 e9 :=
  baseFull (.check_pi e5948 e4973 e4973 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e5951] rfl e4973 0 (by decide)) (h2487 s) (.inl rfl) (h61 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h2490 (s : Reads G) : Core.Check G.1 G.2 e5943 e9 :=
  baseFull (.check_pi e1 e5942 e5949 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4972] rfl e5942 0 (by decide)) (h1 s) (.inl rfl) (h2489 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h2492 (s : Reads G) : Core.Check G.1 G.2 e668 e28 :=
  baseFull (.check_lam e1 e667 e5943 e9 e9 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e667 0 (by decide)) (h1 s) (.inl rfl) (h2490 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h3064 (s : Reads G) : Core.Red G.1 G.2 e6143 e5943 :=
  baseFull (.red_beta e1 e667 e4964 e5943 (by exact plugCorrect [e4964] rfl e667 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4190 (s : Reads G) : Core.Check G.1 G.2 e749 e9 :=
  baseFull (.check_pi e1 e667 e5943 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4964] rfl e667 0 (by decide)) (h1 s) (.inl rfl) (h2490 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4216 (s : Reads G) : Core.Check G.1 G.2 e750 e6631 :=
  baseFull (.check_const 14 1 0 [Level.zero] e376 e6631 rfl s.c26 (by lv) ⟨by decide, by decide⟩)

private theorem h4228 (s : Reads G) : Core.Check G.1 G.2 e751 e6635 :=
  baseFull (.check_app e750 e668 e6631 e28 e6630 e28 e6635 (h4216 s) (.inl rfl) (h2492 s) (fun h => (h rfl).elim) (by exact plugCorrect [e668] rfl e6630 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4231 (s : Reads G) : Core.Check G.1 G.2 e6615 e6636 :=
  baseFull (.check_app e751 e4964 e6635 e1 e6634 e1 e6636 (h4228 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e6634 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4233 (s : Reads G) : Core.Check G.1 G.2 e753 e679 :=
  baseFull (.check_const 946 0 0 [] e679 e679 rfl s.c42 (by lv) ⟨by decide, by decide⟩)

private theorem h4238 (s : Reads G) : Core.DefEq G.1 G.2 e6143 e5943 true :=
  baseFull (.defeq_red e6143 e5943 e5943 true true false (h3064 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e5943 [] (Spine.spine_head e5943 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4239 (s : Reads G) : Core.DefEq G.1 G.2 e5943 e6143 true :=
  baseFull (.defeq_symm e5943 e6143 true true (h4238 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4240 (s : Reads G) : Core.DefEq G.1 G.2 e5944 e6637 true :=
  baseFull (.defeq_pi e5936 e5936 e5943 e6143 e5943 e6143 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e5952] rfl e5943 0 (by decide)) (by exact plugCorrect [e5952] rfl e6143 0 (by decide)) (fun _ => h4239 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h4241 (s : Reads G) : Core.DefEq G.1 G.2 e679 e6633 true :=
  baseFull (.defeq_pi e1 e1 e678 e6632 e5944 e6637 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e678 0 (by decide)) (by exact plugCorrect [e4964] rfl e6632 0 (by decide)) (fun _ => h4240 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h4243 (s : Reads G) : Core.Check G.1 G.2 e6616 e6143 :=
  baseFull (.check_app e6615 e753 e6636 e6633 e6143 e679 e6143 (h4231 s) (.inl rfl) (h4233 s) (fun _ => h4241 s) (by exact plugCorrect [e753] rfl e6143 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4244 (s : Reads G) : Core.Check G.1 G.2 e6621 e5949 :=
  baseFull (.check_app e6616 e4972 e6143 e1 e5942 e1 e5949 (h4243 s) (.inr (h3064 s)) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e5942 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4245 (s : Reads G) : Core.Check G.1 G.2 e5951 e5948 :=
  baseFull (.check_fvar 2 e5948 ⟨by decide, by decide⟩)

private theorem h4246 (s : Reads G) : Core.Check G.1 G.2 e6624 e4973 :=
  baseFull (.check_app e6621 e5951 e5949 e5948 e4973 e5948 e4973 (h4244 s) (.inl rfl) (h4245 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5951] rfl e4973 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4248 (s : Reads G) : Core.Check G.1 G.2 e6623 e5949 :=
  baseFull (.check_lam e5948 e6622 e6624 e4973 e4973 e9 2 Level.zero (by decide) (by exact plugCorrect [e5951] rfl e6622 0 (by decide)) (h2487 s) (.inl rfl) (h4246 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4252 (s : Reads G) : Core.Check G.1 G.2 e6620 e5943 :=
  baseFull (.check_lam e1 e6619 e6623 e5949 e5942 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e6619 0 (by decide)) (h1 s) (.inl rfl) (h4248 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4258 (s : Reads G) : Core.Check G.1 G.2 e759 e749 :=
  baseFull (.check_lam e1 e758 e6620 e5943 e667 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e758 0 (by decide)) (h1 s) (.inl rfl) (h4252 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e749
def declValue : Expr := e759
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le_of_ble_eq_true"),0,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h4190 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h4258 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 15 => (ConLeche.Name.str .anonymous "Bool")
  | 17 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Bool") "true")
  | 170 => (ConLeche.Name.str .anonymous "Eq")
  | 74 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LE") "le")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 21 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "ble")
  | 14 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "brecOn")
  | 946 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le_of_ble_eq_true") "_f")
  | 75 => (ConLeche.Name.str .anonymous "instLENat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .thmDecl cv v => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 947).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 947)) := by decide

end VLean.TermAdmission.NatProofNatLe_of_ble_eq_true

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofNatNot_le_of_not_ble_eq_true
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open CoreSoundness
variable {G : Context}

local syntax "lv" : tactic
local macro_rules | `(tactic| lv) => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | exact .lget_last [_] _ _ rfl
  | exact .lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl)
  | exact .lget_last [_,_] _ _ rfl
  | exact .lget_prev [_,_] _ _ 0 (by decide) (.lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl))
  | exact .lget_prev [_,_] _ _ 1 (by decide) (.lget_last [_] _ _ rfl)
  | exact .lmax_same _
  | exact .lmax_zero_r _
  | exact .linstls_skip _ _ rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_proj <;> try rfl
  | apply LInstS.linsts_let <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstLS.linstls_param
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_max <;> first | rfl | decide | skip
  | apply LInstS.linsts_const <;> try rfl
  | refine LInstAS.linstas_snoc [_,_] [_,_] _ _ _ ?_ ?_
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | exact .linstas_nil _
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_)

local macro "exactAbs" : tactic => `(tactic|
  exact bindCorrect _ _ _ _ (by simp [agrees, Expr.fvb]))

private theorem relax {a b : Expr} (h : Core.DefEq G.1 G.2 a b true)
    (la : a.lbr = 0) (lb : b.lbr = 0) : Core.DefEq G.1 G.2 a b false :=
  baseFull (.defeq_symm a b true false (baseFull (.defeq_symm b a true true h ⟨lb,la,.inr rfl⟩))
    ⟨la,lb,.inl rfl⟩)


private abbrev e0 : Expr := (Expr.sort (Level.succ Level.zero))
private abbrev e2 : Expr := (Expr.sort (Level.succ (Level.param 0)))
private abbrev e4 : Expr := (Expr.const 71 [(Level.param 0)])
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e6 : Expr := (Expr.app e4 e5)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e10 : Expr := (Expr.pi e8 e9)
private abbrev e11 : Expr := (Expr.pi e7 e10)
private abbrev e12 : Expr := (Expr.pi e6 e11)
private abbrev e13 : Expr := (Expr.pi e2 e12)
private abbrev e19 : Expr := (Expr.const 71 [Level.zero])
private abbrev e1 : Expr := (Expr.const 0 [])
private abbrev e20 : Expr := (Expr.app e19 e1)
private abbrev e256 : Expr := (Expr.sort (Level.param 0))
private abbrev e21 : Expr := (Expr.pi e7 e9)
private abbrev e22 : Expr := (Expr.pi e5 e21)
private abbrev e575 : Expr := (Expr.pi e256 e22)
private abbrev e577 : Expr := (Expr.const 15 [])
private abbrev e579 : Expr := (Expr.pi e1 e577)
private abbrev e580 : Expr := (Expr.pi e1 e579)
private abbrev e764 : Expr := (Expr.const 155 [])
private abbrev e765 : Expr := (Expr.app e764 e8)
private abbrev e766 : Expr := (Expr.pi e765 e8)
private abbrev e767 : Expr := (Expr.pi e7 e766)
private abbrev e768 : Expr := (Expr.pi e256 e767)
private abbrev e769 : Expr := (Expr.pi e9 e768)
private abbrev e760 : Expr := (Expr.pi e9 e9)
private abbrev e17 : Expr := (Expr.const 74 [Level.zero])
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e32 : Expr := (Expr.const 75 [])
private abbrev e33 : Expr := (Expr.app e18 e32)
private abbrev e34 : Expr := (Expr.app e33 e7)
private abbrev e35 : Expr := (Expr.app e34 e5)
private abbrev e576 : Expr := (Expr.const 170 [(Level.succ Level.zero)])
private abbrev e578 : Expr := (Expr.app e576 e577)
private abbrev e660 : Expr := (Expr.const 21 [])
private abbrev e671 : Expr := (Expr.app e660 e8)
private abbrev e1644 : Expr := (Expr.app e671 e7)
private abbrev e1645 : Expr := (Expr.app e578 e1644)
private abbrev e636 : Expr := (Expr.const 17 [])
private abbrev e1646 : Expr := (Expr.app e1645 e636)
private abbrev e1647 : Expr := (Expr.pi e35 e1646)
private abbrev e1648 : Expr := (Expr.pi e1 e1647)
private abbrev e1649 : Expr := (Expr.pi e1 e1648)
private abbrev e761 : Expr := (Expr.const 153 [])
private abbrev e762 : Expr := (Expr.pi e5 e761)
private abbrev e763 : Expr := (Expr.lam e9 e762)
private abbrev e4977 : Expr := (Expr.app e19 e5)
private abbrev e4978 : Expr := (Expr.pi e4977 e11)
private abbrev e4979 : Expr := (Expr.pi e0 e4978)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e4980 : Expr := (Expr.pi e20 e29)
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e4965 : Expr := (Expr.app e33 e4964)
private abbrev e4972 : Expr := (Expr.fvar 1 e1)
private abbrev e4973 : Expr := (Expr.app e4965 e4972)
private abbrev e5950 : Expr := (Expr.pi e0 e22)
private abbrev e1808 : Expr := (Expr.pi e577 e9)
private abbrev e4145 : Expr := (Expr.pi e577 e1808)
private abbrev e5937 : Expr := (Expr.app e660 e4964)
private abbrev e5946 : Expr := (Expr.app e5937 e4972)
private abbrev e5947 : Expr := (Expr.app e578 e5946)
private abbrev e5948 : Expr := (Expr.app e5947 e636)
private abbrev e10708 : Expr := (Expr.app e764 e5948)
private abbrev e10709 : Expr := (Expr.app e764 e4973)
private abbrev e10710 : Expr := (Expr.pi e10708 e10709)
private abbrev e10711 : Expr := (Expr.fvar 2 e10708)
private abbrev e5938 : Expr := (Expr.app e5937 e5)
private abbrev e5939 : Expr := (Expr.app e578 e5938)
private abbrev e5940 : Expr := (Expr.app e5939 e636)
private abbrev e10704 : Expr := (Expr.app e764 e5940)
private abbrev e5941 : Expr := (Expr.app e4965 e7)
private abbrev e10705 : Expr := (Expr.app e764 e5941)
private abbrev e10706 : Expr := (Expr.pi e10704 e10705)
private abbrev e10707 : Expr := (Expr.pi e1 e10706)
private abbrev e661 : Expr := (Expr.app e660 e7)
private abbrev e662 : Expr := (Expr.app e661 e5)
private abbrev e663 : Expr := (Expr.app e578 e662)
private abbrev e664 : Expr := (Expr.app e663 e636)
private abbrev e1691 : Expr := (Expr.app e764 e664)
private abbrev e109 : Expr := (Expr.app e33 e8)
private abbrev e665 : Expr := (Expr.app e109 e7)
private abbrev e1692 : Expr := (Expr.app e764 e665)
private abbrev e1693 : Expr := (Expr.pi e1691 e1692)
private abbrev e1694 : Expr := (Expr.pi e1 e1693)
private abbrev e1695 : Expr := (Expr.pi e1 e1694)
private abbrev e10736 : Expr := (Expr.pi e9 e767)
private abbrev e10737 : Expr := (Expr.pi e9 e10736)
private abbrev e1696 : Expr := (Expr.const 978 [Level.zero])
private abbrev e10738 : Expr := (Expr.pi e10708 e8)
private abbrev e10739 : Expr := (Expr.pi e5948 e10738)
private abbrev e10740 : Expr := (Expr.pi e9 e10739)
private abbrev e10722 : Expr := (Expr.app e1696 e5948)
private abbrev e10741 : Expr := (Expr.pi e10708 e761)
private abbrev e10742 : Expr := (Expr.pi e5948 e10741)
private abbrev e10723 : Expr := (Expr.app e10722 e761)
private abbrev e1702 : Expr := (Expr.const 970 [])
private abbrev e4966 : Expr := (Expr.app e4965 e5)
private abbrev e10424 : Expr := (Expr.app e5937 e7)
private abbrev e10425 : Expr := (Expr.app e578 e10424)
private abbrev e10426 : Expr := (Expr.app e10425 e636)
private abbrev e10427 : Expr := (Expr.pi e4966 e10426)
private abbrev e10428 : Expr := (Expr.pi e1 e10427)
private abbrev e10714 : Expr := (Expr.app e1702 e4964)
private abbrev e10429 : Expr := (Expr.pi e4973 e5948)
private abbrev e10724 : Expr := (Expr.app e10714 e4972)
private abbrev e10732 : Expr := (Expr.fvar 3 e4973)
private abbrev e10733 : Expr := (Expr.app e10724 e10732)
private abbrev e10734 : Expr := (Expr.app e10723 e10733)
private abbrev e10735 : Expr := (Expr.app e10734 e10711)
private abbrev e10743 : Expr := (Expr.pi e4973 e761)
private abbrev e10725 : Expr := (Expr.app e10724 e5)
private abbrev e10726 : Expr := (Expr.app e10723 e10725)
private abbrev e10730 : Expr := (Expr.app e10726 e10711)
private abbrev e10731 : Expr := (Expr.lam e4973 e10730)
private abbrev e10744 : Expr := (Expr.pi e10708 e10743)
private abbrev e10727 : Expr := (Expr.app e10726 e7)
private abbrev e10728 : Expr := (Expr.lam e4973 e10727)
private abbrev e10729 : Expr := (Expr.lam e10708 e10728)
private abbrev e10745 : Expr := (Expr.pi e5941 e761)
private abbrev e10746 : Expr := (Expr.pi e10704 e10745)
private abbrev e10747 : Expr := (Expr.pi e1 e10746)
private abbrev e10434 : Expr := (Expr.app e5937 e8)
private abbrev e10435 : Expr := (Expr.app e578 e10434)
private abbrev e10436 : Expr := (Expr.app e10435 e636)
private abbrev e10712 : Expr := (Expr.app e1696 e10436)
private abbrev e10713 : Expr := (Expr.app e10712 e761)
private abbrev e10715 : Expr := (Expr.app e10714 e8)
private abbrev e10716 : Expr := (Expr.app e10715 e5)
private abbrev e10717 : Expr := (Expr.app e10713 e10716)
private abbrev e10718 : Expr := (Expr.app e10717 e7)
private abbrev e10719 : Expr := (Expr.lam e5941 e10718)
private abbrev e10720 : Expr := (Expr.lam e10704 e10719)
private abbrev e10721 : Expr := (Expr.lam e1 e10720)
private abbrev e10748 : Expr := (Expr.pi e665 e761)
private abbrev e10749 : Expr := (Expr.pi e1691 e10748)
private abbrev e10750 : Expr := (Expr.pi e1 e10749)
private abbrev e10751 : Expr := (Expr.pi e1 e10750)
private abbrev e45 : Expr := (Expr.bvar 3)
private abbrev e1595 : Expr := (Expr.app e660 e45)
private abbrev e1697 : Expr := (Expr.app e1595 e8)
private abbrev e1698 : Expr := (Expr.app e578 e1697)
private abbrev e1699 : Expr := (Expr.app e1698 e636)
private abbrev e1700 : Expr := (Expr.app e1696 e1699)
private abbrev e1701 : Expr := (Expr.app e1700 e761)
private abbrev e1703 : Expr := (Expr.app e1702 e45)
private abbrev e1704 : Expr := (Expr.app e1703 e8)
private abbrev e1705 : Expr := (Expr.app e1704 e5)
private abbrev e1706 : Expr := (Expr.app e1701 e1705)
private abbrev e1707 : Expr := (Expr.app e1706 e7)
private abbrev e1708 : Expr := (Expr.lam e665 e1707)
private abbrev e1709 : Expr := (Expr.lam e1691 e1708)
private abbrev e1710 : Expr := (Expr.lam e1 e1709)
private abbrev e1711 : Expr := (Expr.lam e1 e1710)
private abbrev e10752 : Expr := (Expr.app e763 e4973)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 74 1 e13 0
  c4 : G.1.constType 75 0 e20 0
  c43 : G.1.constType 170 1 e575 0
  c44 : G.1.constType 15 0 e0 0
  c45 : G.1.constType 21 0 e580 0
  c48 : G.1.constType 17 0 e577 0
  c53 : G.1.constType 978 1 e769 0
  c54 : G.1.constType 155 0 e760 0
  c55 : G.1.constType 153 0 e9 0
  c83 : G.1.constType 970 0 e1649 0
  v54 : G.1.constValue 155 e763 0
  plain54 : G.1.natOpClass 155 = 0
  elim54 : G.1.eliminator 155 = false

private theorem h1 (s : Reads G) : Core.Check G.1 G.2 e1 e0 :=
  baseFull (.check_const 0 0 0 [] e0 e0 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h40 (s : Reads G) : Core.Check G.1 G.2 e17 e4979 :=
  baseFull (.check_const 74 1 0 [Level.zero] e13 e4979 rfl s.c2 (by lv) ⟨by decide, by decide⟩)

private theorem h51 (s : Reads G) : Core.Check G.1 G.2 e18 e4980 :=
  baseFull (.check_app e17 e1 e4979 e0 e4978 e0 e4980 (h40 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e4978 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h53 (s : Reads G) : Core.Check G.1 G.2 e32 e20 :=
  baseFull (.check_const 75 0 0 [] e20 e20 rfl s.c4 (by lv) ⟨by decide, by decide⟩)

private theorem h55 (s : Reads G) : Core.Check G.1 G.2 e33 e29 :=
  baseFull (.check_app e18 e32 e4980 e20 e29 e20 e29 (h51 s) (.inl rfl) (h53 s) (fun h => (h rfl).elim) (by exact plugCorrect [e32] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h56 (s : Reads G) : Core.Check G.1 G.2 e4964 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h58 (s : Reads G) : Core.Check G.1 G.2 e4965 e28 :=
  baseFull (.check_app e33 e4964 e29 e1 e28 e1 e28 (h55 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h59 (s : Reads G) : Core.Check G.1 G.2 e4972 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h61 (s : Reads G) : Core.Check G.1 G.2 e4973 e9 :=
  baseFull (.check_app e4965 e4972 e28 e1 e9 e1 e9 (h58 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2467 (s : Reads G) : Core.Check G.1 G.2 e576 e5950 :=
  baseFull (.check_const 170 1 0 [(Level.succ Level.zero)] e575 e5950 rfl s.c43 (by lv) ⟨by decide, by decide⟩)

private theorem h2468 (s : Reads G) : Core.Check G.1 G.2 e577 e0 :=
  baseFull (.check_const 15 0 0 [] e0 e0 rfl s.c44 (by lv) ⟨by decide, by decide⟩)

private theorem h2475 (s : Reads G) : Core.Check G.1 G.2 e578 e4145 :=
  baseFull (.check_app e576 e577 e5950 e0 e22 e0 e4145 (h2467 s) (.inl rfl) (h2468 s) (fun h => (h rfl).elim) (by exact plugCorrect [e577] rfl e22 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2477 (s : Reads G) : Core.Check G.1 G.2 e660 e580 :=
  baseFull (.check_const 21 0 0 [] e580 e580 rfl s.c45 (by lv) ⟨by decide, by decide⟩)

private theorem h2479 (s : Reads G) : Core.Check G.1 G.2 e5937 e579 :=
  baseFull (.check_app e660 e4964 e580 e1 e579 e1 e579 (h2477 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e579 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2481 (s : Reads G) : Core.Check G.1 G.2 e5946 e577 :=
  baseFull (.check_app e5937 e4972 e579 e1 e577 e1 e577 (h2479 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e577 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2483 (s : Reads G) : Core.Check G.1 G.2 e5947 e1808 :=
  baseFull (.check_app e578 e5946 e4145 e577 e1808 e577 e1808 (h2475 s) (.inl rfl) (h2481 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5946] rfl e1808 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2485 (s : Reads G) : Core.Check G.1 G.2 e636 e577 :=
  baseFull (.check_const 17 0 0 [] e577 e577 rfl s.c48 (by lv) ⟨by decide, by decide⟩)

private theorem h2487 (s : Reads G) : Core.Check G.1 G.2 e5948 e9 :=
  baseFull (.check_app e5947 e636 e1808 e577 e9 e577 e9 (h2483 s) (.inl rfl) (h2485 s) (fun h => (h rfl).elim) (by exact plugCorrect [e636] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4280 (s : Reads G) : Core.Check G.1 G.2 e764 e760 :=
  baseFull (.check_const 155 0 0 [] e760 e760 rfl s.c54 (by lv) ⟨by decide, by decide⟩)

private theorem h4331 (s : Reads G) : Core.Check G.1 G.2 e761 e9 :=
  baseFull (.check_const 153 0 0 [] e9 e9 rfl s.c55 (by lv) ⟨by decide, by decide⟩)

private theorem h4344 (s : Reads G) : Core.Red G.1 G.2 e764 e763 :=
  baseFull (.red_delta 155 0 0 [] e763 e760 e763 rfl s.plain54 s.elim54 s.v54 s.c54 (by lv) ⟨by decide, by decide⟩)

private theorem h14793 (s : Reads G) : Core.Check G.1 G.2 e10708 e9 :=
  baseFull (.check_app e764 e5948 e760 e9 e9 e9 e9 (h4280 s) (.inl rfl) (h2487 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5948] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14796 (s : Reads G) : Core.Check G.1 G.2 e10709 e9 :=
  baseFull (.check_app e764 e4973 e760 e9 e9 e9 e9 (h4280 s) (.inl rfl) (h61 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4973] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14797 (s : Reads G) : Core.Check G.1 G.2 e10710 e9 :=
  baseFull (.check_pi e10708 e10709 e10709 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e10711] rfl e10709 0 (by decide)) (h14793 s) (.inl rfl) (h14796 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h14798 (s : Reads G) : Core.Check G.1 G.2 e10707 e9 :=
  baseFull (.check_pi e1 e10706 e10710 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4972] rfl e10706 0 (by decide)) (h1 s) (.inl rfl) (h14797 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h14799 (s : Reads G) : Core.Check G.1 G.2 e1695 e9 :=
  baseFull (.check_pi e1 e1694 e10707 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4964] rfl e1694 0 (by decide)) (h1 s) (.inl rfl) (h14798 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h14845 (s : Reads G) : Core.Check G.1 G.2 e1696 e10737 :=
  baseFull (.check_const 978 1 0 [Level.zero] e769 e10737 rfl s.c53 (by lv) ⟨by decide, by decide⟩)

private theorem h14855 (s : Reads G) : Core.Check G.1 G.2 e10722 e10740 :=
  baseFull (.check_app e1696 e5948 e10737 e9 e10736 e9 e10740 (h14845 s) (.inl rfl) (h2487 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5948] rfl e10736 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14861 (s : Reads G) : Core.Check G.1 G.2 e10723 e10742 :=
  baseFull (.check_app e10722 e761 e10740 e9 e10739 e9 e10742 (h14855 s) (.inl rfl) (h4331 s) (fun h => (h rfl).elim) (by exact plugCorrect [e761] rfl e10739 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14863 (s : Reads G) : Core.Check G.1 G.2 e1702 e1649 :=
  baseFull (.check_const 970 0 0 [] e1649 e1649 rfl s.c83 (by lv) ⟨by decide, by decide⟩)

private theorem h14864 (s : Reads G) : Core.Check G.1 G.2 e10714 e10428 :=
  baseFull (.check_app e1702 e4964 e1649 e1 e1648 e1 e10428 (h14863 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e1648 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14865 (s : Reads G) : Core.Check G.1 G.2 e10724 e10429 :=
  baseFull (.check_app e10714 e4972 e10428 e1 e10427 e1 e10429 (h14864 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e10427 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14866 (s : Reads G) : Core.Check G.1 G.2 e10732 e4973 :=
  baseFull (.check_fvar 3 e4973 ⟨by decide, by decide⟩)

private theorem h14868 (s : Reads G) : Core.Check G.1 G.2 e10733 e5948 :=
  baseFull (.check_app e10724 e10732 e10429 e4973 e5948 e4973 e5948 (h14865 s) (.inl rfl) (h14866 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10732] rfl e5948 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14870 (s : Reads G) : Core.Check G.1 G.2 e10734 e10741 :=
  baseFull (.check_app e10723 e10733 e10742 e5948 e10741 e5948 e10741 (h14861 s) (.inl rfl) (h14868 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10733] rfl e10741 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14871 (s : Reads G) : Core.Check G.1 G.2 e10711 e10708 :=
  baseFull (.check_fvar 2 e10708 ⟨by decide, by decide⟩)

private theorem h14873 (s : Reads G) : Core.Check G.1 G.2 e10735 e761 :=
  baseFull (.check_app e10734 e10711 e10741 e10708 e761 e10708 e761 (h14870 s) (.inl rfl) (h14871 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10711] rfl e761 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14875 (s : Reads G) : Core.Check G.1 G.2 e10731 e10743 :=
  baseFull (.check_lam e4973 e10730 e10735 e761 e761 e9 3 Level.zero (by decide) (by exact plugCorrect [e10732] rfl e10730 0 (by decide)) (h61 s) (.inl rfl) (h14873 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h14877 (s : Reads G) : Core.Check G.1 G.2 e10729 e10744 :=
  baseFull (.check_lam e10708 e10728 e10731 e10743 e10743 e9 2 Level.zero (by decide) (by exact plugCorrect [e10711] rfl e10728 0 (by decide)) (h14793 s) (.inl rfl) (h14875 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h14883 (s : Reads G) : Core.Check G.1 G.2 e10721 e10747 :=
  baseFull (.check_lam e1 e10720 e10729 e10744 e10746 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e10720 0 (by decide)) (h1 s) (.inl rfl) (h14877 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h14890 (s : Reads G) : Core.Check G.1 G.2 e1711 e10751 :=
  baseFull (.check_lam e1 e1710 e10721 e10747 e10750 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e1710 0 (by decide)) (h1 s) (.inl rfl) (h14883 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h14897 (s : Reads G) : Core.Red G.1 G.2 e10709 e10752 :=
  baseFull (.red_app e764 e763 e4973 (h4344 s) ⟨by decide, by decide⟩)

private theorem h14902 (s : Reads G) : Core.Red G.1 G.2 e10752 e10743 :=
  baseFull (.red_beta e9 e762 e4973 e10743 (by exact plugCorrect [e4973] rfl e762 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14905 (s : Reads G) : Core.DefEq G.1 G.2 e10752 e10743 true :=
  baseFull (.defeq_red e10752 e10743 e10743 true true false (h14902 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e10743 [] (Spine.spine_head e10743 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14906 (s : Reads G) : Core.DefEq G.1 G.2 e10709 e10743 true :=
  baseFull (.defeq_red e10709 e10752 e10743 true true true (h14897 s) (fun _ => h14905 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14907 (s : Reads G) : Core.DefEq G.1 G.2 e10743 e10709 true :=
  baseFull (.defeq_symm e10743 e10709 true true (h14906 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14908 (s : Reads G) : Core.DefEq G.1 G.2 e10744 e10710 true :=
  baseFull (.defeq_pi e10708 e10708 e10743 e10709 e10743 e10709 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e10711] rfl e10743 0 (by decide)) (by exact plugCorrect [e10711] rfl e10709 0 (by decide)) (fun _ => h14907 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h14909 (s : Reads G) : Core.DefEq G.1 G.2 e10747 e10707 true :=
  baseFull (.defeq_pi e1 e1 e10746 e10706 e10744 e10710 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4972] rfl e10746 0 (by decide)) (by exact plugCorrect [e4972] rfl e10706 0 (by decide)) (fun _ => h14908 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h14910 (s : Reads G) : Core.DefEq G.1 G.2 e10751 e1695 true :=
  baseFull (.defeq_pi e1 e1 e10750 e1694 e10747 e10707 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e10750 0 (by decide)) (by exact plugCorrect [e4964] rfl e1694 0 (by decide)) (fun _ => h14909 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e1695
def declValue : Expr := e1711
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "not_le_of_not_ble_eq_true"),0,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h14799 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h14890 s,.inr (relax (h14910 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 15 => (ConLeche.Name.str .anonymous "Bool")
  | 17 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Bool") "true")
  | 170 => (ConLeche.Name.str .anonymous "Eq")
  | 153 => (ConLeche.Name.str .anonymous "False")
  | 74 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LE") "le")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 21 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "ble")
  | 970 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "ble_eq_true_of_le")
  | 155 => (ConLeche.Name.str .anonymous "Not")
  | 978 => (ConLeche.Name.str .anonymous "absurd")
  | 75 => (ConLeche.Name.str .anonymous "instLENat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .thmDecl cv v => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 948).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 948)) := by decide

end VLean.TermAdmission.NatProofNatNot_le_of_not_ble_eq_true

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofNatBle_self_eq_true
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open CoreSoundness
variable {G : Context}

local syntax "lv" : tactic
local macro_rules | `(tactic| lv) => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | exact .lget_last [_] _ _ rfl
  | exact .lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl)
  | exact .lget_last [_,_] _ _ rfl
  | exact .lget_prev [_,_] _ _ 0 (by decide) (.lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl))
  | exact .lget_prev [_,_] _ _ 1 (by decide) (.lget_last [_] _ _ rfl)
  | exact .lmax_same _
  | exact .lmax_zero_r _
  | exact .linstls_skip _ _ rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_proj <;> try rfl
  | apply LInstS.linsts_let <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstLS.linstls_param
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_max <;> first | rfl | decide | skip
  | apply LInstS.linsts_const <;> try rfl
  | refine LInstAS.linstas_snoc [_,_] [_,_] _ _ _ ?_ ?_
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | exact .linstas_nil _
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_)

local macro "exactAbs" : tactic => `(tactic|
  exact bindCorrect _ _ _ _ (by simp [agrees, Expr.fvb]))

private theorem relax {a b : Expr} (h : Core.DefEq G.1 G.2 a b true)
    (la : a.lbr = 0) (lb : b.lbr = 0) : Core.DefEq G.1 G.2 a b false :=
  baseFull (.defeq_symm a b true false (baseFull (.defeq_symm b a true true h ⟨lb,la,.inr rfl⟩))
    ⟨la,lb,.inl rfl⟩)


private abbrev e0 : Expr := (Expr.sort (Level.succ Level.zero))
private abbrev e1 : Expr := (Expr.const 0 [])
private abbrev e256 : Expr := (Expr.sort (Level.param 0))
private abbrev e335 : Expr := (Expr.pi e1 e256)
private abbrev e369 : Expr := (Expr.const 10 [(Level.param 0)])
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e370 : Expr := (Expr.app e369 e8)
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e371 : Expr := (Expr.app e370 e5)
private abbrev e45 : Expr := (Expr.bvar 3)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e360 : Expr := (Expr.app e45 e7)
private abbrev e372 : Expr := (Expr.pi e371 e360)
private abbrev e373 : Expr := (Expr.pi e1 e372)
private abbrev e90 : Expr := (Expr.app e8 e7)
private abbrev e374 : Expr := (Expr.pi e373 e90)
private abbrev e375 : Expr := (Expr.pi e1 e374)
private abbrev e376 : Expr := (Expr.pi e335 e375)
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e21 : Expr := (Expr.pi e7 e9)
private abbrev e22 : Expr := (Expr.pi e5 e21)
private abbrev e575 : Expr := (Expr.pi e256 e22)
private abbrev e577 : Expr := (Expr.const 15 [])
private abbrev e579 : Expr := (Expr.pi e1 e577)
private abbrev e580 : Expr := (Expr.pi e1 e579)
private abbrev e574 : Expr := (Expr.const 10 [Level.zero])
private abbrev e576 : Expr := (Expr.const 170 [(Level.succ Level.zero)])
private abbrev e578 : Expr := (Expr.app e576 e577)
private abbrev e660 : Expr := (Expr.const 21 [])
private abbrev e1296 : Expr := (Expr.app e660 e5)
private abbrev e1297 : Expr := (Expr.app e1296 e5)
private abbrev e1298 : Expr := (Expr.app e578 e1297)
private abbrev e636 : Expr := (Expr.const 17 [])
private abbrev e1299 : Expr := (Expr.app e1298 e636)
private abbrev e1300 : Expr := (Expr.lam e1 e1299)
private abbrev e1301 : Expr := (Expr.app e574 e1300)
private abbrev e1302 : Expr := (Expr.app e1301 e5)
private abbrev e661 : Expr := (Expr.app e660 e7)
private abbrev e1303 : Expr := (Expr.app e661 e7)
private abbrev e1304 : Expr := (Expr.app e578 e1303)
private abbrev e1305 : Expr := (Expr.app e1304 e636)
private abbrev e1306 : Expr := (Expr.pi e1302 e1305)
private abbrev e1307 : Expr := (Expr.pi e1 e1306)
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e5950 : Expr := (Expr.pi e0 e22)
private abbrev e1808 : Expr := (Expr.pi e577 e9)
private abbrev e4145 : Expr := (Expr.pi e577 e1808)
private abbrev e5937 : Expr := (Expr.app e660 e4964)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e6625 : Expr := (Expr.app e574 e8)
private abbrev e6626 : Expr := (Expr.app e6625 e5)
private abbrev e6627 : Expr := (Expr.pi e6626 e360)
private abbrev e6628 : Expr := (Expr.pi e1 e6627)
private abbrev e6629 : Expr := (Expr.pi e6628 e90)
private abbrev e6630 : Expr := (Expr.pi e1 e6629)
private abbrev e6631 : Expr := (Expr.pi e28 e6630)
private abbrev e750 : Expr := (Expr.const 14 [Level.zero])
private abbrev e8902 : Expr := (Expr.app e5937 e4964)
private abbrev e8903 : Expr := (Expr.app e578 e8902)
private abbrev e8904 : Expr := (Expr.app e8903 e636)
private abbrev e8960 : Expr := (Expr.app e1300 e4964)
private abbrev e1327 : Expr := (Expr.pi e1 e1299)
private abbrev e8940 : Expr := (Expr.app e1300 e7)
private abbrev e9135 : Expr := (Expr.pi e1302 e8940)
private abbrev e9136 : Expr := (Expr.pi e1 e9135)
private abbrev e9137 : Expr := (Expr.pi e9136 e8940)
private abbrev e9138 : Expr := (Expr.pi e1 e9137)
private abbrev e1328 : Expr := (Expr.app e750 e1300)
private abbrev e9139 : Expr := (Expr.pi e9136 e8960)
private abbrev e9133 : Expr := (Expr.app e1328 e4964)
private abbrev e1330 : Expr := (Expr.const 972 [])
private abbrev e8901 : Expr := (Expr.app e1301 e4964)
private abbrev e9140 : Expr := (Expr.pi e8901 e8960)
private abbrev e8905 : Expr := (Expr.pi e8901 e8904)
private abbrev e8906 : Expr := (Expr.fvar 1 e8901)
private abbrev e9134 : Expr := (Expr.app e9133 e1330)
private abbrev e9141 : Expr := (Expr.app e1300 e5)
private abbrev e9142 : Expr := (Expr.pi e1 e9141)
private abbrev e1329 : Expr := (Expr.app e1328 e5)
private abbrev e1331 : Expr := (Expr.app e1329 e1330)
private abbrev e1332 : Expr := (Expr.lam e1 e1331)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c26 : G.1.constType 14 1 e376 0
  c43 : G.1.constType 170 1 e575 0
  c44 : G.1.constType 15 0 e0 0
  c45 : G.1.constType 21 0 e580 0
  c48 : G.1.constType 17 0 e577 0
  c67 : G.1.constType 972 0 e1307 0
  plain43 : G.1.natOpClass 170 = 0
  elim43 : G.1.eliminator 170 = false

private theorem h1 (s : Reads G) : Core.Check G.1 G.2 e1 e0 :=
  baseFull (.check_const 0 0 0 [] e0 e0 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h56 (s : Reads G) : Core.Check G.1 G.2 e4964 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h2467 (s : Reads G) : Core.Check G.1 G.2 e576 e5950 :=
  baseFull (.check_const 170 1 0 [(Level.succ Level.zero)] e575 e5950 rfl s.c43 (by lv) ⟨by decide, by decide⟩)

private theorem h2468 (s : Reads G) : Core.Check G.1 G.2 e577 e0 :=
  baseFull (.check_const 15 0 0 [] e0 e0 rfl s.c44 (by lv) ⟨by decide, by decide⟩)

private theorem h2475 (s : Reads G) : Core.Check G.1 G.2 e578 e4145 :=
  baseFull (.check_app e576 e577 e5950 e0 e22 e0 e4145 (h2467 s) (.inl rfl) (h2468 s) (fun h => (h rfl).elim) (by exact plugCorrect [e577] rfl e22 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2477 (s : Reads G) : Core.Check G.1 G.2 e660 e580 :=
  baseFull (.check_const 21 0 0 [] e580 e580 rfl s.c45 (by lv) ⟨by decide, by decide⟩)

private theorem h2479 (s : Reads G) : Core.Check G.1 G.2 e5937 e579 :=
  baseFull (.check_app e660 e4964 e580 e1 e579 e1 e579 (h2477 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e579 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2485 (s : Reads G) : Core.Check G.1 G.2 e636 e577 :=
  baseFull (.check_const 17 0 0 [] e577 e577 rfl s.c48 (by lv) ⟨by decide, by decide⟩)

private theorem h4216 (s : Reads G) : Core.Check G.1 G.2 e750 e6631 :=
  baseFull (.check_const 14 1 0 [Level.zero] e376 e6631 rfl s.c26 (by lv) ⟨by decide, by decide⟩)

private theorem h10075 (s : Reads G) : Core.Check G.1 G.2 e8902 e577 :=
  baseFull (.check_app e5937 e4964 e579 e1 e577 e1 e577 (h2479 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e577 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10077 (s : Reads G) : Core.Check G.1 G.2 e8903 e1808 :=
  baseFull (.check_app e578 e8902 e4145 e577 e1808 e577 e1808 (h2475 s) (.inl rfl) (h10075 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8902] rfl e1808 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10078 (s : Reads G) : Core.Check G.1 G.2 e8904 e9 :=
  baseFull (.check_app e8903 e636 e1808 e577 e9 e577 e9 (h10077 s) (.inl rfl) (h2485 s) (fun h => (h rfl).elim) (by exact plugCorrect [e636] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10079 (s : Reads G) : Core.Check G.1 G.2 e1300 e28 :=
  baseFull (.check_lam e1 e1299 e8904 e9 e9 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e1299 0 (by decide)) (h1 s) (.inl rfl) (h10078 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h10318 (s : Reads G) : Core.Red G.1 G.2 e8960 e8904 :=
  baseFull (.red_beta e1 e1299 e4964 e8904 (by exact plugCorrect [e4964] rfl e1299 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10698 (s : Reads G) : Core.Check G.1 G.2 e1327 e9 :=
  baseFull (.check_pi e1 e1299 e8904 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4964] rfl e1299 0 (by decide)) (h1 s) (.inl rfl) (h10078 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h10714 (s : Reads G) : Core.Check G.1 G.2 e1328 e9138 :=
  baseFull (.check_app e750 e1300 e6631 e28 e6630 e28 e9138 (h4216 s) (.inl rfl) (h10079 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1300] rfl e6630 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10717 (s : Reads G) : Core.Check G.1 G.2 e9133 e9139 :=
  baseFull (.check_app e1328 e4964 e9138 e1 e9137 e1 e9139 (h10714 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e9137 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10719 (s : Reads G) : Core.Check G.1 G.2 e1330 e1307 :=
  baseFull (.check_const 972 0 0 [] e1307 e1307 rfl s.c67 (by lv) ⟨by decide, by decide⟩)

private theorem h10722 (s : Reads G) : Core.DefEq G.1 G.2 e8960 e8904 true :=
  baseFull (.defeq_red e8960 e8904 e8904 true true false (h10318 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e577,e8902,e636]) s.elim43 s.plain43) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10723 (s : Reads G) : Core.DefEq G.1 G.2 e8904 e8960 true :=
  baseFull (.defeq_symm e8904 e8960 true true (h10722 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10724 (s : Reads G) : Core.DefEq G.1 G.2 e8905 e9140 true :=
  baseFull (.defeq_pi e8901 e8901 e8904 e8960 e8904 e8960 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e8906] rfl e8904 0 (by decide)) (by exact plugCorrect [e8906] rfl e8960 0 (by decide)) (fun _ => h10723 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h10725 (s : Reads G) : Core.DefEq G.1 G.2 e1307 e9136 true :=
  baseFull (.defeq_pi e1 e1 e1306 e9135 e8905 e9140 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e1306 0 (by decide)) (by exact plugCorrect [e4964] rfl e9135 0 (by decide)) (fun _ => h10724 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h10727 (s : Reads G) : Core.Check G.1 G.2 e9134 e8960 :=
  baseFull (.check_app e9133 e1330 e9139 e9136 e8960 e1307 e8960 (h10717 s) (.inl rfl) (h10719 s) (fun _ => h10725 s) (by exact plugCorrect [e1330] rfl e8960 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10730 (s : Reads G) : Core.Check G.1 G.2 e1332 e9142 :=
  baseFull (.check_lam e1 e1331 e9134 e8960 e9141 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e1331 0 (by decide)) (h1 s) (.inl rfl) (h10727 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h10733 (s : Reads G) : Core.DefEq G.1 G.2 e9142 e1327 true :=
  baseFull (.defeq_pi e1 e1 e9141 e1299 e8960 e8904 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e9141 0 (by decide)) (by exact plugCorrect [e4964] rfl e1299 0 (by decide)) (fun _ => h10722 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e1327
def declValue : Expr := e1332
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "ble_self_eq_true"),0,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h10698 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h10730 s,.inr (relax (h10733 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 15 => (ConLeche.Name.str .anonymous "Bool")
  | 17 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Bool") "true")
  | 170 => (ConLeche.Name.str .anonymous "Eq")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 21 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "ble")
  | 972 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "ble_self_eq_true") "_f")
  | 14 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "brecOn")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .thmDecl cv v => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 971).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 971)) := by decide

end VLean.TermAdmission.NatProofNatBle_self_eq_true

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofNatBle_succ_eq_true
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open CoreSoundness
variable {G : Context}

local syntax "lv" : tactic
local macro_rules | `(tactic| lv) => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | exact .lget_last [_] _ _ rfl
  | exact .lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl)
  | exact .lget_last [_,_] _ _ rfl
  | exact .lget_prev [_,_] _ _ 0 (by decide) (.lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl))
  | exact .lget_prev [_,_] _ _ 1 (by decide) (.lget_last [_] _ _ rfl)
  | exact .lmax_same _
  | exact .lmax_zero_r _
  | exact .linstls_skip _ _ rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_proj <;> try rfl
  | apply LInstS.linsts_let <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstLS.linstls_param
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_max <;> first | rfl | decide | skip
  | apply LInstS.linsts_const <;> try rfl
  | refine LInstAS.linstas_snoc [_,_] [_,_] _ _ _ ?_ ?_
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | exact .linstas_nil _
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_)

local macro "exactAbs" : tactic => `(tactic|
  exact bindCorrect _ _ _ _ (by simp [agrees, Expr.fvb]))

private theorem relax {a b : Expr} (h : Core.DefEq G.1 G.2 a b true)
    (la : a.lbr = 0) (lb : b.lbr = 0) : Core.DefEq G.1 G.2 a b false :=
  baseFull (.defeq_symm a b true false (baseFull (.defeq_symm b a true true h ⟨lb,la,.inr rfl⟩))
    ⟨la,lb,.inl rfl⟩)


private abbrev e0 : Expr := (Expr.sort (Level.succ Level.zero))
private abbrev e1 : Expr := (Expr.const 0 [])
private abbrev e36 : Expr := (Expr.pi e1 e1)
private abbrev e256 : Expr := (Expr.sort (Level.param 0))
private abbrev e335 : Expr := (Expr.pi e1 e256)
private abbrev e369 : Expr := (Expr.const 10 [(Level.param 0)])
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e370 : Expr := (Expr.app e369 e8)
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e371 : Expr := (Expr.app e370 e5)
private abbrev e45 : Expr := (Expr.bvar 3)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e360 : Expr := (Expr.app e45 e7)
private abbrev e372 : Expr := (Expr.pi e371 e360)
private abbrev e373 : Expr := (Expr.pi e1 e372)
private abbrev e90 : Expr := (Expr.app e8 e7)
private abbrev e374 : Expr := (Expr.pi e373 e90)
private abbrev e375 : Expr := (Expr.pi e1 e374)
private abbrev e376 : Expr := (Expr.pi e335 e375)
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e21 : Expr := (Expr.pi e7 e9)
private abbrev e22 : Expr := (Expr.pi e5 e21)
private abbrev e575 : Expr := (Expr.pi e256 e22)
private abbrev e577 : Expr := (Expr.const 15 [])
private abbrev e579 : Expr := (Expr.pi e1 e577)
private abbrev e580 : Expr := (Expr.pi e1 e579)
private abbrev e574 : Expr := (Expr.const 10 [Level.zero])
private abbrev e576 : Expr := (Expr.const 170 [(Level.succ Level.zero)])
private abbrev e578 : Expr := (Expr.app e576 e577)
private abbrev e660 : Expr := (Expr.const 21 [])
private abbrev e661 : Expr := (Expr.app e660 e7)
private abbrev e662 : Expr := (Expr.app e661 e5)
private abbrev e663 : Expr := (Expr.app e578 e662)
private abbrev e636 : Expr := (Expr.const 17 [])
private abbrev e664 : Expr := (Expr.app e663 e636)
private abbrev e671 : Expr := (Expr.app e660 e8)
private abbrev e37 : Expr := (Expr.const 2 [])
private abbrev e40 : Expr := (Expr.app e37 e7)
private abbrev e1587 : Expr := (Expr.app e671 e40)
private abbrev e1588 : Expr := (Expr.app e578 e1587)
private abbrev e1589 : Expr := (Expr.app e1588 e636)
private abbrev e1590 : Expr := (Expr.pi e664 e1589)
private abbrev e1591 : Expr := (Expr.pi e1 e1590)
private abbrev e1592 : Expr := (Expr.lam e1 e1591)
private abbrev e1593 : Expr := (Expr.app e574 e1592)
private abbrev e1594 : Expr := (Expr.app e1593 e5)
private abbrev e672 : Expr := (Expr.app e671 e5)
private abbrev e673 : Expr := (Expr.app e578 e672)
private abbrev e674 : Expr := (Expr.app e673 e636)
private abbrev e1595 : Expr := (Expr.app e660 e45)
private abbrev e1596 : Expr := (Expr.app e1595 e40)
private abbrev e1597 : Expr := (Expr.app e578 e1596)
private abbrev e1598 : Expr := (Expr.app e1597 e636)
private abbrev e1599 : Expr := (Expr.pi e674 e1598)
private abbrev e1600 : Expr := (Expr.pi e1 e1599)
private abbrev e1601 : Expr := (Expr.pi e1594 e1600)
private abbrev e1602 : Expr := (Expr.pi e1 e1601)
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e4972 : Expr := (Expr.fvar 1 e1)
private abbrev e4974 : Expr := (Expr.app e37 e4972)
private abbrev e5950 : Expr := (Expr.pi e0 e22)
private abbrev e1808 : Expr := (Expr.pi e577 e9)
private abbrev e4145 : Expr := (Expr.pi e577 e1808)
private abbrev e5937 : Expr := (Expr.app e660 e4964)
private abbrev e5946 : Expr := (Expr.app e5937 e4972)
private abbrev e5947 : Expr := (Expr.app e578 e5946)
private abbrev e5948 : Expr := (Expr.app e5947 e636)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e6625 : Expr := (Expr.app e574 e8)
private abbrev e6626 : Expr := (Expr.app e6625 e5)
private abbrev e6627 : Expr := (Expr.pi e6626 e360)
private abbrev e6628 : Expr := (Expr.pi e1 e6627)
private abbrev e6629 : Expr := (Expr.pi e6628 e90)
private abbrev e6630 : Expr := (Expr.pi e1 e6629)
private abbrev e6631 : Expr := (Expr.pi e28 e6630)
private abbrev e750 : Expr := (Expr.const 14 [Level.zero])
private abbrev e5951 : Expr := (Expr.fvar 2 e5948)
private abbrev e9964 : Expr := (Expr.app e5937 e4974)
private abbrev e9965 : Expr := (Expr.app e578 e9964)
private abbrev e9966 : Expr := (Expr.app e9965 e636)
private abbrev e9967 : Expr := (Expr.pi e5948 e9966)
private abbrev e5938 : Expr := (Expr.app e5937 e5)
private abbrev e5939 : Expr := (Expr.app e578 e5938)
private abbrev e5940 : Expr := (Expr.app e5939 e636)
private abbrev e9958 : Expr := (Expr.app e5937 e40)
private abbrev e9959 : Expr := (Expr.app e578 e9958)
private abbrev e9960 : Expr := (Expr.app e9959 e636)
private abbrev e9961 : Expr := (Expr.pi e5940 e9960)
private abbrev e9962 : Expr := (Expr.pi e1 e9961)
private abbrev e10204 : Expr := (Expr.app e1592 e4964)
private abbrev e1634 : Expr := (Expr.pi e1 e1591)
private abbrev e10184 : Expr := (Expr.app e1592 e7)
private abbrev e10418 : Expr := (Expr.pi e1594 e10184)
private abbrev e10419 : Expr := (Expr.pi e1 e10418)
private abbrev e10420 : Expr := (Expr.pi e10419 e10184)
private abbrev e10421 : Expr := (Expr.pi e1 e10420)
private abbrev e1635 : Expr := (Expr.app e750 e1592)
private abbrev e10422 : Expr := (Expr.pi e10419 e10204)
private abbrev e10408 : Expr := (Expr.app e1635 e4964)
private abbrev e1637 : Expr := (Expr.const 975 [])
private abbrev e9957 : Expr := (Expr.app e1593 e4964)
private abbrev e10423 : Expr := (Expr.pi e9957 e10204)
private abbrev e9963 : Expr := (Expr.pi e9957 e9962)
private abbrev e9968 : Expr := (Expr.fvar 1 e9957)
private abbrev e10409 : Expr := (Expr.app e10408 e1637)
private abbrev e10414 : Expr := (Expr.app e10409 e4972)
private abbrev e10417 : Expr := (Expr.app e10414 e5951)
private abbrev e10415 : Expr := (Expr.app e10414 e5)
private abbrev e10416 : Expr := (Expr.lam e5948 e10415)
private abbrev e10410 : Expr := (Expr.app e10409 e7)
private abbrev e10411 : Expr := (Expr.app e10410 e5)
private abbrev e10412 : Expr := (Expr.lam e5940 e10411)
private abbrev e10413 : Expr := (Expr.lam e1 e10412)
private abbrev e1636 : Expr := (Expr.app e1635 e8)
private abbrev e1638 : Expr := (Expr.app e1636 e1637)
private abbrev e1639 : Expr := (Expr.app e1638 e7)
private abbrev e1640 : Expr := (Expr.app e1639 e5)
private abbrev e1641 : Expr := (Expr.lam e664 e1640)
private abbrev e1642 : Expr := (Expr.lam e1 e1641)
private abbrev e1643 : Expr := (Expr.lam e1 e1642)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c7 : G.1.constType 2 0 e36 0
  c26 : G.1.constType 14 1 e376 0
  c43 : G.1.constType 170 1 e575 0
  c44 : G.1.constType 15 0 e0 0
  c45 : G.1.constType 21 0 e580 0
  c48 : G.1.constType 17 0 e577 0
  c81 : G.1.constType 975 0 e1602 0

private theorem h1 (s : Reads G) : Core.Check G.1 G.2 e1 e0 :=
  baseFull (.check_const 0 0 0 [] e0 e0 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h56 (s : Reads G) : Core.Check G.1 G.2 e4964 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h59 (s : Reads G) : Core.Check G.1 G.2 e4972 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h64 (s : Reads G) : Core.Check G.1 G.2 e37 e36 :=
  baseFull (.check_const 2 0 0 [] e36 e36 rfl s.c7 (by lv) ⟨by decide, by decide⟩)

private theorem h69 (s : Reads G) : Core.Check G.1 G.2 e4974 e1 :=
  baseFull (.check_app e37 e4972 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2467 (s : Reads G) : Core.Check G.1 G.2 e576 e5950 :=
  baseFull (.check_const 170 1 0 [(Level.succ Level.zero)] e575 e5950 rfl s.c43 (by lv) ⟨by decide, by decide⟩)

private theorem h2468 (s : Reads G) : Core.Check G.1 G.2 e577 e0 :=
  baseFull (.check_const 15 0 0 [] e0 e0 rfl s.c44 (by lv) ⟨by decide, by decide⟩)

private theorem h2475 (s : Reads G) : Core.Check G.1 G.2 e578 e4145 :=
  baseFull (.check_app e576 e577 e5950 e0 e22 e0 e4145 (h2467 s) (.inl rfl) (h2468 s) (fun h => (h rfl).elim) (by exact plugCorrect [e577] rfl e22 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2477 (s : Reads G) : Core.Check G.1 G.2 e660 e580 :=
  baseFull (.check_const 21 0 0 [] e580 e580 rfl s.c45 (by lv) ⟨by decide, by decide⟩)

private theorem h2479 (s : Reads G) : Core.Check G.1 G.2 e5937 e579 :=
  baseFull (.check_app e660 e4964 e580 e1 e579 e1 e579 (h2477 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e579 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2481 (s : Reads G) : Core.Check G.1 G.2 e5946 e577 :=
  baseFull (.check_app e5937 e4972 e579 e1 e577 e1 e577 (h2479 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e577 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2483 (s : Reads G) : Core.Check G.1 G.2 e5947 e1808 :=
  baseFull (.check_app e578 e5946 e4145 e577 e1808 e577 e1808 (h2475 s) (.inl rfl) (h2481 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5946] rfl e1808 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2485 (s : Reads G) : Core.Check G.1 G.2 e636 e577 :=
  baseFull (.check_const 17 0 0 [] e577 e577 rfl s.c48 (by lv) ⟨by decide, by decide⟩)

private theorem h2487 (s : Reads G) : Core.Check G.1 G.2 e5948 e9 :=
  baseFull (.check_app e5947 e636 e1808 e577 e9 e577 e9 (h2483 s) (.inl rfl) (h2485 s) (fun h => (h rfl).elim) (by exact plugCorrect [e636] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4216 (s : Reads G) : Core.Check G.1 G.2 e750 e6631 :=
  baseFull (.check_const 14 1 0 [Level.zero] e376 e6631 rfl s.c26 (by lv) ⟨by decide, by decide⟩)

private theorem h4245 (s : Reads G) : Core.Check G.1 G.2 e5951 e5948 :=
  baseFull (.check_fvar 2 e5948 ⟨by decide, by decide⟩)

private theorem h12954 (s : Reads G) : Core.Check G.1 G.2 e9964 e577 :=
  baseFull (.check_app e5937 e4974 e579 e1 e577 e1 e577 (h2479 s) (.inl rfl) (h69 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4974] rfl e577 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12956 (s : Reads G) : Core.Check G.1 G.2 e9965 e1808 :=
  baseFull (.check_app e578 e9964 e4145 e577 e1808 e577 e1808 (h2475 s) (.inl rfl) (h12954 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9964] rfl e1808 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12957 (s : Reads G) : Core.Check G.1 G.2 e9966 e9 :=
  baseFull (.check_app e9965 e636 e1808 e577 e9 e577 e9 (h12956 s) (.inl rfl) (h2485 s) (fun h => (h rfl).elim) (by exact plugCorrect [e636] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12958 (s : Reads G) : Core.Check G.1 G.2 e9967 e9 :=
  baseFull (.check_pi e5948 e9966 e9966 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e5951] rfl e9966 0 (by decide)) (h2487 s) (.inl rfl) (h12957 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h12959 (s : Reads G) : Core.Check G.1 G.2 e9962 e9 :=
  baseFull (.check_pi e1 e9961 e9967 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4972] rfl e9961 0 (by decide)) (h1 s) (.inl rfl) (h12958 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h12960 (s : Reads G) : Core.Check G.1 G.2 e1592 e28 :=
  baseFull (.check_lam e1 e1591 e9962 e9 e9 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e1591 0 (by decide)) (h1 s) (.inl rfl) (h12959 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h13531 (s : Reads G) : Core.Red G.1 G.2 e10204 e9962 :=
  baseFull (.red_beta e1 e1591 e4964 e9962 (by exact plugCorrect [e4964] rfl e1591 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14035 (s : Reads G) : Core.Check G.1 G.2 e1634 e9 :=
  baseFull (.check_pi e1 e1591 e9962 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4964] rfl e1591 0 (by decide)) (h1 s) (.inl rfl) (h12959 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h14061 (s : Reads G) : Core.Check G.1 G.2 e1635 e10421 :=
  baseFull (.check_app e750 e1592 e6631 e28 e6630 e28 e10421 (h4216 s) (.inl rfl) (h12960 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1592] rfl e6630 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14064 (s : Reads G) : Core.Check G.1 G.2 e10408 e10422 :=
  baseFull (.check_app e1635 e4964 e10421 e1 e10420 e1 e10422 (h14061 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e10420 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14066 (s : Reads G) : Core.Check G.1 G.2 e1637 e1602 :=
  baseFull (.check_const 975 0 0 [] e1602 e1602 rfl s.c81 (by lv) ⟨by decide, by decide⟩)

private theorem h14071 (s : Reads G) : Core.DefEq G.1 G.2 e10204 e9962 true :=
  baseFull (.defeq_red e10204 e9962 e9962 true true false (h13531 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e9962 [] (Spine.spine_head e9962 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14072 (s : Reads G) : Core.DefEq G.1 G.2 e9962 e10204 true :=
  baseFull (.defeq_symm e9962 e10204 true true (h14071 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14073 (s : Reads G) : Core.DefEq G.1 G.2 e9963 e10423 true :=
  baseFull (.defeq_pi e9957 e9957 e9962 e10204 e9962 e10204 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e9968] rfl e9962 0 (by decide)) (by exact plugCorrect [e9968] rfl e10204 0 (by decide)) (fun _ => h14072 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h14074 (s : Reads G) : Core.DefEq G.1 G.2 e1602 e10419 true :=
  baseFull (.defeq_pi e1 e1 e1601 e10418 e9963 e10423 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e1601 0 (by decide)) (by exact plugCorrect [e4964] rfl e10418 0 (by decide)) (fun _ => h14073 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h14076 (s : Reads G) : Core.Check G.1 G.2 e10409 e10204 :=
  baseFull (.check_app e10408 e1637 e10422 e10419 e10204 e1602 e10204 (h14064 s) (.inl rfl) (h14066 s) (fun _ => h14074 s) (by exact plugCorrect [e1637] rfl e10204 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14077 (s : Reads G) : Core.Check G.1 G.2 e10414 e9967 :=
  baseFull (.check_app e10409 e4972 e10204 e1 e9961 e1 e9967 (h14076 s) (.inr (h13531 s)) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e9961 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14078 (s : Reads G) : Core.Check G.1 G.2 e10417 e9966 :=
  baseFull (.check_app e10414 e5951 e9967 e5948 e9966 e5948 e9966 (h14077 s) (.inl rfl) (h4245 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5951] rfl e9966 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14080 (s : Reads G) : Core.Check G.1 G.2 e10416 e9967 :=
  baseFull (.check_lam e5948 e10415 e10417 e9966 e9966 e9 2 Level.zero (by decide) (by exact plugCorrect [e5951] rfl e10415 0 (by decide)) (h2487 s) (.inl rfl) (h14078 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h14088 (s : Reads G) : Core.Check G.1 G.2 e10413 e9962 :=
  baseFull (.check_lam e1 e10412 e10416 e9967 e9961 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e10412 0 (by decide)) (h1 s) (.inl rfl) (h14080 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h14095 (s : Reads G) : Core.Check G.1 G.2 e1643 e1634 :=
  baseFull (.check_lam e1 e1642 e10413 e9962 e1591 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e1642 0 (by decide)) (h1 s) (.inl rfl) (h14088 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e1634
def declValue : Expr := e1643
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "ble_succ_eq_true"),0,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h14035 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h14095 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 15 => (ConLeche.Name.str .anonymous "Bool")
  | 17 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Bool") "true")
  | 170 => (ConLeche.Name.str .anonymous "Eq")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 21 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "ble")
  | 975 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "ble_succ_eq_true") "_f")
  | 14 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "brecOn")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .thmDecl cv v => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 974).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 974)) := by decide

end VLean.TermAdmission.NatProofNatBle_succ_eq_true

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofNatBle_eq_true_of_le
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open CoreSoundness
variable {G : Context}

local syntax "lv" : tactic
local macro_rules | `(tactic| lv) => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | exact .lget_last [_] _ _ rfl
  | exact .lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl)
  | exact .lget_last [_,_] _ _ rfl
  | exact .lget_prev [_,_] _ _ 0 (by decide) (.lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl))
  | exact .lget_prev [_,_] _ _ 1 (by decide) (.lget_last [_] _ _ rfl)
  | exact .lmax_same _
  | exact .lmax_zero_r _
  | exact .linstls_skip _ _ rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_proj <;> try rfl
  | apply LInstS.linsts_let <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstLS.linstls_param
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_max <;> first | rfl | decide | skip
  | apply LInstS.linsts_const <;> try rfl
  | refine LInstAS.linstas_snoc [_,_] [_,_] _ _ _ ?_ ?_
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | exact .linstas_nil _
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_)

local macro "exactAbs" : tactic => `(tactic|
  exact bindCorrect _ _ _ _ (by simp [agrees, Expr.fvb]))

private theorem relax {a b : Expr} (h : Core.DefEq G.1 G.2 a b true)
    (la : a.lbr = 0) (lb : b.lbr = 0) : Core.DefEq G.1 G.2 a b false :=
  baseFull (.defeq_symm a b true false (baseFull (.defeq_symm b a true true h ⟨lb,la,.inr rfl⟩))
    ⟨la,lb,.inl rfl⟩)


private abbrev e0 : Expr := (Expr.sort (Level.succ Level.zero))
private abbrev e2 : Expr := (Expr.sort (Level.succ (Level.param 0)))
private abbrev e4 : Expr := (Expr.const 71 [(Level.param 0)])
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e6 : Expr := (Expr.app e4 e5)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e10 : Expr := (Expr.pi e8 e9)
private abbrev e11 : Expr := (Expr.pi e7 e10)
private abbrev e12 : Expr := (Expr.pi e6 e11)
private abbrev e13 : Expr := (Expr.pi e2 e12)
private abbrev e19 : Expr := (Expr.const 71 [Level.zero])
private abbrev e1 : Expr := (Expr.const 0 [])
private abbrev e20 : Expr := (Expr.app e19 e1)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e30 : Expr := (Expr.const 65 [])
private abbrev e56 : Expr := (Expr.app e30 e7)
private abbrev e57 : Expr := (Expr.app e56 e5)
private abbrev e58 : Expr := (Expr.pi e57 e9)
private abbrev e59 : Expr := (Expr.pi e1 e58)
private abbrev e60 : Expr := (Expr.app e30 e8)
private abbrev e61 : Expr := (Expr.app e60 e5)
private abbrev e50 : Expr := (Expr.bvar 4)
private abbrev e62 : Expr := (Expr.app e30 e50)
private abbrev e63 : Expr := (Expr.app e62 e5)
private abbrev e68 : Expr := (Expr.const 959 [])
private abbrev e69 : Expr := (Expr.bvar 5)
private abbrev e70 : Expr := (Expr.app e68 e69)
private abbrev e71 : Expr := (Expr.app e70 e50)
private abbrev e72 : Expr := (Expr.app e71 e7)
private abbrev e73 : Expr := (Expr.app e72 e5)
private abbrev e74 : Expr := (Expr.app e69 e8)
private abbrev e75 : Expr := (Expr.app e74 e7)
private abbrev e76 : Expr := (Expr.pi e73 e75)
private abbrev e77 : Expr := (Expr.pi e63 e76)
private abbrev e78 : Expr := (Expr.pi e1 e77)
private abbrev e45 : Expr := (Expr.bvar 3)
private abbrev e79 : Expr := (Expr.app e45 e8)
private abbrev e80 : Expr := (Expr.app e79 e7)
private abbrev e81 : Expr := (Expr.pi e78 e80)
private abbrev e82 : Expr := (Expr.pi e61 e81)
private abbrev e83 : Expr := (Expr.pi e1 e82)
private abbrev e84 : Expr := (Expr.pi e59 e83)
private abbrev e85 : Expr := (Expr.pi e1 e84)
private abbrev e64 : Expr := (Expr.pi e61 e9)
private abbrev e65 : Expr := (Expr.pi e1 e64)
private abbrev e66 : Expr := (Expr.pi e59 e65)
private abbrev e67 : Expr := (Expr.pi e1 e66)
private abbrev e256 : Expr := (Expr.sort (Level.param 0))
private abbrev e21 : Expr := (Expr.pi e7 e9)
private abbrev e22 : Expr := (Expr.pi e5 e21)
private abbrev e575 : Expr := (Expr.pi e256 e22)
private abbrev e577 : Expr := (Expr.const 15 [])
private abbrev e579 : Expr := (Expr.pi e1 e577)
private abbrev e580 : Expr := (Expr.pi e1 e579)
private abbrev e17 : Expr := (Expr.const 74 [Level.zero])
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e32 : Expr := (Expr.const 75 [])
private abbrev e33 : Expr := (Expr.app e18 e32)
private abbrev e34 : Expr := (Expr.app e33 e7)
private abbrev e35 : Expr := (Expr.app e34 e5)
private abbrev e107 : Expr := (Expr.pi e35 e9)
private abbrev e108 : Expr := (Expr.pi e1 e107)
private abbrev e109 : Expr := (Expr.app e33 e8)
private abbrev e110 : Expr := (Expr.app e109 e5)
private abbrev e111 : Expr := (Expr.app e68 e45)
private abbrev e88 : Expr := (Expr.app e33 e50)
private abbrev e89 : Expr := (Expr.app e88 e5)
private abbrev e100 : Expr := (Expr.app e50 e7)
private abbrev e101 : Expr := (Expr.app e100 e5)
private abbrev e112 : Expr := (Expr.lam e89 e101)
private abbrev e113 : Expr := (Expr.lam e1 e112)
private abbrev e114 : Expr := (Expr.app e111 e113)
private abbrev e115 : Expr := (Expr.app e114 e7)
private abbrev e116 : Expr := (Expr.app e115 e5)
private abbrev e117 : Expr := (Expr.pi e116 e9)
private abbrev e118 : Expr := (Expr.pi e110 e117)
private abbrev e119 : Expr := (Expr.pi e1 e118)
private abbrev e46 : Expr := (Expr.app e33 e45)
private abbrev e47 : Expr := (Expr.app e46 e5)
private abbrev e120 : Expr := (Expr.app e68 e50)
private abbrev e121 : Expr := (Expr.app e33 e69)
private abbrev e122 : Expr := (Expr.app e121 e5)
private abbrev e123 : Expr := (Expr.app e69 e7)
private abbrev e124 : Expr := (Expr.app e123 e5)
private abbrev e125 : Expr := (Expr.lam e122 e124)
private abbrev e126 : Expr := (Expr.lam e1 e125)
private abbrev e127 : Expr := (Expr.app e120 e126)
private abbrev e128 : Expr := (Expr.app e127 e7)
private abbrev e129 : Expr := (Expr.app e128 e5)
private abbrev e130 : Expr := (Expr.const 22 [])
private abbrev e97 : Expr := (Expr.bvar 6)
private abbrev e131 : Expr := (Expr.app e50 e97)
private abbrev e135 : Expr := (Expr.const 66 [])
private abbrev e136 : Expr := (Expr.app e135 e97)
private abbrev e137 : Expr := (Expr.app e131 e136)
private abbrev e145 : Expr := (Expr.const 960 [])
private abbrev e146 : Expr := (Expr.app e145 e97)
private abbrev e147 : Expr := (Expr.bvar 7)
private abbrev e148 : Expr := (Expr.app e33 e147)
private abbrev e149 : Expr := (Expr.app e148 e5)
private abbrev e150 : Expr := (Expr.app e147 e7)
private abbrev e151 : Expr := (Expr.app e150 e5)
private abbrev e152 : Expr := (Expr.lam e149 e151)
private abbrev e153 : Expr := (Expr.lam e1 e152)
private abbrev e154 : Expr := (Expr.app e146 e153)
private abbrev e155 : Expr := (Expr.app e137 e154)
private abbrev e156 : Expr := (Expr.pi e130 e155)
private abbrev e157 : Expr := (Expr.app e30 e147)
private abbrev e158 : Expr := (Expr.app e157 e5)
private abbrev e159 : Expr := (Expr.bvar 8)
private abbrev e160 : Expr := (Expr.app e68 e159)
private abbrev e161 : Expr := (Expr.bvar 9)
private abbrev e162 : Expr := (Expr.app e33 e161)
private abbrev e163 : Expr := (Expr.app e162 e5)
private abbrev e164 : Expr := (Expr.app e161 e7)
private abbrev e165 : Expr := (Expr.app e164 e5)
private abbrev e166 : Expr := (Expr.lam e163 e165)
private abbrev e167 : Expr := (Expr.lam e1 e166)
private abbrev e168 : Expr := (Expr.app e160 e167)
private abbrev e169 : Expr := (Expr.app e168 e7)
private abbrev e170 : Expr := (Expr.app e169 e5)
private abbrev e171 : Expr := (Expr.app e159 e8)
private abbrev e172 : Expr := (Expr.app e171 e7)
private abbrev e37 : Expr := (Expr.const 2 [])
private abbrev e173 : Expr := (Expr.app e37 e45)
private abbrev e174 : Expr := (Expr.app e159 e173)
private abbrev e179 : Expr := (Expr.const 67 [])
private abbrev e180 : Expr := (Expr.bvar 10)
private abbrev e181 : Expr := (Expr.app e179 e180)
private abbrev e182 : Expr := (Expr.app e181 e45)
private abbrev e183 : Expr := (Expr.app e182 e8)
private abbrev e184 : Expr := (Expr.app e174 e183)
private abbrev e199 : Expr := (Expr.const 961 [])
private abbrev e200 : Expr := (Expr.app e199 e180)
private abbrev e201 : Expr := (Expr.bvar 11)
private abbrev e202 : Expr := (Expr.app e33 e201)
private abbrev e203 : Expr := (Expr.app e202 e5)
private abbrev e204 : Expr := (Expr.app e201 e7)
private abbrev e205 : Expr := (Expr.app e204 e5)
private abbrev e206 : Expr := (Expr.lam e203 e205)
private abbrev e207 : Expr := (Expr.lam e1 e206)
private abbrev e208 : Expr := (Expr.app e200 e207)
private abbrev e209 : Expr := (Expr.app e208 e45)
private abbrev e210 : Expr := (Expr.app e209 e8)
private abbrev e211 : Expr := (Expr.app e210 e7)
private abbrev e212 : Expr := (Expr.app e211 e5)
private abbrev e213 : Expr := (Expr.app e184 e212)
private abbrev e214 : Expr := (Expr.pi e172 e213)
private abbrev e215 : Expr := (Expr.pi e170 e214)
private abbrev e216 : Expr := (Expr.pi e158 e215)
private abbrev e217 : Expr := (Expr.pi e1 e216)
private abbrev e218 : Expr := (Expr.app e69 e50)
private abbrev e219 : Expr := (Expr.app e218 e45)
private abbrev e220 : Expr := (Expr.app e219 e8)
private abbrev e221 : Expr := (Expr.pi e217 e220)
private abbrev e222 : Expr := (Expr.pi e156 e221)
private abbrev e223 : Expr := (Expr.pi e129 e222)
private abbrev e224 : Expr := (Expr.pi e47 e223)
private abbrev e225 : Expr := (Expr.pi e1 e224)
private abbrev e226 : Expr := (Expr.pi e119 e225)
private abbrev e227 : Expr := (Expr.pi e108 e226)
private abbrev e228 : Expr := (Expr.pi e1 e227)
private abbrev e576 : Expr := (Expr.const 170 [(Level.succ Level.zero)])
private abbrev e578 : Expr := (Expr.app e576 e577)
private abbrev e660 : Expr := (Expr.const 21 [])
private abbrev e1296 : Expr := (Expr.app e660 e5)
private abbrev e1297 : Expr := (Expr.app e1296 e5)
private abbrev e1298 : Expr := (Expr.app e578 e1297)
private abbrev e636 : Expr := (Expr.const 17 [])
private abbrev e1299 : Expr := (Expr.app e1298 e636)
private abbrev e1327 : Expr := (Expr.pi e1 e1299)
private abbrev e661 : Expr := (Expr.app e660 e7)
private abbrev e662 : Expr := (Expr.app e661 e5)
private abbrev e663 : Expr := (Expr.app e578 e662)
private abbrev e664 : Expr := (Expr.app e663 e636)
private abbrev e671 : Expr := (Expr.app e660 e8)
private abbrev e40 : Expr := (Expr.app e37 e7)
private abbrev e1587 : Expr := (Expr.app e671 e40)
private abbrev e1588 : Expr := (Expr.app e578 e1587)
private abbrev e1589 : Expr := (Expr.app e1588 e636)
private abbrev e1590 : Expr := (Expr.pi e664 e1589)
private abbrev e1591 : Expr := (Expr.pi e1 e1590)
private abbrev e1634 : Expr := (Expr.pi e1 e1591)
private abbrev e14 : Expr := (Expr.proj 71 0 e5)
private abbrev e15 : Expr := (Expr.lam e6 e14)
private abbrev e16 : Expr := (Expr.lam e2 e15)
private abbrev e26 : Expr := (Expr.const 72 [Level.zero])
private abbrev e27 : Expr := (Expr.app e26 e1)
private abbrev e31 : Expr := (Expr.app e27 e30)
private abbrev e4977 : Expr := (Expr.app e19 e5)
private abbrev e4978 : Expr := (Expr.pi e4977 e11)
private abbrev e4979 : Expr := (Expr.pi e0 e4978)
private abbrev e4980 : Expr := (Expr.pi e20 e29)
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e4965 : Expr := (Expr.app e33 e4964)
private abbrev e4972 : Expr := (Expr.fvar 1 e1)
private abbrev e4973 : Expr := (Expr.app e4965 e4972)
private abbrev e5041 : Expr := (Expr.pi e4973 e9)
private abbrev e4981 : Expr := (Expr.fvar 2 e4973)
private abbrev e4966 : Expr := (Expr.app e4965 e5)
private abbrev e4982 : Expr := (Expr.pi e4966 e9)
private abbrev e4983 : Expr := (Expr.pi e1 e4982)
private abbrev e86 : Expr := (Expr.const 962 [])
private abbrev e5016 : Expr := (Expr.app e30 e4964)
private abbrev e5017 : Expr := (Expr.app e5016 e5)
private abbrev e5073 : Expr := (Expr.pi e5017 e9)
private abbrev e5074 : Expr := (Expr.pi e1 e5073)
private abbrev e4992 : Expr := (Expr.app e68 e4964)
private abbrev e5075 : Expr := (Expr.app e4992 e50)
private abbrev e5076 : Expr := (Expr.app e5075 e7)
private abbrev e5077 : Expr := (Expr.app e5076 e5)
private abbrev e5078 : Expr := (Expr.pi e5077 e75)
private abbrev e5079 : Expr := (Expr.pi e5017 e5078)
private abbrev e5080 : Expr := (Expr.pi e1 e5079)
private abbrev e5081 : Expr := (Expr.pi e5080 e80)
private abbrev e5082 : Expr := (Expr.pi e5017 e5081)
private abbrev e5083 : Expr := (Expr.pi e1 e5082)
private abbrev e5084 : Expr := (Expr.pi e5074 e5083)
private abbrev e4986 : Expr := (Expr.app e86 e4964)
private abbrev e5091 : Expr := (Expr.lam e4977 e14)
private abbrev e5092 : Expr := (Expr.lam e0 e5091)
private abbrev e5093 : Expr := (Expr.app e5092 e1)
private abbrev e5094 : Expr := (Expr.app e5093 e32)
private abbrev e5095 : Expr := (Expr.app e5094 e4964)
private abbrev e5096 : Expr := (Expr.app e5095 e4972)
private abbrev e5097 : Expr := (Expr.lam e20 e14)
private abbrev e5098 : Expr := (Expr.app e5097 e32)
private abbrev e5099 : Expr := (Expr.proj 71 0 e32)
private abbrev e5100 : Expr := (Expr.app e5099 e4964)
private abbrev e5101 : Expr := (Expr.app e5100 e4972)
private abbrev e5089 : Expr := (Expr.app e5016 e4972)
private abbrev e5090 : Expr := (Expr.pi e5089 e9)
private abbrev e5131 : Expr := (Expr.pi e5074 e5074)
private abbrev e5268 : Expr := (Expr.fvar 2 e5089)
private abbrev e5950 : Expr := (Expr.pi e0 e22)
private abbrev e1808 : Expr := (Expr.pi e577 e9)
private abbrev e4145 : Expr := (Expr.pi e577 e1808)
private abbrev e5937 : Expr := (Expr.app e660 e4964)
private abbrev e5946 : Expr := (Expr.app e5937 e4972)
private abbrev e5947 : Expr := (Expr.app e578 e5946)
private abbrev e5948 : Expr := (Expr.app e5947 e636)
private abbrev e10429 : Expr := (Expr.pi e4973 e5948)
private abbrev e10424 : Expr := (Expr.app e5937 e7)
private abbrev e10425 : Expr := (Expr.app e578 e10424)
private abbrev e10426 : Expr := (Expr.app e10425 e636)
private abbrev e10427 : Expr := (Expr.pi e4966 e10426)
private abbrev e10428 : Expr := (Expr.pi e1 e10427)
private abbrev e1644 : Expr := (Expr.app e671 e7)
private abbrev e1645 : Expr := (Expr.app e578 e1644)
private abbrev e1646 : Expr := (Expr.app e1645 e636)
private abbrev e1647 : Expr := (Expr.pi e35 e1646)
private abbrev e1648 : Expr := (Expr.pi e1 e1647)
private abbrev e1649 : Expr := (Expr.pi e1 e1648)
private abbrev e10467 : Expr := (Expr.lam e4973 e5948)
private abbrev e10430 : Expr := (Expr.lam e4966 e10426)
private abbrev e10431 : Expr := (Expr.lam e1 e10430)
private abbrev e10498 : Expr := (Expr.app e10431 e4972)
private abbrev e10501 : Expr := (Expr.app e10498 e4981)
private abbrev e10499 : Expr := (Expr.app e10498 e5)
private abbrev e10500 : Expr := (Expr.lam e4973 e10499)
private abbrev e10468 : Expr := (Expr.app e10431 e7)
private abbrev e10469 : Expr := (Expr.app e10468 e5)
private abbrev e10470 : Expr := (Expr.lam e4966 e10469)
private abbrev e10471 : Expr := (Expr.lam e1 e10470)
private abbrev e10475 : Expr := (Expr.app e4992 e10471)
private abbrev e10476 : Expr := (Expr.app e10475 e7)
private abbrev e10477 : Expr := (Expr.app e10476 e5)
private abbrev e10502 : Expr := (Expr.app e10471 e8)
private abbrev e10503 : Expr := (Expr.app e10502 e7)
private abbrev e10504 : Expr := (Expr.pi e10477 e10503)
private abbrev e10505 : Expr := (Expr.pi e5017 e10504)
private abbrev e10506 : Expr := (Expr.pi e1 e10505)
private abbrev e10507 : Expr := (Expr.pi e10506 e10503)
private abbrev e10508 : Expr := (Expr.pi e5017 e10507)
private abbrev e10509 : Expr := (Expr.pi e1 e10508)
private abbrev e10472 : Expr := (Expr.app e4986 e10471)
private abbrev e10510 : Expr := (Expr.app e10471 e4972)
private abbrev e10511 : Expr := (Expr.app e10510 e7)
private abbrev e10512 : Expr := (Expr.pi e10506 e10511)
private abbrev e10513 : Expr := (Expr.pi e5089 e10512)
private abbrev e10473 : Expr := (Expr.app e10472 e4972)
private abbrev e10514 : Expr := (Expr.app e10510 e4981)
private abbrev e10515 : Expr := (Expr.pi e10506 e10514)
private abbrev e10474 : Expr := (Expr.app e10473 e4981)
private abbrev e10516 : Expr := (Expr.app e10475 e4972)
private abbrev e10525 : Expr := (Expr.app e10516 e4981)
private abbrev e1656 : Expr := (Expr.const 977 [])
private abbrev e4993 : Expr := (Expr.lam e4966 e101)
private abbrev e4994 : Expr := (Expr.lam e1 e4993)
private abbrev e4995 : Expr := (Expr.app e4992 e4994)
private abbrev e4996 : Expr := (Expr.app e4995 e7)
private abbrev e4997 : Expr := (Expr.app e4996 e5)
private abbrev e5136 : Expr := (Expr.pi e4997 e9)
private abbrev e5137 : Expr := (Expr.pi e4966 e5136)
private abbrev e5138 : Expr := (Expr.pi e1 e5137)
private abbrev e5139 : Expr := (Expr.lam e4966 e124)
private abbrev e5140 : Expr := (Expr.lam e1 e5139)
private abbrev e5141 : Expr := (Expr.app e4992 e5140)
private abbrev e5142 : Expr := (Expr.app e5141 e7)
private abbrev e5143 : Expr := (Expr.app e5142 e5)
private abbrev e5144 : Expr := (Expr.app e50 e4964)
private abbrev e5145 : Expr := (Expr.app e135 e4964)
private abbrev e5146 : Expr := (Expr.app e5144 e5145)
private abbrev e5147 : Expr := (Expr.app e145 e4964)
private abbrev e5000 : Expr := (Expr.lam e4966 e151)
private abbrev e5001 : Expr := (Expr.lam e1 e5000)
private abbrev e5148 : Expr := (Expr.app e5147 e5001)
private abbrev e5149 : Expr := (Expr.app e5146 e5148)
private abbrev e5150 : Expr := (Expr.pi e130 e5149)
private abbrev e5151 : Expr := (Expr.lam e4966 e165)
private abbrev e5152 : Expr := (Expr.lam e1 e5151)
private abbrev e5153 : Expr := (Expr.app e4992 e5152)
private abbrev e5154 : Expr := (Expr.app e5153 e7)
private abbrev e5155 : Expr := (Expr.app e5154 e5)
private abbrev e5156 : Expr := (Expr.app e179 e4964)
private abbrev e5157 : Expr := (Expr.app e5156 e45)
private abbrev e5158 : Expr := (Expr.app e5157 e8)
private abbrev e5159 : Expr := (Expr.app e174 e5158)
private abbrev e5160 : Expr := (Expr.app e199 e4964)
private abbrev e5161 : Expr := (Expr.lam e4966 e205)
private abbrev e5162 : Expr := (Expr.lam e1 e5161)
private abbrev e5163 : Expr := (Expr.app e5160 e5162)
private abbrev e5164 : Expr := (Expr.app e5163 e45)
private abbrev e5165 : Expr := (Expr.app e5164 e8)
private abbrev e5166 : Expr := (Expr.app e5165 e7)
private abbrev e5167 : Expr := (Expr.app e5166 e5)
private abbrev e5168 : Expr := (Expr.app e5159 e5167)
private abbrev e5169 : Expr := (Expr.pi e172 e5168)
private abbrev e5170 : Expr := (Expr.pi e5155 e5169)
private abbrev e5171 : Expr := (Expr.pi e5017 e5170)
private abbrev e5172 : Expr := (Expr.pi e1 e5171)
private abbrev e5173 : Expr := (Expr.pi e5172 e220)
private abbrev e5174 : Expr := (Expr.pi e5150 e5173)
private abbrev e5175 : Expr := (Expr.pi e5143 e5174)
private abbrev e5176 : Expr := (Expr.pi e4966 e5175)
private abbrev e5177 : Expr := (Expr.pi e1 e5176)
private abbrev e5178 : Expr := (Expr.pi e5138 e5177)
private abbrev e5179 : Expr := (Expr.pi e4983 e5178)
private abbrev e10432 : Expr := (Expr.app e1656 e4964)
private abbrev e10535 : Expr := (Expr.pi e10477 e9)
private abbrev e10536 : Expr := (Expr.pi e4966 e10535)
private abbrev e10537 : Expr := (Expr.pi e1 e10536)
private abbrev e10538 : Expr := (Expr.app e5147 e10471)
private abbrev e10539 : Expr := (Expr.app e5146 e10538)
private abbrev e10540 : Expr := (Expr.pi e130 e10539)
private abbrev e10487 : Expr := (Expr.app e10431 e8)
private abbrev e10488 : Expr := (Expr.app e10487 e7)
private abbrev e10541 : Expr := (Expr.app e5160 e10471)
private abbrev e10542 : Expr := (Expr.app e10541 e45)
private abbrev e10543 : Expr := (Expr.app e10542 e8)
private abbrev e10544 : Expr := (Expr.app e10543 e7)
private abbrev e10545 : Expr := (Expr.app e10544 e5)
private abbrev e10546 : Expr := (Expr.app e5159 e10545)
private abbrev e10547 : Expr := (Expr.pi e10488 e10546)
private abbrev e10548 : Expr := (Expr.pi e10477 e10547)
private abbrev e10549 : Expr := (Expr.pi e5017 e10548)
private abbrev e10550 : Expr := (Expr.pi e1 e10549)
private abbrev e10551 : Expr := (Expr.pi e10550 e220)
private abbrev e10552 : Expr := (Expr.pi e10540 e10551)
private abbrev e10553 : Expr := (Expr.pi e10477 e10552)
private abbrev e10554 : Expr := (Expr.pi e4966 e10553)
private abbrev e10555 : Expr := (Expr.pi e1 e10554)
private abbrev e10556 : Expr := (Expr.pi e10537 e10555)
private abbrev e10478 : Expr := (Expr.app e10432 e10431)
private abbrev e10560 : Expr := (Expr.pi e10525 e9)
private abbrev e10559 : Expr := (Expr.lam e10525 e5948)
private abbrev e10531 : Expr := (Expr.fvar 3 e10525)
private abbrev e10517 : Expr := (Expr.app e10516 e5)
private abbrev e10561 : Expr := (Expr.pi e10517 e9)
private abbrev e10562 : Expr := (Expr.pi e4973 e10561)
private abbrev e10557 : Expr := (Expr.lam e10517 e5948)
private abbrev e10558 : Expr := (Expr.lam e4973 e10557)
private abbrev e10434 : Expr := (Expr.app e5937 e8)
private abbrev e10435 : Expr := (Expr.app e578 e10434)
private abbrev e10436 : Expr := (Expr.app e10435 e636)
private abbrev e10479 : Expr := (Expr.lam e10477 e10436)
private abbrev e10480 : Expr := (Expr.lam e4966 e10479)
private abbrev e10481 : Expr := (Expr.lam e1 e10480)
private abbrev e10563 : Expr := (Expr.app e10481 e4964)
private abbrev e10564 : Expr := (Expr.app e10563 e5145)
private abbrev e10565 : Expr := (Expr.app e10564 e10538)
private abbrev e10566 : Expr := (Expr.pi e130 e10565)
private abbrev e10567 : Expr := (Expr.app e10481 e173)
private abbrev e10568 : Expr := (Expr.app e10567 e5158)
private abbrev e10569 : Expr := (Expr.app e10568 e10545)
private abbrev e10570 : Expr := (Expr.pi e10488 e10569)
private abbrev e10571 : Expr := (Expr.pi e10477 e10570)
private abbrev e10572 : Expr := (Expr.pi e5017 e10571)
private abbrev e10573 : Expr := (Expr.pi e1 e10572)
private abbrev e10574 : Expr := (Expr.app e10481 e50)
private abbrev e10575 : Expr := (Expr.app e10574 e45)
private abbrev e10576 : Expr := (Expr.app e10575 e8)
private abbrev e10577 : Expr := (Expr.pi e10573 e10576)
private abbrev e10578 : Expr := (Expr.pi e10566 e10577)
private abbrev e10579 : Expr := (Expr.pi e10477 e10578)
private abbrev e10580 : Expr := (Expr.pi e4966 e10579)
private abbrev e10581 : Expr := (Expr.pi e1 e10580)
private abbrev e10482 : Expr := (Expr.app e10478 e10481)
private abbrev e10582 : Expr := (Expr.app e10481 e4972)
private abbrev e10583 : Expr := (Expr.app e10582 e45)
private abbrev e10584 : Expr := (Expr.app e10583 e8)
private abbrev e10585 : Expr := (Expr.pi e10573 e10584)
private abbrev e10586 : Expr := (Expr.pi e10566 e10585)
private abbrev e10587 : Expr := (Expr.pi e10517 e10586)
private abbrev e10588 : Expr := (Expr.pi e4973 e10587)
private abbrev e10518 : Expr := (Expr.app e10482 e4972)
private abbrev e10589 : Expr := (Expr.app e10582 e4981)
private abbrev e10590 : Expr := (Expr.app e10589 e8)
private abbrev e10591 : Expr := (Expr.pi e10573 e10590)
private abbrev e10592 : Expr := (Expr.pi e10566 e10591)
private abbrev e10593 : Expr := (Expr.pi e10525 e10592)
private abbrev e10526 : Expr := (Expr.app e10518 e4981)
private abbrev e10594 : Expr := (Expr.app e10589 e10531)
private abbrev e10595 : Expr := (Expr.pi e10573 e10594)
private abbrev e10596 : Expr := (Expr.pi e10566 e10595)
private abbrev e10532 : Expr := (Expr.app e10526 e10531)
private abbrev e1670 : Expr := (Expr.const 971 [])
private abbrev e8902 : Expr := (Expr.app e5937 e4964)
private abbrev e8903 : Expr := (Expr.app e578 e8902)
private abbrev e8904 : Expr := (Expr.app e8903 e636)
private abbrev e10444 : Expr := (Expr.app e1670 e4964)
private abbrev e10597 : Expr := (Expr.pi e130 e8904)
private abbrev e10445 : Expr := (Expr.lam e130 e10444)
private abbrev e5242 : Expr := (Expr.fvar 1 e130)
private abbrev e5246 : Expr := (Expr.app e4965 e4964)
private abbrev e10598 : Expr := (Expr.app e10475 e4964)
private abbrev e10599 : Expr := (Expr.app e10598 e5)
private abbrev e10600 : Expr := (Expr.lam e10599 e8904)
private abbrev e10601 : Expr := (Expr.lam e5246 e10600)
private abbrev e10602 : Expr := (Expr.app e10601 e5145)
private abbrev e10603 : Expr := (Expr.app e10598 e5145)
private abbrev e10604 : Expr := (Expr.lam e10603 e8904)
private abbrev e10605 : Expr := (Expr.app e10604 e10538)
private abbrev e10533 : Expr := (Expr.app e10532 e10445)
private abbrev e10612 : Expr := (Expr.app e10516 e5268)
private abbrev e10613 : Expr := (Expr.app e10498 e5268)
private abbrev e1674 : Expr := (Expr.const 974 [])
private abbrev e5938 : Expr := (Expr.app e5937 e5)
private abbrev e5939 : Expr := (Expr.app e578 e5938)
private abbrev e5940 : Expr := (Expr.app e5939 e636)
private abbrev e9958 : Expr := (Expr.app e5937 e40)
private abbrev e9959 : Expr := (Expr.app e578 e9958)
private abbrev e9960 : Expr := (Expr.app e9959 e636)
private abbrev e9961 : Expr := (Expr.pi e5940 e9960)
private abbrev e9962 : Expr := (Expr.pi e1 e9961)
private abbrev e10447 : Expr := (Expr.app e1674 e4964)
private abbrev e4974 : Expr := (Expr.app e37 e4972)
private abbrev e9964 : Expr := (Expr.app e5937 e4974)
private abbrev e9965 : Expr := (Expr.app e578 e9964)
private abbrev e9966 : Expr := (Expr.app e9965 e636)
private abbrev e9967 : Expr := (Expr.pi e5948 e9966)
private abbrev e10607 : Expr := (Expr.app e10447 e4972)
private abbrev e10617 : Expr := (Expr.fvar 3 e10613)
private abbrev e10619 : Expr := (Expr.app e10467 e5268)
private abbrev e10618 : Expr := (Expr.app e10607 e10617)
private abbrev e10620 : Expr := (Expr.pi e10613 e9966)
private abbrev e10608 : Expr := (Expr.app e10607 e5)
private abbrev e10614 : Expr := (Expr.lam e10613 e10608)
private abbrev e10621 : Expr := (Expr.pi e10612 e10620)
private abbrev e10615 : Expr := (Expr.lam e10612 e10614)
private abbrev e10616 : Expr := (Expr.fvar 3 e10612)
private abbrev e10606 : Expr := (Expr.app e10498 e7)
private abbrev e10622 : Expr := (Expr.pi e10606 e9966)
private abbrev e10623 : Expr := (Expr.pi e10517 e10622)
private abbrev e10624 : Expr := (Expr.pi e5089 e10623)
private abbrev e10609 : Expr := (Expr.lam e10606 e10608)
private abbrev e10610 : Expr := (Expr.lam e10517 e10609)
private abbrev e10611 : Expr := (Expr.lam e5089 e10610)
private abbrev e10625 : Expr := (Expr.app e5937 e173)
private abbrev e10626 : Expr := (Expr.app e578 e10625)
private abbrev e10627 : Expr := (Expr.app e10626 e636)
private abbrev e10628 : Expr := (Expr.pi e10488 e10627)
private abbrev e10629 : Expr := (Expr.pi e10477 e10628)
private abbrev e10630 : Expr := (Expr.pi e5017 e10629)
private abbrev e10631 : Expr := (Expr.pi e1 e10630)
private abbrev e10448 : Expr := (Expr.app e10447 e45)
private abbrev e10449 : Expr := (Expr.app e10448 e5)
private abbrev e10489 : Expr := (Expr.lam e10488 e10449)
private abbrev e10490 : Expr := (Expr.lam e10477 e10489)
private abbrev e10491 : Expr := (Expr.lam e5017 e10490)
private abbrev e10492 : Expr := (Expr.lam e1 e10491)
private abbrev e5884 : Expr := (Expr.app e4965 e4974)
private abbrev e10656 : Expr := (Expr.app e10475 e4974)
private abbrev e10657 : Expr := (Expr.app e10656 e5)
private abbrev e10658 : Expr := (Expr.lam e10657 e9966)
private abbrev e10659 : Expr := (Expr.lam e5884 e10658)
private abbrev e10632 : Expr := (Expr.app e10481 e4974)
private abbrev e5858 : Expr := (Expr.app e5156 e4972)
private abbrev e5869 : Expr := (Expr.app e5858 e5268)
private abbrev e10660 : Expr := (Expr.app e10659 e5869)
private abbrev e10642 : Expr := (Expr.app e10632 e5869)
private abbrev e10661 : Expr := (Expr.app e10656 e5869)
private abbrev e10662 : Expr := (Expr.lam e10661 e9966)
private abbrev e10634 : Expr := (Expr.app e10541 e4972)
private abbrev e10643 : Expr := (Expr.app e10634 e5268)
private abbrev e10649 : Expr := (Expr.app e10643 e10616)
private abbrev e10653 : Expr := (Expr.fvar 4 e10613)
private abbrev e10654 : Expr := (Expr.app e10649 e10653)
private abbrev e10663 : Expr := (Expr.app e10662 e10654)
private abbrev e10655 : Expr := (Expr.app e10642 e10654)
private abbrev e10650 : Expr := (Expr.app e10649 e5)
private abbrev e10651 : Expr := (Expr.app e10642 e10650)
private abbrev e10652 : Expr := (Expr.pi e10613 e10651)
private abbrev e10644 : Expr := (Expr.app e10643 e7)
private abbrev e10645 : Expr := (Expr.app e10644 e5)
private abbrev e10646 : Expr := (Expr.app e10642 e10645)
private abbrev e10647 : Expr := (Expr.pi e10613 e10646)
private abbrev e10648 : Expr := (Expr.pi e10612 e10647)
private abbrev e5859 : Expr := (Expr.app e5858 e8)
private abbrev e10633 : Expr := (Expr.app e10632 e5859)
private abbrev e10635 : Expr := (Expr.app e10634 e8)
private abbrev e10636 : Expr := (Expr.app e10635 e7)
private abbrev e10637 : Expr := (Expr.app e10636 e5)
private abbrev e10638 : Expr := (Expr.app e10633 e10637)
private abbrev e10639 : Expr := (Expr.pi e10606 e10638)
private abbrev e10640 : Expr := (Expr.pi e10517 e10639)
private abbrev e10641 : Expr := (Expr.pi e5089 e10640)
private abbrev e10534 : Expr := (Expr.app e10533 e10492)
private abbrev e10664 : Expr := (Expr.app e10589 e5)
private abbrev e10665 : Expr := (Expr.pi e10525 e10664)
private abbrev e10527 : Expr := (Expr.app e10526 e5)
private abbrev e10528 : Expr := (Expr.app e10527 e10445)
private abbrev e10529 : Expr := (Expr.app e10528 e10492)
private abbrev e10530 : Expr := (Expr.lam e10525 e10529)
private abbrev e10666 : Expr := (Expr.app e10582 e7)
private abbrev e10667 : Expr := (Expr.app e10666 e5)
private abbrev e10668 : Expr := (Expr.pi e10517 e10667)
private abbrev e10669 : Expr := (Expr.pi e4973 e10668)
private abbrev e10519 : Expr := (Expr.app e10518 e7)
private abbrev e10520 : Expr := (Expr.app e10519 e5)
private abbrev e10521 : Expr := (Expr.app e10520 e10445)
private abbrev e10522 : Expr := (Expr.app e10521 e10492)
private abbrev e10523 : Expr := (Expr.lam e10517 e10522)
private abbrev e10524 : Expr := (Expr.lam e4973 e10523)
private abbrev e10670 : Expr := (Expr.app e10481 e8)
private abbrev e10671 : Expr := (Expr.app e10670 e7)
private abbrev e10672 : Expr := (Expr.app e10671 e5)
private abbrev e10673 : Expr := (Expr.pi e10477 e10672)
private abbrev e10674 : Expr := (Expr.pi e4966 e10673)
private abbrev e10675 : Expr := (Expr.pi e1 e10674)
private abbrev e10483 : Expr := (Expr.app e10482 e8)
private abbrev e10484 : Expr := (Expr.app e10483 e7)
private abbrev e10485 : Expr := (Expr.app e10484 e5)
private abbrev e10486 : Expr := (Expr.app e10485 e10445)
private abbrev e10493 : Expr := (Expr.app e10486 e10492)
private abbrev e10494 : Expr := (Expr.lam e10477 e10493)
private abbrev e10495 : Expr := (Expr.lam e4966 e10494)
private abbrev e10496 : Expr := (Expr.lam e1 e10495)
private abbrev e10679 : Expr := (Expr.app e10558 e4981)
private abbrev e10680 : Expr := (Expr.app e10559 e10531)
private abbrev e10681 : Expr := (Expr.app e10500 e4981)
private abbrev e10682 : Expr := (Expr.app e10467 e4981)
private abbrev e10678 : Expr := (Expr.pi e10525 e10514)
private abbrev e10676 : Expr := (Expr.pi e10517 e10511)
private abbrev e10677 : Expr := (Expr.pi e5089 e10676)
private abbrev e10497 : Expr := (Expr.app e10474 e10496)
private abbrev e90 : Expr := (Expr.app e8 e7)
private abbrev e91 : Expr := (Expr.app e90 e5)
private abbrev e4987 : Expr := (Expr.lam e4966 e91)
private abbrev e4988 : Expr := (Expr.lam e1 e4987)
private abbrev e4989 : Expr := (Expr.app e4986 e4988)
private abbrev e5033 : Expr := (Expr.app e4989 e4972)
private abbrev e5038 : Expr := (Expr.app e5033 e4981)
private abbrev e10433 : Expr := (Expr.app e10432 e45)
private abbrev e5002 : Expr := (Expr.app e4992 e5001)
private abbrev e5003 : Expr := (Expr.app e5002 e7)
private abbrev e5004 : Expr := (Expr.app e5003 e5)
private abbrev e10437 : Expr := (Expr.lam e5004 e10436)
private abbrev e10438 : Expr := (Expr.lam e4966 e10437)
private abbrev e10439 : Expr := (Expr.lam e1 e10438)
private abbrev e10440 : Expr := (Expr.app e10433 e10439)
private abbrev e10441 : Expr := (Expr.app e10440 e8)
private abbrev e10442 : Expr := (Expr.app e10441 e7)
private abbrev e10443 : Expr := (Expr.app e10442 e5)
private abbrev e10446 : Expr := (Expr.app e10443 e10445)
private abbrev e251 : Expr := (Expr.app e97 e8)
private abbrev e252 : Expr := (Expr.app e251 e7)
private abbrev e10450 : Expr := (Expr.lam e252 e10449)
private abbrev e10451 : Expr := (Expr.lam e5004 e10450)
private abbrev e10452 : Expr := (Expr.lam e5017 e10451)
private abbrev e10453 : Expr := (Expr.lam e1 e10452)
private abbrev e10454 : Expr := (Expr.app e10446 e10453)
private abbrev e10455 : Expr := (Expr.lam e4997 e10454)
private abbrev e10456 : Expr := (Expr.lam e4966 e10455)
private abbrev e10457 : Expr := (Expr.lam e1 e10456)
private abbrev e10465 : Expr := (Expr.app e5038 e10457)
private abbrev e10466 : Expr := (Expr.letE e4983 e10431 e10465)
private abbrev e10683 : Expr := (Expr.app e10510 e5)
private abbrev e10684 : Expr := (Expr.pi e4973 e10683)
private abbrev e5034 : Expr := (Expr.app e5033 e7)
private abbrev e10462 : Expr := (Expr.app e5034 e10457)
private abbrev e10463 : Expr := (Expr.letE e4983 e10431 e10462)
private abbrev e10464 : Expr := (Expr.lam e4973 e10463)
private abbrev e10685 : Expr := (Expr.app e10471 e7)
private abbrev e10686 : Expr := (Expr.app e10685 e5)
private abbrev e10687 : Expr := (Expr.pi e4966 e10686)
private abbrev e10688 : Expr := (Expr.pi e1 e10687)
private abbrev e4990 : Expr := (Expr.app e4989 e8)
private abbrev e4991 : Expr := (Expr.app e4990 e7)
private abbrev e10458 : Expr := (Expr.app e4991 e10457)
private abbrev e10459 : Expr := (Expr.letE e4983 e10431 e10458)
private abbrev e10460 : Expr := (Expr.lam e4966 e10459)
private abbrev e10461 : Expr := (Expr.lam e1 e10460)
private abbrev e10689 : Expr := (Expr.app e660 e97)
private abbrev e10690 : Expr := (Expr.app e10689 e7)
private abbrev e10691 : Expr := (Expr.app e578 e10690)
private abbrev e10692 : Expr := (Expr.app e10691 e636)
private abbrev e10693 : Expr := (Expr.lam e122 e10692)
private abbrev e10694 : Expr := (Expr.lam e1 e10693)
private abbrev e10695 : Expr := (Expr.app e10694 e7)
private abbrev e10696 : Expr := (Expr.app e10695 e5)
private abbrev e10697 : Expr := (Expr.lam e47 e10696)
private abbrev e10698 : Expr := (Expr.lam e1 e10697)
private abbrev e10699 : Expr := (Expr.app e10698 e7)
private abbrev e10700 : Expr := (Expr.app e10699 e5)
private abbrev e10701 : Expr := (Expr.pi e35 e10700)
private abbrev e10702 : Expr := (Expr.pi e1 e10701)
private abbrev e10703 : Expr := (Expr.pi e1 e10702)
private abbrev e48 : Expr := (Expr.pi e47 e9)
private abbrev e49 : Expr := (Expr.pi e1 e48)
private abbrev e1650 : Expr := (Expr.app e660 e50)
private abbrev e1651 : Expr := (Expr.app e1650 e7)
private abbrev e1652 : Expr := (Expr.app e578 e1651)
private abbrev e1653 : Expr := (Expr.app e1652 e636)
private abbrev e1654 : Expr := (Expr.lam e47 e1653)
private abbrev e1655 : Expr := (Expr.lam e1 e1654)
private abbrev e87 : Expr := (Expr.app e86 e45)
private abbrev e92 : Expr := (Expr.lam e89 e91)
private abbrev e93 : Expr := (Expr.lam e1 e92)
private abbrev e94 : Expr := (Expr.app e87 e93)
private abbrev e95 : Expr := (Expr.app e94 e8)
private abbrev e96 : Expr := (Expr.app e95 e7)
private abbrev e98 : Expr := (Expr.app e33 e97)
private abbrev e99 : Expr := (Expr.app e98 e5)
private abbrev e102 : Expr := (Expr.lam e99 e101)
private abbrev e103 : Expr := (Expr.lam e1 e102)
private abbrev e104 : Expr := (Expr.app e70 e103)
private abbrev e105 : Expr := (Expr.app e104 e7)
private abbrev e106 : Expr := (Expr.app e105 e5)
private abbrev e1657 : Expr := (Expr.app e1656 e97)
private abbrev e1658 : Expr := (Expr.app e1657 e45)
private abbrev e232 : Expr := (Expr.lam e163 e151)
private abbrev e233 : Expr := (Expr.lam e1 e232)
private abbrev e234 : Expr := (Expr.app e160 e233)
private abbrev e235 : Expr := (Expr.app e234 e7)
private abbrev e236 : Expr := (Expr.app e235 e5)
private abbrev e1659 : Expr := (Expr.app e660 e161)
private abbrev e1660 : Expr := (Expr.app e1659 e8)
private abbrev e1661 : Expr := (Expr.app e578 e1660)
private abbrev e1662 : Expr := (Expr.app e1661 e636)
private abbrev e1663 : Expr := (Expr.lam e236 e1662)
private abbrev e1664 : Expr := (Expr.lam e149 e1663)
private abbrev e1665 : Expr := (Expr.lam e1 e1664)
private abbrev e1666 : Expr := (Expr.app e1658 e1665)
private abbrev e1667 : Expr := (Expr.app e1666 e8)
private abbrev e1668 : Expr := (Expr.app e1667 e7)
private abbrev e1669 : Expr := (Expr.app e1668 e5)
private abbrev e1671 : Expr := (Expr.app e1670 e147)
private abbrev e1672 : Expr := (Expr.lam e130 e1671)
private abbrev e1673 : Expr := (Expr.app e1669 e1672)
private abbrev e1675 : Expr := (Expr.app e1674 e180)
private abbrev e1676 : Expr := (Expr.app e1675 e45)
private abbrev e1677 : Expr := (Expr.app e1676 e5)
private abbrev e1678 : Expr := (Expr.lam e252 e1677)
private abbrev e1679 : Expr := (Expr.lam e236 e1678)
private abbrev e1680 : Expr := (Expr.lam e158 e1679)
private abbrev e1681 : Expr := (Expr.lam e1 e1680)
private abbrev e1682 : Expr := (Expr.app e1673 e1681)
private abbrev e1683 : Expr := (Expr.lam e106 e1682)
private abbrev e1684 : Expr := (Expr.lam e89 e1683)
private abbrev e1685 : Expr := (Expr.lam e1 e1684)
private abbrev e1686 : Expr := (Expr.app e96 e1685)
private abbrev e1687 : Expr := (Expr.letE e49 e1655 e1686)
private abbrev e1688 : Expr := (Expr.lam e35 e1687)
private abbrev e1689 : Expr := (Expr.lam e1 e1688)
private abbrev e1690 : Expr := (Expr.lam e1 e1689)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 74 1 e13 0
  c4 : G.1.constType 75 0 e20 0
  c6 : G.1.constType 65 0 e29 0
  c8 : G.1.constType 962 0 e85 0
  c9 : G.1.constType 959 0 e67 0
  c11 : G.1.constType 22 0 e0 0
  c43 : G.1.constType 170 1 e575 0
  c44 : G.1.constType 15 0 e0 0
  c45 : G.1.constType 21 0 e580 0
  c48 : G.1.constType 17 0 e577 0
  c57 : G.1.constType 977 0 e228 0
  c69 : G.1.constType 971 0 e1327 0
  c82 : G.1.constType 974 0 e1634 0
  v2 : G.1.constValue 74 e16 0
  v4 : G.1.constValue 75 e31 0
  plain2 : G.1.natOpClass 74 = 0
  elim2 : G.1.eliminator 74 = false
  plain4 : G.1.natOpClass 75 = 0
  elim4 : G.1.eliminator 75 = false
  plain6 : G.1.natOpClass 65 = 0
  elim6 : G.1.eliminator 65 = false
  plain43 : G.1.natOpClass 170 = 0
  elim43 : G.1.eliminator 170 = false
  le : NatWitnessLE.Slots G

private theorem h1 (s : Reads G) : Core.Check G.1 G.2 e1 e0 :=
  baseFull (.check_const 0 0 0 [] e0 e0 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h40 (s : Reads G) : Core.Check G.1 G.2 e17 e4979 :=
  baseFull (.check_const 74 1 0 [Level.zero] e13 e4979 rfl s.c2 (by lv) ⟨by decide, by decide⟩)

private theorem h51 (s : Reads G) : Core.Check G.1 G.2 e18 e4980 :=
  baseFull (.check_app e17 e1 e4979 e0 e4978 e0 e4980 (h40 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e4978 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h53 (s : Reads G) : Core.Check G.1 G.2 e32 e20 :=
  baseFull (.check_const 75 0 0 [] e20 e20 rfl s.c4 (by lv) ⟨by decide, by decide⟩)

private theorem h55 (s : Reads G) : Core.Check G.1 G.2 e33 e29 :=
  baseFull (.check_app e18 e32 e4980 e20 e29 e20 e29 (h51 s) (.inl rfl) (h53 s) (fun h => (h rfl).elim) (by exact plugCorrect [e32] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h56 (s : Reads G) : Core.Check G.1 G.2 e4964 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h58 (s : Reads G) : Core.Check G.1 G.2 e4965 e28 :=
  baseFull (.check_app e33 e4964 e29 e1 e28 e1 e28 (h55 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h59 (s : Reads G) : Core.Check G.1 G.2 e4972 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h61 (s : Reads G) : Core.Check G.1 G.2 e4973 e9 :=
  baseFull (.check_app e4965 e4972 e28 e1 e9 e1 e9 (h58 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h222 (s : Reads G) : Core.Check G.1 G.2 e9 e0 :=
  baseFull (.check_sort Level.zero ⟨by decide, by decide⟩)

private theorem h227 (s : Reads G) : Core.Check G.1 G.2 e5041 e0 :=
  baseFull (.check_pi e4973 e9 e9 e9 e0 2 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4981] rfl e9 0 (by decide)) (h61 s) (.inl rfl) (h222 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h230 (s : Reads G) : Core.Check G.1 G.2 e4983 e0 :=
  baseFull (.check_pi e1 e4982 e5041 e0 e0 1 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e4982 0 (by decide)) (h1 s) (.inl rfl) (h227 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h319 (s : Reads G) : Core.Check G.1 G.2 e86 e85 :=
  baseFull (.check_const 962 0 0 [] e85 e85 rfl s.c8 (by lv) ⟨by decide, by decide⟩)

private theorem h347 (s : Reads G) : Core.Check G.1 G.2 e4986 e5084 :=
  baseFull (.check_app e86 e4964 e85 e1 e84 e1 e5084 (h319 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e84 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h356 (s : Reads G) : Core.Check G.1 G.2 e4981 e4973 :=
  baseFull (.check_fvar 2 e4973 ⟨by decide, by decide⟩)

private theorem h366 (s : Reads G) : Core.Red G.1 G.2 e17 e5092 :=
  baseFull (.red_delta 74 1 0 [Level.zero] e16 e13 e5092 rfl s.plain2 s.elim2 s.v2 s.c2 (by lv) ⟨by decide, by decide⟩)

private theorem h367 (s : Reads G) : Core.Red G.1 G.2 e18 e5093 :=
  baseFull (.red_app e17 e5092 e1 (h366 s) ⟨by decide, by decide⟩)

private theorem h368 (s : Reads G) : Core.Red G.1 G.2 e33 e5094 :=
  baseFull (.red_app e18 e5093 e32 (h367 s) ⟨by decide, by decide⟩)

private theorem h369 (s : Reads G) : Core.Red G.1 G.2 e4965 e5095 :=
  baseFull (.red_app e33 e5094 e4964 (h368 s) ⟨by decide, by decide⟩)

private theorem h370 (s : Reads G) : Core.Red G.1 G.2 e4973 e5096 :=
  baseFull (.red_app e4965 e5095 e4972 (h369 s) ⟨by decide, by decide⟩)

private theorem h373 (s : Reads G) : Core.Red G.1 G.2 e5093 e5097 :=
  baseFull (.red_beta e0 e5091 e1 e5097 (by exact plugCorrect [e1] rfl e5091 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h374 (s : Reads G) : Core.Red G.1 G.2 e5094 e5098 :=
  baseFull (.red_app e5093 e5097 e32 (h373 s) ⟨by decide, by decide⟩)

private theorem h378 (s : Reads G) : Core.Red G.1 G.2 e5098 e5099 :=
  baseFull (.red_beta e20 e14 e32 e5099 (by exact plugCorrect [e32] rfl e14 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h379 (s : Reads G) : Core.Red G.1 G.2 e5094 e5099 :=
  baseFull (.red_trans e5094 e5098 e5099 (h374 s) (h378 s) ⟨by decide, by decide⟩)

private theorem h380 (s : Reads G) : Core.Red G.1 G.2 e5095 e5100 :=
  baseFull (.red_app e5094 e5099 e4964 (h379 s) ⟨by decide, by decide⟩)

private theorem h381 (s : Reads G) : Core.Red G.1 G.2 e5096 e5101 :=
  baseFull (.red_app e5095 e5100 e4972 (h380 s) ⟨by decide, by decide⟩)

private theorem h383 (s : Reads G) : Core.Red G.1 G.2 e32 e31 :=
  baseFull (.red_delta 75 0 0 [] e31 e20 e31 rfl s.plain4 s.elim4 s.v4 s.c4 (by lv) ⟨by decide, by decide⟩)

private theorem h389 (s : Reads G) : Core.Red G.1 G.2 e5099 e30 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 71 0 e32 e31 e30 (.inr (h383 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨72,1,1,0,0,[Level.zero],[e1,e30],s.le.fields,by decide,s.le.parent,IotaWitness.spine 72 [Level.zero] [e1,e30],getOfLookup rfl,⟨rfl,⟨0,s.le.data⟩,rfl,s.le.universes.symm⟩⟩

private theorem h390 (s : Reads G) : Core.Red G.1 G.2 e5100 e5016 :=
  baseFull (.red_app e5099 e30 e4964 (h389 s) ⟨by decide, by decide⟩)

private theorem h391 (s : Reads G) : Core.Red G.1 G.2 e5101 e5089 :=
  baseFull (.red_app e5100 e5016 e4972 (h390 s) ⟨by decide, by decide⟩)

private theorem h396 (s : Reads G) : Core.DefEq G.1 G.2 e5101 e5089 true :=
  baseFull (.defeq_red e5101 e5089 e5089 true true false (h391 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4964,e4972]) s.elim6 s.plain6) ⟨by decide, by decide,.inr rfl⟩)

private theorem h397 (s : Reads G) : Core.DefEq G.1 G.2 e5096 e5089 true :=
  baseFull (.defeq_red e5096 e5101 e5089 true true true (h381 s) (fun _ => h396 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h398 (s : Reads G) : Core.DefEq G.1 G.2 e4973 e5089 true :=
  baseFull (.defeq_red e4973 e5096 e5089 true true true (h370 s) (fun _ => h397 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h399 (s : Reads G) : Core.DefEq G.1 G.2 e5041 e5090 true :=
  baseFull (.defeq_pi e4973 e5089 e9 e9 e9 e9 2 true true (fun _ => h398 s) (by decide) (by decide) (by exact plugCorrect [e4981] rfl e9 0 (by decide)) (by exact plugCorrect [e4981] rfl e9 0 (by decide)) (fun h => (h rfl).elim) ⟨by decide,by decide,.inr rfl⟩)

private theorem h400 (s : Reads G) : Core.DefEq G.1 G.2 e4983 e5074 true :=
  baseFull (.defeq_pi e1 e1 e4982 e5073 e5041 e5090 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4972] rfl e4982 0 (by decide)) (by exact plugCorrect [e4972] rfl e5073 0 (by decide)) (fun _ => h399 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h468 (s : Reads G) : Core.Check G.1 G.2 e68 e67 :=
  baseFull (.check_const 959 0 0 [] e67 e67 rfl s.c9 (by lv) ⟨by decide, by decide⟩)

private theorem h473 (s : Reads G) : Core.Check G.1 G.2 e4992 e5131 :=
  baseFull (.check_app e68 e4964 e67 e1 e66 e1 e5131 (h468 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e66 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h747 (s : Reads G) : Core.Check G.1 G.2 e130 e0 :=
  baseFull (.check_const 22 0 0 [] e0 e0 rfl s.c11 (by lv) ⟨by decide, by decide⟩)

private theorem h818 (s : Reads G) : Core.Check G.1 G.2 e30 e29 :=
  baseFull (.check_const 65 0 0 [] e29 e29 rfl s.c6 (by lv) ⟨by decide, by decide⟩)

private theorem h819 (s : Reads G) : Core.Check G.1 G.2 e5016 e28 :=
  baseFull (.check_app e30 e4964 e29 e1 e28 e1 e28 (h818 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h820 (s : Reads G) : Core.Check G.1 G.2 e5089 e9 :=
  baseFull (.check_app e5016 e4972 e28 e1 e9 e1 e9 (h819 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h831 (s : Reads G) : Core.Check G.1 G.2 e5268 e5089 :=
  baseFull (.check_fvar 2 e5089 ⟨by decide, by decide⟩)

private theorem h835 (s : Reads G) : Core.DefEq G.1 G.2 e5089 e4973 true :=
  baseFull (.defeq_symm e5089 e4973 true true (h398 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2467 (s : Reads G) : Core.Check G.1 G.2 e576 e5950 :=
  baseFull (.check_const 170 1 0 [(Level.succ Level.zero)] e575 e5950 rfl s.c43 (by lv) ⟨by decide, by decide⟩)

private theorem h2468 (s : Reads G) : Core.Check G.1 G.2 e577 e0 :=
  baseFull (.check_const 15 0 0 [] e0 e0 rfl s.c44 (by lv) ⟨by decide, by decide⟩)

private theorem h2475 (s : Reads G) : Core.Check G.1 G.2 e578 e4145 :=
  baseFull (.check_app e576 e577 e5950 e0 e22 e0 e4145 (h2467 s) (.inl rfl) (h2468 s) (fun h => (h rfl).elim) (by exact plugCorrect [e577] rfl e22 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2477 (s : Reads G) : Core.Check G.1 G.2 e660 e580 :=
  baseFull (.check_const 21 0 0 [] e580 e580 rfl s.c45 (by lv) ⟨by decide, by decide⟩)

private theorem h2479 (s : Reads G) : Core.Check G.1 G.2 e5937 e579 :=
  baseFull (.check_app e660 e4964 e580 e1 e579 e1 e579 (h2477 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e579 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2481 (s : Reads G) : Core.Check G.1 G.2 e5946 e577 :=
  baseFull (.check_app e5937 e4972 e579 e1 e577 e1 e577 (h2479 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e577 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2483 (s : Reads G) : Core.Check G.1 G.2 e5947 e1808 :=
  baseFull (.check_app e578 e5946 e4145 e577 e1808 e577 e1808 (h2475 s) (.inl rfl) (h2481 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5946] rfl e1808 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2485 (s : Reads G) : Core.Check G.1 G.2 e636 e577 :=
  baseFull (.check_const 17 0 0 [] e577 e577 rfl s.c48 (by lv) ⟨by decide, by decide⟩)

private theorem h2487 (s : Reads G) : Core.Check G.1 G.2 e5948 e9 :=
  baseFull (.check_app e5947 e636 e1808 e577 e9 e577 e9 (h2483 s) (.inl rfl) (h2485 s) (fun h => (h rfl).elim) (by exact plugCorrect [e636] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14107 (s : Reads G) : Core.Check G.1 G.2 e10429 e9 :=
  baseFull (.check_pi e4973 e5948 e5948 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e4981] rfl e5948 0 (by decide)) (h61 s) (.inl rfl) (h2487 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h14108 (s : Reads G) : Core.Check G.1 G.2 e10428 e9 :=
  baseFull (.check_pi e1 e10427 e10429 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4972] rfl e10427 0 (by decide)) (h1 s) (.inl rfl) (h14107 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h14109 (s : Reads G) : Core.Check G.1 G.2 e1649 e9 :=
  baseFull (.check_pi e1 e1648 e10428 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4964] rfl e1648 0 (by decide)) (h1 s) (.inl rfl) (h14108 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h14167 (s : Reads G) : Core.Check G.1 G.2 e10467 e5041 :=
  baseFull (.check_lam e4973 e5948 e5948 e9 e9 e9 2 Level.zero (by decide) (by exact plugCorrect [e4981] rfl e5948 0 (by decide)) (h61 s) (.inl rfl) (h2487 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h14168 (s : Reads G) : Core.Check G.1 G.2 e10431 e4983 :=
  baseFull (.check_lam e1 e10430 e10467 e5041 e4982 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e10430 0 (by decide)) (h1 s) (.inl rfl) (h14167 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h14252 (s : Reads G) : Core.Check G.1 G.2 e10498 e5041 :=
  baseFull (.check_app e10431 e4972 e4983 e1 e4982 e1 e5041 (h14168 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e4982 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14253 (s : Reads G) : Core.Check G.1 G.2 e10501 e9 :=
  baseFull (.check_app e10498 e4981 e5041 e4973 e9 e4973 e9 (h14252 s) (.inl rfl) (h356 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4981] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14254 (s : Reads G) : Core.Check G.1 G.2 e10500 e5041 :=
  baseFull (.check_lam e4973 e10499 e10501 e9 e9 e9 2 Level.zero (by decide) (by exact plugCorrect [e4981] rfl e10499 0 (by decide)) (h61 s) (.inl rfl) (h14253 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h14255 (s : Reads G) : Core.Check G.1 G.2 e10471 e4983 :=
  baseFull (.check_lam e1 e10470 e10500 e5041 e4982 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e10470 0 (by decide)) (h1 s) (.inl rfl) (h14254 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h14284 (s : Reads G) : Core.Check G.1 G.2 e10472 e10509 :=
  baseFull (.check_app e4986 e10471 e5084 e5074 e5083 e4983 e10509 (h347 s) (.inl rfl) (h14255 s) (fun _ => h400 s) (by exact plugCorrect [e10471] rfl e5083 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14291 (s : Reads G) : Core.Check G.1 G.2 e10473 e10513 :=
  baseFull (.check_app e10472 e4972 e10509 e1 e10508 e1 e10513 (h14284 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e10508 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14296 (s : Reads G) : Core.Check G.1 G.2 e10474 e10515 :=
  baseFull (.check_app e10473 e4981 e10513 e5089 e10512 e4973 e10515 (h14291 s) (.inl rfl) (h356 s) (fun _ => h398 s) (by exact plugCorrect [e4981] rfl e10512 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14321 (s : Reads G) : Core.Check G.1 G.2 e10475 e5074 :=
  baseFull (.check_app e4992 e10471 e5131 e5074 e5074 e4983 e5074 (h473 s) (.inl rfl) (h14255 s) (fun _ => h400 s) (by exact plugCorrect [e10471] rfl e5074 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14322 (s : Reads G) : Core.Check G.1 G.2 e10516 e5090 :=
  baseFull (.check_app e10475 e4972 e5074 e1 e5073 e1 e5090 (h14321 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e5073 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14323 (s : Reads G) : Core.Check G.1 G.2 e10525 e9 :=
  baseFull (.check_app e10516 e4981 e5090 e5089 e9 e4973 e9 (h14322 s) (.inl rfl) (h356 s) (fun _ => h398 s) (by exact plugCorrect [e4981] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14332 (s : Reads G) : Core.Check G.1 G.2 e1656 e228 :=
  baseFull (.check_const 977 0 0 [] e228 e228 rfl s.c57 (by lv) ⟨by decide, by decide⟩)

private theorem h14333 (s : Reads G) : Core.Check G.1 G.2 e10432 e5179 :=
  baseFull (.check_app e1656 e4964 e228 e1 e227 e1 e5179 (h14332 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e227 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14404 (s : Reads G) : Core.Check G.1 G.2 e10478 e10556 :=
  baseFull (.check_app e10432 e10431 e5179 e4983 e5178 e4983 e10556 (h14333 s) (.inl rfl) (h14168 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10431] rfl e5178 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14414 (s : Reads G) : Core.Check G.1 G.2 e10559 e10560 :=
  baseFull (.check_lam e10525 e5948 e5948 e9 e9 e9 3 Level.zero (by decide) (by exact plugCorrect [e10531] rfl e5948 0 (by decide)) (h14323 s) (.inl rfl) (h2487 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h14418 (s : Reads G) : Core.Check G.1 G.2 e10558 e10562 :=
  baseFull (.check_lam e4973 e10557 e10559 e10560 e10561 e9 2 Level.zero (by decide) (by exact plugCorrect [e4981] rfl e10557 0 (by decide)) (h61 s) (.inl rfl) (h14414 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h14424 (s : Reads G) : Core.Check G.1 G.2 e10481 e10537 :=
  baseFull (.check_lam e1 e10480 e10558 e10562 e10536 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e10480 0 (by decide)) (h1 s) (.inl rfl) (h14418 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h14465 (s : Reads G) : Core.Check G.1 G.2 e10482 e10581 :=
  baseFull (.check_app e10478 e10481 e10556 e10537 e10555 e10537 e10581 (h14404 s) (.inl rfl) (h14424 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10481] rfl e10555 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14476 (s : Reads G) : Core.Check G.1 G.2 e10518 e10588 :=
  baseFull (.check_app e10482 e4972 e10581 e1 e10580 e1 e10588 (h14465 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e10580 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14485 (s : Reads G) : Core.Check G.1 G.2 e10526 e10593 :=
  baseFull (.check_app e10518 e4981 e10588 e4973 e10587 e4973 e10593 (h14476 s) (.inl rfl) (h356 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4981] rfl e10587 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14486 (s : Reads G) : Core.Check G.1 G.2 e10531 e10525 :=
  baseFull (.check_fvar 3 e10525 ⟨by decide, by decide⟩)

private theorem h14494 (s : Reads G) : Core.Check G.1 G.2 e10532 e10596 :=
  baseFull (.check_app e10526 e10531 e10593 e10525 e10592 e10525 e10596 (h14485 s) (.inl rfl) (h14486 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10531] rfl e10592 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14497 (s : Reads G) : Core.Check G.1 G.2 e1670 e1327 :=
  baseFull (.check_const 971 0 0 [] e1327 e1327 rfl s.c69 (by lv) ⟨by decide, by decide⟩)

private theorem h14498 (s : Reads G) : Core.Check G.1 G.2 e10444 e8904 :=
  baseFull (.check_app e1670 e4964 e1327 e1 e1299 e1 e8904 (h14497 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e1299 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14500 (s : Reads G) : Core.Check G.1 G.2 e10445 e10597 :=
  baseFull (.check_lam e130 e10444 e10444 e8904 e8904 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5242] rfl e10444 0 (by decide)) (h747 s) (.inl rfl) (h14498 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h14512 (s : Reads G) : Core.Red G.1 G.2 e10563 e10601 :=
  baseFull (.red_beta e1 e10480 e4964 e10601 (by exact plugCorrect [e4964] rfl e10480 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14513 (s : Reads G) : Core.Red G.1 G.2 e10564 e10602 :=
  baseFull (.red_app e10563 e10601 e5145 (h14512 s) ⟨by decide, by decide⟩)

private theorem h14518 (s : Reads G) : Core.Red G.1 G.2 e10602 e10604 :=
  baseFull (.red_beta e5246 e10600 e5145 e10604 (by exact plugCorrect [e5145] rfl e10600 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14519 (s : Reads G) : Core.Red G.1 G.2 e10564 e10604 :=
  baseFull (.red_trans e10564 e10602 e10604 (h14513 s) (h14518 s) ⟨by decide, by decide⟩)

private theorem h14520 (s : Reads G) : Core.Red G.1 G.2 e10565 e10605 :=
  baseFull (.red_app e10564 e10604 e10538 (h14519 s) ⟨by decide, by decide⟩)

private theorem h14522 (s : Reads G) : Core.Red G.1 G.2 e10605 e8904 :=
  baseFull (.red_beta e10603 e8904 e10538 e8904 (by exact plugCorrect [e10538] rfl e8904 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14523 (s : Reads G) : Core.Red G.1 G.2 e10565 e8904 :=
  baseFull (.red_trans e10565 e10605 e8904 (h14520 s) (h14522 s) ⟨by decide, by decide⟩)

private theorem h14524 (s : Reads G) : Core.DefEq G.1 G.2 e10565 e8904 true :=
  baseFull (.defeq_red e10565 e8904 e8904 true true false (h14523 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e577,e8902,e636]) s.elim43 s.plain43) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14525 (s : Reads G) : Core.DefEq G.1 G.2 e8904 e10565 true :=
  baseFull (.defeq_symm e8904 e10565 true true (h14524 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14526 (s : Reads G) : Core.DefEq G.1 G.2 e10597 e10566 true :=
  baseFull (.defeq_pi e130 e130 e8904 e10565 e8904 e10565 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e5242] rfl e8904 0 (by decide)) (by exact plugCorrect [e5242] rfl e10565 0 (by decide)) (fun _ => h14525 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h14528 (s : Reads G) : Core.Check G.1 G.2 e10533 e10595 :=
  baseFull (.check_app e10532 e10445 e10596 e10566 e10595 e10597 e10595 (h14494 s) (.inl rfl) (h14500 s) (fun _ => h14526 s) (by exact plugCorrect [e10445] rfl e10595 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14545 (s : Reads G) : Core.Check G.1 G.2 e10612 e9 :=
  baseFull (.check_app e10516 e5268 e5090 e5089 e9 e5089 e9 (h14322 s) (.inl rfl) (h831 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5268] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14547 (s : Reads G) : Core.Check G.1 G.2 e10613 e9 :=
  baseFull (.check_app e10498 e5268 e5041 e4973 e9 e5089 e9 (h14252 s) (.inl rfl) (h831 s) (fun _ => h835 s) (by exact plugCorrect [e5268] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14553 (s : Reads G) : Core.Check G.1 G.2 e1674 e1634 :=
  baseFull (.check_const 974 0 0 [] e1634 e1634 rfl s.c82 (by lv) ⟨by decide, by decide⟩)

private theorem h14554 (s : Reads G) : Core.Check G.1 G.2 e10447 e9962 :=
  baseFull (.check_app e1674 e4964 e1634 e1 e1591 e1 e9962 (h14553 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e1591 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14555 (s : Reads G) : Core.Check G.1 G.2 e10607 e9967 :=
  baseFull (.check_app e10447 e4972 e9962 e1 e9961 e1 e9967 (h14554 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e9961 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14556 (s : Reads G) : Core.Check G.1 G.2 e10617 e10613 :=
  baseFull (.check_fvar 3 e10613 ⟨by decide, by decide⟩)

private theorem h14557 (s : Reads G) : Core.Red G.1 G.2 e10498 e10467 :=
  baseFull (.red_beta e1 e10430 e4972 e10467 (by exact plugCorrect [e4972] rfl e10430 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14558 (s : Reads G) : Core.Red G.1 G.2 e10613 e10619 :=
  baseFull (.red_app e10498 e10467 e5268 (h14557 s) ⟨by decide, by decide⟩)

private theorem h14560 (s : Reads G) : Core.Red G.1 G.2 e10619 e5948 :=
  baseFull (.red_beta e4973 e5948 e5268 e5948 (by exact plugCorrect [e5268] rfl e5948 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14561 (s : Reads G) : Core.Red G.1 G.2 e10613 e5948 :=
  baseFull (.red_trans e10613 e10619 e5948 (h14558 s) (h14560 s) ⟨by decide, by decide⟩)

private theorem h14562 (s : Reads G) : Core.DefEq G.1 G.2 e10613 e5948 true :=
  baseFull (.defeq_red e10613 e5948 e5948 true true false (h14561 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e577,e5946,e636]) s.elim43 s.plain43) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14564 (s : Reads G) : Core.Check G.1 G.2 e10618 e9966 :=
  baseFull (.check_app e10607 e10617 e9967 e5948 e9966 e10613 e9966 (h14555 s) (.inl rfl) (h14556 s) (fun _ => h14562 s) (by exact plugCorrect [e10617] rfl e9966 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14566 (s : Reads G) : Core.Check G.1 G.2 e10614 e10620 :=
  baseFull (.check_lam e10613 e10608 e10618 e9966 e9966 e9 3 Level.zero (by decide) (by exact plugCorrect [e10617] rfl e10608 0 (by decide)) (h14547 s) (.inl rfl) (h14564 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h14568 (s : Reads G) : Core.Check G.1 G.2 e10615 e10621 :=
  baseFull (.check_lam e10612 e10614 e10614 e10620 e10620 e9 3 Level.zero (by decide) (by exact plugCorrect [e10616] rfl e10614 0 (by decide)) (h14545 s) (.inl rfl) (h14566 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h14576 (s : Reads G) : Core.Check G.1 G.2 e10611 e10624 :=
  baseFull (.check_lam e5089 e10610 e10615 e10621 e10623 e9 2 Level.zero (by decide) (by exact plugCorrect [e5268] rfl e10610 0 (by decide)) (h820 s) (.inl rfl) (h14568 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h14590 (s : Reads G) : Core.Check G.1 G.2 e10492 e10631 :=
  baseFull (.check_lam e1 e10491 e10611 e10624 e10630 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e10491 0 (by decide)) (h1 s) (.inl rfl) (h14576 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h14651 (s : Reads G) : Core.Red G.1 G.2 e10632 e10659 :=
  baseFull (.red_beta e1 e10480 e4974 e10659 (by exact plugCorrect [e4974] rfl e10480 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14652 (s : Reads G) : Core.Red G.1 G.2 e10642 e10660 :=
  baseFull (.red_app e10632 e10659 e5869 (h14651 s) ⟨by decide, by decide⟩)

private theorem h14657 (s : Reads G) : Core.Red G.1 G.2 e10660 e10662 :=
  baseFull (.red_beta e5884 e10658 e5869 e10662 (by exact plugCorrect [e5869] rfl e10658 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14658 (s : Reads G) : Core.Red G.1 G.2 e10642 e10662 :=
  baseFull (.red_trans e10642 e10660 e10662 (h14652 s) (h14657 s) ⟨by decide, by decide⟩)

private theorem h14659 (s : Reads G) : Core.Red G.1 G.2 e10655 e10663 :=
  baseFull (.red_app e10642 e10662 e10654 (h14658 s) ⟨by decide, by decide⟩)

private theorem h14661 (s : Reads G) : Core.Red G.1 G.2 e10663 e9966 :=
  baseFull (.red_beta e10661 e9966 e10654 e9966 (by exact plugCorrect [e10654] rfl e9966 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14662 (s : Reads G) : Core.Red G.1 G.2 e10655 e9966 :=
  baseFull (.red_trans e10655 e10663 e9966 (h14659 s) (h14661 s) ⟨by decide, by decide⟩)

private theorem h14663 (s : Reads G) : Core.DefEq G.1 G.2 e10655 e9966 true :=
  baseFull (.defeq_red e10655 e9966 e9966 true true false (h14662 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e577,e9964,e636]) s.elim43 s.plain43) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14664 (s : Reads G) : Core.DefEq G.1 G.2 e9966 e10655 true :=
  baseFull (.defeq_symm e9966 e10655 true true (h14663 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14665 (s : Reads G) : Core.DefEq G.1 G.2 e10620 e10652 true :=
  baseFull (.defeq_pi e10613 e10613 e9966 e10651 e9966 e10655 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e10653] rfl e9966 0 (by decide)) (by exact plugCorrect [e10653] rfl e10651 0 (by decide)) (fun _ => h14664 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h14666 (s : Reads G) : Core.DefEq G.1 G.2 e10621 e10648 true :=
  baseFull (.defeq_pi e10612 e10612 e10620 e10647 e10620 e10652 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e10616] rfl e10620 0 (by decide)) (by exact plugCorrect [e10616] rfl e10647 0 (by decide)) (fun _ => h14665 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h14667 (s : Reads G) : Core.DefEq G.1 G.2 e10624 e10641 true :=
  baseFull (.defeq_pi e5089 e5089 e10623 e10640 e10621 e10648 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e5268] rfl e10623 0 (by decide)) (by exact plugCorrect [e5268] rfl e10640 0 (by decide)) (fun _ => h14666 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h14668 (s : Reads G) : Core.DefEq G.1 G.2 e10631 e10573 true :=
  baseFull (.defeq_pi e1 e1 e10630 e10572 e10624 e10641 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4972] rfl e10630 0 (by decide)) (by exact plugCorrect [e4972] rfl e10572 0 (by decide)) (fun _ => h14667 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h14670 (s : Reads G) : Core.Check G.1 G.2 e10534 e10594 :=
  baseFull (.check_app e10533 e10492 e10595 e10573 e10594 e10631 e10594 (h14528 s) (.inl rfl) (h14590 s) (fun _ => h14668 s) (by exact plugCorrect [e10492] rfl e10594 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14674 (s : Reads G) : Core.Check G.1 G.2 e10530 e10665 :=
  baseFull (.check_lam e10525 e10529 e10534 e10594 e10664 e9 3 Level.zero (by decide) (by exact plugCorrect [e10531] rfl e10529 0 (by decide)) (h14323 s) (.inl rfl) (h14670 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h14679 (s : Reads G) : Core.Check G.1 G.2 e10524 e10669 :=
  baseFull (.check_lam e4973 e10523 e10530 e10665 e10668 e9 2 Level.zero (by decide) (by exact plugCorrect [e4981] rfl e10523 0 (by decide)) (h61 s) (.inl rfl) (h14674 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h14686 (s : Reads G) : Core.Check G.1 G.2 e10496 e10675 :=
  baseFull (.check_lam e1 e10495 e10524 e10669 e10674 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e10495 0 (by decide)) (h1 s) (.inl rfl) (h14679 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h14703 (s : Reads G) : Core.Red G.1 G.2 e10582 e10558 :=
  baseFull (.red_beta e1 e10480 e4972 e10558 (by exact plugCorrect [e4972] rfl e10480 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14704 (s : Reads G) : Core.Red G.1 G.2 e10589 e10679 :=
  baseFull (.red_app e10582 e10558 e4981 (h14703 s) ⟨by decide, by decide⟩)

private theorem h14705 (s : Reads G) : Core.Red G.1 G.2 e10679 e10559 :=
  baseFull (.red_beta e4973 e10557 e4981 e10559 (by exact plugCorrect [e4981] rfl e10557 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14706 (s : Reads G) : Core.Red G.1 G.2 e10589 e10559 :=
  baseFull (.red_trans e10589 e10679 e10559 (h14704 s) (h14705 s) ⟨by decide, by decide⟩)

private theorem h14707 (s : Reads G) : Core.Red G.1 G.2 e10594 e10680 :=
  baseFull (.red_app e10589 e10559 e10531 (h14706 s) ⟨by decide, by decide⟩)

private theorem h14708 (s : Reads G) : Core.Red G.1 G.2 e10680 e5948 :=
  baseFull (.red_beta e10525 e5948 e10531 e5948 (by exact plugCorrect [e10531] rfl e5948 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14709 (s : Reads G) : Core.Red G.1 G.2 e10594 e5948 :=
  baseFull (.red_trans e10594 e10680 e5948 (h14707 s) (h14708 s) ⟨by decide, by decide⟩)

private theorem h14710 (s : Reads G) : Core.Red G.1 G.2 e10510 e10500 :=
  baseFull (.red_beta e1 e10470 e4972 e10500 (by exact plugCorrect [e4972] rfl e10470 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14711 (s : Reads G) : Core.Red G.1 G.2 e10514 e10681 :=
  baseFull (.red_app e10510 e10500 e4981 (h14710 s) ⟨by decide, by decide⟩)

private theorem h14712 (s : Reads G) : Core.Red G.1 G.2 e10681 e10501 :=
  baseFull (.red_beta e4973 e10499 e4981 e10501 (by exact plugCorrect [e4981] rfl e10499 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14713 (s : Reads G) : Core.Red G.1 G.2 e10501 e10682 :=
  baseFull (.red_app e10498 e10467 e4981 (h14557 s) ⟨by decide, by decide⟩)

private theorem h14714 (s : Reads G) : Core.Red G.1 G.2 e10682 e5948 :=
  baseFull (.red_beta e4973 e5948 e4981 e5948 (by exact plugCorrect [e4981] rfl e5948 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14715 (s : Reads G) : Core.Red G.1 G.2 e10501 e5948 :=
  baseFull (.red_trans e10501 e10682 e5948 (h14713 s) (h14714 s) ⟨by decide, by decide⟩)

private theorem h14716 (s : Reads G) : Core.Red G.1 G.2 e10681 e5948 :=
  baseFull (.red_trans e10681 e10501 e5948 (h14712 s) (h14715 s) ⟨by decide, by decide⟩)

private theorem h14717 (s : Reads G) : Core.Red G.1 G.2 e10514 e5948 :=
  baseFull (.red_trans e10514 e10681 e5948 (h14711 s) (h14716 s) ⟨by decide, by decide⟩)

private theorem h14718 (s : Reads G) : Core.DefEq G.1 G.2 e10514 e5948 true :=
  baseFull (.defeq_red e10514 e5948 e5948 true true false (h14717 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e577,e5946,e636]) s.elim43 s.plain43) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14719 (s : Reads G) : Core.DefEq G.1 G.2 e5948 e10514 true :=
  baseFull (.defeq_symm e5948 e10514 true true (h14718 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14720 (s : Reads G) : Core.DefEq G.1 G.2 e10594 e10514 true :=
  baseFull (.defeq_red e10594 e5948 e10514 true true true (h14709 s) (fun _ => h14719 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14721 (s : Reads G) : Core.DefEq G.1 G.2 e10665 e10678 true :=
  baseFull (.defeq_pi e10525 e10525 e10664 e10514 e10594 e10514 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e10531] rfl e10664 0 (by decide)) (by exact plugCorrect [e10531] rfl e10514 0 (by decide)) (fun _ => h14720 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h14722 (s : Reads G) : Core.DefEq G.1 G.2 e10669 e10677 true :=
  baseFull (.defeq_pi e4973 e5089 e10668 e10676 e10665 e10678 2 true true (fun _ => h398 s) (by decide) (by decide) (by exact plugCorrect [e4981] rfl e10668 0 (by decide)) (by exact plugCorrect [e4981] rfl e10676 0 (by decide)) (fun _ => h14721 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h14723 (s : Reads G) : Core.DefEq G.1 G.2 e10675 e10506 true :=
  baseFull (.defeq_pi e1 e1 e10674 e10505 e10669 e10677 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4972] rfl e10674 0 (by decide)) (by exact plugCorrect [e4972] rfl e10505 0 (by decide)) (fun _ => h14722 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h14725 (s : Reads G) : Core.Check G.1 G.2 e10497 e10514 :=
  baseFull (.check_app e10474 e10496 e10515 e10506 e10514 e10675 e10514 (h14296 s) (.inl rfl) (h14686 s) (fun _ => h14723 s) (by exact plugCorrect [e10496] rfl e10514 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14726 (s : Reads G) : Core.Check G.1 G.2 e10466 e10514 :=
  baseFull (.check_let e4983 e10431 e10465 e10497 e10514 e0 e4983 (Level.succ Level.zero) (by exact plugCorrect [e10431] rfl e10465 0 (by decide)) (h230 s) (.inl rfl) (h14168 s) (fun h => (h rfl).elim) (h14725 s) ⟨by decide, by decide⟩)

private theorem h14729 (s : Reads G) : Core.Check G.1 G.2 e10464 e10684 :=
  baseFull (.check_lam e4973 e10463 e10466 e10514 e10683 e9 2 Level.zero (by decide) (by exact plugCorrect [e4981] rfl e10463 0 (by decide)) (h61 s) (.inl rfl) (h14726 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h14734 (s : Reads G) : Core.Check G.1 G.2 e10461 e10688 :=
  baseFull (.check_lam e1 e10460 e10464 e10684 e10687 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e10460 0 (by decide)) (h1 s) (.inl rfl) (h14729 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h14753 (s : Reads G) : Core.Check G.1 G.2 e1690 e10703 :=
  baseFull (.check_lam e1 e1689 e10461 e10688 e10702 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e1689 0 (by decide)) (h1 s) (.inl rfl) (h14734 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h14777 (s : Reads G) : Core.DefEq G.1 G.2 e10684 e10429 true :=
  baseFull (.defeq_pi e4973 e4973 e10683 e5948 e10514 e5948 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4981] rfl e10683 0 (by decide)) (by exact plugCorrect [e4981] rfl e5948 0 (by decide)) (fun _ => h14718 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h14778 (s : Reads G) : Core.DefEq G.1 G.2 e10688 e10428 true :=
  baseFull (.defeq_pi e1 e1 e10687 e10427 e10684 e10429 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4972] rfl e10687 0 (by decide)) (by exact plugCorrect [e4972] rfl e10427 0 (by decide)) (fun _ => h14777 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h14779 (s : Reads G) : Core.DefEq G.1 G.2 e10703 e1649 true :=
  baseFull (.defeq_pi e1 e1 e10702 e1648 e10688 e10428 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e10702 0 (by decide)) (by exact plugCorrect [e4964] rfl e1648 0 (by decide)) (fun _ => h14778 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e1649
def declValue : Expr := e1690
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "ble_eq_true_of_le"),0,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h14109 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h14753 s,.inr (relax (h14779 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 15 => (ConLeche.Name.str .anonymous "Bool")
  | 17 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Bool") "true")
  | 170 => (ConLeche.Name.str .anonymous "Eq")
  | 74 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LE") "le")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 21 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "ble")
  | 971 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "ble_self_eq_true")
  | 974 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "ble_succ_eq_true")
  | 65 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le")
  | 959 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le") "below")
  | 962 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le") "brecOn")
  | 22 => (ConLeche.Name.str .anonymous "Unit")
  | 977 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "ble_eq_true_of_le") "match_1_7")
  | 75 => (ConLeche.Name.str .anonymous "instLENat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .thmDecl cv v => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 970).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 970)) := by decide

end VLean.TermAdmission.NatProofNatBle_eq_true_of_le
