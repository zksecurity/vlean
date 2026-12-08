import Proof.TermAdmission.NatDivisionLtSuccReal
import Proof.TermAdmission.NatBoolDispatchAt
import Proof.TermAdmission.NatAddOneUnfold
import Proof.TermAdmission.NatWitnessHSub
import Proof.TermAdmission.RecordedProjection
import Proof.TermAdmission.RecordedAndProjection
import Spec.StringCertificate.Data
import Spec.ArithmeticCertificate.Data
import Proof.TermAdmission.NatWitnessMul
import Proof.TermAdmission.DecidableWitness
import Proof.TermAdmission.NatWitnessHMul
import Proof.TermAdmission.NatWitnessPow
import Proof.TermAdmission.NatWitnessHPow
import Proof.TermAdmission.NatWitnessNatPow
import Proof.TermAdmission.NatWitnessMod
import Proof.TermAdmission.NatWitnessHMod

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.StringReal_privateInitPrelude0NatLt_or_geMatch_1_1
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
private abbrev e4 : Expr := (Expr.const 76 [(Level.param 0)])
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e6 : Expr := (Expr.app e4 e5)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e10 : Expr := (Expr.pi e8 e9)
private abbrev e11 : Expr := (Expr.pi e7 e10)
private abbrev e12 : Expr := (Expr.pi e6 e11)
private abbrev e13 : Expr := (Expr.pi e2 e12)
private abbrev e19 : Expr := (Expr.const 76 [Level.zero])
private abbrev e1 : Expr := (Expr.const 0 [])
private abbrev e20 : Expr := (Expr.app e19 e1)
private abbrev e467 : Expr := (Expr.const 337 [])
private abbrev e468 : Expr := (Expr.app e467 e7)
private abbrev e469 : Expr := (Expr.app e468 e5)
private abbrev e470 : Expr := (Expr.pi e469 e9)
private abbrev e471 : Expr := (Expr.app e467 e8)
private abbrev e472 : Expr := (Expr.app e471 e7)
private abbrev e127 : Expr := (Expr.bvar 3)
private abbrev e476 : Expr := (Expr.const 338 [])
private abbrev e132 : Expr := (Expr.bvar 4)
private abbrev e477 : Expr := (Expr.app e476 e132)
private abbrev e478 : Expr := (Expr.app e477 e127)
private abbrev e479 : Expr := (Expr.app e478 e5)
private abbrev e480 : Expr := (Expr.app e8 e479)
private abbrev e481 : Expr := (Expr.pi e127 e480)
private abbrev e485 : Expr := (Expr.const 339 [])
private abbrev e169 : Expr := (Expr.bvar 5)
private abbrev e486 : Expr := (Expr.app e485 e169)
private abbrev e487 : Expr := (Expr.app e486 e132)
private abbrev e488 : Expr := (Expr.app e487 e5)
private abbrev e489 : Expr := (Expr.app e127 e488)
private abbrev e490 : Expr := (Expr.pi e127 e489)
private abbrev e147 : Expr := (Expr.app e127 e8)
private abbrev e491 : Expr := (Expr.pi e490 e147)
private abbrev e492 : Expr := (Expr.pi e481 e491)
private abbrev e493 : Expr := (Expr.pi e472 e492)
private abbrev e494 : Expr := (Expr.pi e470 e493)
private abbrev e495 : Expr := (Expr.pi e9 e494)
private abbrev e496 : Expr := (Expr.pi e9 e495)
private abbrev e123 : Expr := (Expr.pi e9 e9)
private abbrev e466 : Expr := (Expr.pi e9 e123)
private abbrev e473 : Expr := (Expr.pi e7 e472)
private abbrev e474 : Expr := (Expr.pi e9 e473)
private abbrev e475 : Expr := (Expr.pi e9 e474)
private abbrev e482 : Expr := (Expr.pi e5 e472)
private abbrev e483 : Expr := (Expr.pi e9 e482)
private abbrev e484 : Expr := (Expr.pi e9 e483)
private abbrev e119 : Expr := (Expr.sort (Level.param 0))
private abbrev e21 : Expr := (Expr.pi e7 e9)
private abbrev e22 : Expr := (Expr.pi e5 e21)
private abbrev e735 : Expr := (Expr.pi e119 e22)
private abbrev e4355 : Expr := (Expr.app e19 e5)
private abbrev e4356 : Expr := (Expr.pi e4355 e11)
private abbrev e4357 : Expr := (Expr.pi e0 e4356)
private abbrev e17 : Expr := (Expr.const 79 [Level.zero])
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e4358 : Expr := (Expr.pi e20 e29)
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e40 : Expr := (Expr.const 80 [])
private abbrev e41 : Expr := (Expr.app e18 e40)
private abbrev e4352 : Expr := (Expr.fvar 0 e1)
private abbrev e4522 : Expr := (Expr.fvar 1 e1)
private abbrev e531 : Expr := (Expr.const 1115 [])
private abbrev e6418 : Expr := (Expr.pi e0 e22)
private abbrev e736 : Expr := (Expr.const 170 [(Level.succ Level.zero)])
private abbrev e737 : Expr := (Expr.app e736 e1)
private abbrev e6397 : Expr := (Expr.app e737 e4522)
private abbrev e6398 : Expr := (Expr.app e6397 e4352)
private abbrev e6399 : Expr := (Expr.app e467 e6398)
private abbrev e6400 : Expr := (Expr.app e41 e4522)
private abbrev e6401 : Expr := (Expr.app e6400 e4352)
private abbrev e6402 : Expr := (Expr.app e6399 e6401)
private abbrev e6403 : Expr := (Expr.pi e6402 e9)
private abbrev e6419 : Expr := (Expr.fvar 2 e6402)
private abbrev e6420 : Expr := (Expr.fvar 2 e6403)
private abbrev e6436 : Expr := (Expr.app e6399 e7)
private abbrev e6437 : Expr := (Expr.pi e6398 e6436)
private abbrev e6438 : Expr := (Expr.pi e9 e6437)
private abbrev e6404 : Expr := (Expr.app e476 e6398)
private abbrev e6439 : Expr := (Expr.pi e6398 e6402)
private abbrev e6405 : Expr := (Expr.app e6404 e6401)
private abbrev e6433 : Expr := (Expr.fvar 3 e6398)
private abbrev e6434 : Expr := (Expr.app e6405 e6433)
private abbrev e6435 : Expr := (Expr.app e6420 e6434)
private abbrev e6406 : Expr := (Expr.app e6405 e5)
private abbrev e6421 : Expr := (Expr.app e6420 e6406)
private abbrev e6422 : Expr := (Expr.pi e6398 e6421)
private abbrev e6444 : Expr := (Expr.pi e5 e6436)
private abbrev e6445 : Expr := (Expr.pi e9 e6444)
private abbrev e6409 : Expr := (Expr.app e485 e6398)
private abbrev e6446 : Expr := (Expr.pi e6401 e6402)
private abbrev e6410 : Expr := (Expr.app e6409 e6401)
private abbrev e6441 : Expr := (Expr.fvar 3 e6401)
private abbrev e6442 : Expr := (Expr.app e6410 e6441)
private abbrev e6443 : Expr := (Expr.app e6420 e6442)
private abbrev e6411 : Expr := (Expr.app e6410 e5)
private abbrev e6423 : Expr := (Expr.app e6420 e6411)
private abbrev e6424 : Expr := (Expr.pi e6401 e6423)
private abbrev e6429 : Expr := (Expr.fvar 3 e6402)
private abbrev e6430 : Expr := (Expr.app e6420 e6429)
private abbrev e6431 : Expr := (Expr.pi e6424 e6430)
private abbrev e6447 : Expr := (Expr.fvar 4 e6424)
private abbrev e6432 : Expr := (Expr.pi e6422 e6431)
private abbrev e6440 : Expr := (Expr.fvar 4 e6422)
private abbrev e6425 : Expr := (Expr.app e6420 e8)
private abbrev e6426 : Expr := (Expr.pi e6424 e6425)
private abbrev e6427 : Expr := (Expr.pi e6422 e6426)
private abbrev e6428 : Expr := (Expr.pi e6402 e6427)
private abbrev e6407 : Expr := (Expr.app e8 e6406)
private abbrev e6408 : Expr := (Expr.pi e6398 e6407)
private abbrev e6412 : Expr := (Expr.app e127 e6411)
private abbrev e6413 : Expr := (Expr.pi e6401 e6412)
private abbrev e6414 : Expr := (Expr.pi e6413 e147)
private abbrev e6415 : Expr := (Expr.pi e6408 e6414)
private abbrev e6416 : Expr := (Expr.pi e6402 e6415)
private abbrev e6417 : Expr := (Expr.pi e6403 e6416)
private abbrev e738 : Expr := (Expr.app e737 e5)
private abbrev e6368 : Expr := (Expr.app e738 e4352)
private abbrev e6369 : Expr := (Expr.app e467 e6368)
private abbrev e388 : Expr := (Expr.app e41 e5)
private abbrev e6370 : Expr := (Expr.app e388 e4352)
private abbrev e6371 : Expr := (Expr.app e6369 e6370)
private abbrev e6372 : Expr := (Expr.pi e6371 e9)
private abbrev e744 : Expr := (Expr.app e737 e7)
private abbrev e6373 : Expr := (Expr.app e744 e4352)
private abbrev e6374 : Expr := (Expr.app e467 e6373)
private abbrev e658 : Expr := (Expr.app e41 e7)
private abbrev e6375 : Expr := (Expr.app e658 e4352)
private abbrev e6376 : Expr := (Expr.app e6374 e6375)
private abbrev e749 : Expr := (Expr.app e737 e8)
private abbrev e6377 : Expr := (Expr.app e749 e4352)
private abbrev e751 : Expr := (Expr.app e737 e127)
private abbrev e6378 : Expr := (Expr.app e751 e4352)
private abbrev e6379 : Expr := (Expr.app e476 e6378)
private abbrev e674 : Expr := (Expr.app e41 e127)
private abbrev e6380 : Expr := (Expr.app e674 e4352)
private abbrev e6381 : Expr := (Expr.app e6379 e6380)
private abbrev e6382 : Expr := (Expr.app e6381 e5)
private abbrev e6383 : Expr := (Expr.app e8 e6382)
private abbrev e6384 : Expr := (Expr.pi e6377 e6383)
private abbrev e759 : Expr := (Expr.app e737 e132)
private abbrev e6385 : Expr := (Expr.app e759 e4352)
private abbrev e6386 : Expr := (Expr.app e485 e6385)
private abbrev e676 : Expr := (Expr.app e41 e132)
private abbrev e6387 : Expr := (Expr.app e676 e4352)
private abbrev e6388 : Expr := (Expr.app e6386 e6387)
private abbrev e6389 : Expr := (Expr.app e6388 e5)
private abbrev e6390 : Expr := (Expr.app e127 e6389)
private abbrev e6391 : Expr := (Expr.pi e6380 e6390)
private abbrev e6392 : Expr := (Expr.pi e6391 e147)
private abbrev e6393 : Expr := (Expr.pi e6384 e6392)
private abbrev e6394 : Expr := (Expr.pi e6376 e6393)
private abbrev e6395 : Expr := (Expr.pi e6372 e6394)
private abbrev e6396 : Expr := (Expr.pi e1 e6395)
private abbrev e739 : Expr := (Expr.app e738 e7)
private abbrev e740 : Expr := (Expr.app e467 e739)
private abbrev e741 : Expr := (Expr.app e388 e7)
private abbrev e742 : Expr := (Expr.app e740 e741)
private abbrev e743 : Expr := (Expr.pi e742 e9)
private abbrev e745 : Expr := (Expr.app e744 e8)
private abbrev e746 : Expr := (Expr.app e467 e745)
private abbrev e747 : Expr := (Expr.app e658 e8)
private abbrev e748 : Expr := (Expr.app e746 e747)
private abbrev e750 : Expr := (Expr.app e749 e127)
private abbrev e752 : Expr := (Expr.app e751 e132)
private abbrev e753 : Expr := (Expr.app e476 e752)
private abbrev e754 : Expr := (Expr.app e674 e132)
private abbrev e755 : Expr := (Expr.app e753 e754)
private abbrev e756 : Expr := (Expr.app e755 e5)
private abbrev e757 : Expr := (Expr.app e8 e756)
private abbrev e758 : Expr := (Expr.pi e750 e757)
private abbrev e760 : Expr := (Expr.app e759 e169)
private abbrev e761 : Expr := (Expr.app e485 e760)
private abbrev e762 : Expr := (Expr.app e676 e169)
private abbrev e763 : Expr := (Expr.app e761 e762)
private abbrev e764 : Expr := (Expr.app e763 e5)
private abbrev e765 : Expr := (Expr.app e127 e764)
private abbrev e766 : Expr := (Expr.pi e754 e765)
private abbrev e767 : Expr := (Expr.pi e766 e147)
private abbrev e768 : Expr := (Expr.pi e758 e767)
private abbrev e769 : Expr := (Expr.pi e748 e768)
private abbrev e770 : Expr := (Expr.pi e743 e769)
private abbrev e771 : Expr := (Expr.pi e1 e770)
private abbrev e772 : Expr := (Expr.pi e1 e771)
private abbrev e6500 : Expr := (Expr.app e6399 e5)
private abbrev e6501 : Expr := (Expr.pi e6500 e9)
private abbrev e6502 : Expr := (Expr.app e6404 e127)
private abbrev e6503 : Expr := (Expr.app e6502 e5)
private abbrev e6504 : Expr := (Expr.app e8 e6503)
private abbrev e6505 : Expr := (Expr.pi e6398 e6504)
private abbrev e6506 : Expr := (Expr.app e6409 e132)
private abbrev e6507 : Expr := (Expr.app e6506 e5)
private abbrev e6508 : Expr := (Expr.app e127 e6507)
private abbrev e6509 : Expr := (Expr.pi e127 e6508)
private abbrev e6510 : Expr := (Expr.pi e6509 e147)
private abbrev e6511 : Expr := (Expr.pi e6505 e6510)
private abbrev e6512 : Expr := (Expr.pi e6436 e6511)
private abbrev e6513 : Expr := (Expr.pi e6501 e6512)
private abbrev e6514 : Expr := (Expr.pi e9 e6513)
private abbrev e6464 : Expr := (Expr.app e531 e6398)
private abbrev e6465 : Expr := (Expr.app e6464 e6401)
private abbrev e6477 : Expr := (Expr.app e6420 e5)
private abbrev e6478 : Expr := (Expr.lam e6402 e6477)
private abbrev e6515 : Expr := (Expr.app e6478 e6406)
private abbrev e6516 : Expr := (Expr.pi e6398 e6515)
private abbrev e6517 : Expr := (Expr.app e6478 e6411)
private abbrev e6518 : Expr := (Expr.pi e6401 e6517)
private abbrev e6519 : Expr := (Expr.app e6478 e8)
private abbrev e6520 : Expr := (Expr.pi e6518 e6519)
private abbrev e6521 : Expr := (Expr.pi e6516 e6520)
private abbrev e6522 : Expr := (Expr.pi e6402 e6521)
private abbrev e6479 : Expr := (Expr.app e6465 e6478)
private abbrev e6523 : Expr := (Expr.app e6478 e6429)
private abbrev e6524 : Expr := (Expr.pi e6518 e6523)
private abbrev e6525 : Expr := (Expr.pi e6516 e6524)
private abbrev e6486 : Expr := (Expr.app e6479 e6429)
private abbrev e6526 : Expr := (Expr.fvar 5 e6398)
private abbrev e6528 : Expr := (Expr.app e6405 e6526)
private abbrev e6529 : Expr := (Expr.app e6420 e6528)
private abbrev e6527 : Expr := (Expr.app e6440 e6526)
private abbrev e6491 : Expr := (Expr.app e6440 e5)
private abbrev e6492 : Expr := (Expr.lam e6398 e6491)
private abbrev e6530 : Expr := (Expr.app e6478 e6434)
private abbrev e6493 : Expr := (Expr.app e6486 e6492)
private abbrev e6496 : Expr := (Expr.fvar 5 e6424)
private abbrev e6531 : Expr := (Expr.fvar 6 e6401)
private abbrev e6533 : Expr := (Expr.app e6410 e6531)
private abbrev e6534 : Expr := (Expr.app e6420 e6533)
private abbrev e6532 : Expr := (Expr.app e6496 e6531)
private abbrev e6497 : Expr := (Expr.app e6496 e5)
private abbrev e6498 : Expr := (Expr.lam e6401 e6497)
private abbrev e6535 : Expr := (Expr.app e6478 e6442)
private abbrev e6499 : Expr := (Expr.app e6493 e6498)
private abbrev e6536 : Expr := (Expr.pi e6424 e6523)
private abbrev e521 : Expr := (Expr.app e7 e5)
private abbrev e6471 : Expr := (Expr.lam e6401 e521)
private abbrev e6494 : Expr := (Expr.app e6493 e6471)
private abbrev e6495 : Expr := (Expr.lam e6424 e6494)
private abbrev e6537 : Expr := (Expr.pi e6422 e6536)
private abbrev e228 : Expr := (Expr.app e8 e5)
private abbrev e6469 : Expr := (Expr.lam e6398 e228)
private abbrev e6487 : Expr := (Expr.app e6486 e6469)
private abbrev e6488 : Expr := (Expr.app e6487 e6471)
private abbrev e6489 : Expr := (Expr.lam e6424 e6488)
private abbrev e6490 : Expr := (Expr.lam e6422 e6489)
private abbrev e6538 : Expr := (Expr.pi e6424 e6519)
private abbrev e6539 : Expr := (Expr.pi e6422 e6538)
private abbrev e6540 : Expr := (Expr.pi e6402 e6539)
private abbrev e6480 : Expr := (Expr.app e6479 e8)
private abbrev e6481 : Expr := (Expr.app e6480 e6469)
private abbrev e6482 : Expr := (Expr.app e6481 e6471)
private abbrev e6483 : Expr := (Expr.lam e6424 e6482)
private abbrev e6484 : Expr := (Expr.lam e6422 e6483)
private abbrev e6485 : Expr := (Expr.lam e6402 e6484)
private abbrev e281 : Expr := (Expr.app e132 e5)
private abbrev e6466 : Expr := (Expr.lam e6402 e281)
private abbrev e6541 : Expr := (Expr.app e6466 e8)
private abbrev e6542 : Expr := (Expr.pi e6413 e6541)
private abbrev e6543 : Expr := (Expr.pi e6408 e6542)
private abbrev e6544 : Expr := (Expr.pi e6402 e6543)
private abbrev e6545 : Expr := (Expr.pi e6403 e6544)
private abbrev e6467 : Expr := (Expr.app e6465 e6466)
private abbrev e6468 : Expr := (Expr.app e6467 e8)
private abbrev e6470 : Expr := (Expr.app e6468 e6469)
private abbrev e6472 : Expr := (Expr.app e6470 e6471)
private abbrev e6473 : Expr := (Expr.lam e6413 e6472)
private abbrev e6474 : Expr := (Expr.lam e6408 e6473)
private abbrev e6475 : Expr := (Expr.lam e6402 e6474)
private abbrev e6476 : Expr := (Expr.lam e6403 e6475)
private abbrev e6450 : Expr := (Expr.app e467 e6385)
private abbrev e6451 : Expr := (Expr.app e6450 e6387)
private abbrev e6452 : Expr := (Expr.lam e6451 e281)
private abbrev e6546 : Expr := (Expr.app e6452 e8)
private abbrev e6547 : Expr := (Expr.pi e6391 e6546)
private abbrev e6548 : Expr := (Expr.pi e6384 e6547)
private abbrev e6549 : Expr := (Expr.pi e6376 e6548)
private abbrev e6550 : Expr := (Expr.pi e6372 e6549)
private abbrev e6551 : Expr := (Expr.pi e1 e6550)
private abbrev e6448 : Expr := (Expr.app e531 e6385)
private abbrev e6449 : Expr := (Expr.app e6448 e6387)
private abbrev e6453 : Expr := (Expr.app e6449 e6452)
private abbrev e6454 : Expr := (Expr.app e6453 e8)
private abbrev e6455 : Expr := (Expr.lam e6385 e228)
private abbrev e6456 : Expr := (Expr.app e6454 e6455)
private abbrev e6457 : Expr := (Expr.lam e6387 e521)
private abbrev e6458 : Expr := (Expr.app e6456 e6457)
private abbrev e6459 : Expr := (Expr.lam e6391 e6458)
private abbrev e6460 : Expr := (Expr.lam e6384 e6459)
private abbrev e6461 : Expr := (Expr.lam e6376 e6460)
private abbrev e6462 : Expr := (Expr.lam e6372 e6461)
private abbrev e6463 : Expr := (Expr.lam e1 e6462)
private abbrev e775 : Expr := (Expr.app e467 e760)
private abbrev e776 : Expr := (Expr.app e775 e762)
private abbrev e777 : Expr := (Expr.lam e776 e281)
private abbrev e6552 : Expr := (Expr.app e777 e8)
private abbrev e6553 : Expr := (Expr.pi e766 e6552)
private abbrev e6554 : Expr := (Expr.pi e758 e6553)
private abbrev e6555 : Expr := (Expr.pi e748 e6554)
private abbrev e6556 : Expr := (Expr.pi e743 e6555)
private abbrev e6557 : Expr := (Expr.pi e1 e6556)
private abbrev e6558 : Expr := (Expr.pi e1 e6557)
private abbrev e773 : Expr := (Expr.app e531 e760)
private abbrev e774 : Expr := (Expr.app e773 e762)
private abbrev e778 : Expr := (Expr.app e774 e777)
private abbrev e779 : Expr := (Expr.app e778 e8)
private abbrev e780 : Expr := (Expr.lam e760 e228)
private abbrev e781 : Expr := (Expr.app e779 e780)
private abbrev e782 : Expr := (Expr.lam e762 e521)
private abbrev e783 : Expr := (Expr.app e781 e782)
private abbrev e784 : Expr := (Expr.lam e766 e783)
private abbrev e785 : Expr := (Expr.lam e758 e784)
private abbrev e786 : Expr := (Expr.lam e748 e785)
private abbrev e787 : Expr := (Expr.lam e743 e786)
private abbrev e788 : Expr := (Expr.lam e1 e787)
private abbrev e789 : Expr := (Expr.lam e1 e788)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 79 1 e13 0
  c4 : G.1.constType 80 0 e20 0
  c38 : G.1.constType 1115 0 e496 0
  c39 : G.1.constType 337 0 e466 0
  c40 : G.1.constType 338 0 e475 0
  c41 : G.1.constType 339 0 e484 0
  c59 : G.1.constType 170 1 e735 0

private theorem h1 (s : Reads G) : Core.Check G.1 G.2 e1 e0 :=
  baseFull (.check_const 0 0 0 [] e0 e0 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h20 (s : Reads G) : Core.Check G.1 G.2 e17 e4357 :=
  baseFull (.check_const 79 1 0 [Level.zero] e13 e4357 rfl s.c2 (by lv) ⟨by decide, by decide⟩)

private theorem h31 (s : Reads G) : Core.Check G.1 G.2 e18 e4358 :=
  baseFull (.check_app e17 e1 e4357 e0 e4356 e0 e4358 (h20 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e4356 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33 (s : Reads G) : Core.Check G.1 G.2 e40 e20 :=
  baseFull (.check_const 80 0 0 [] e20 e20 rfl s.c4 (by lv) ⟨by decide, by decide⟩)

private theorem h35 (s : Reads G) : Core.Check G.1 G.2 e41 e29 :=
  baseFull (.check_app e18 e40 e4358 e20 e29 e20 e29 (h31 s) (.inl rfl) (h33 s) (fun h => (h rfl).elim) (by exact plugCorrect [e40] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h71 (s : Reads G) : Core.Check G.1 G.2 e4352 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h221 (s : Reads G) : Core.Check G.1 G.2 e9 e0 :=
  baseFull (.check_sort Level.zero ⟨by decide, by decide⟩)

private theorem h659 (s : Reads G) : Core.Check G.1 G.2 e4522 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h3971 (s : Reads G) : Core.Check G.1 G.2 e467 e466 :=
  baseFull (.check_const 337 0 0 [] e466 e466 rfl s.c39 (by lv) ⟨by decide, by decide⟩)

private theorem h4012 (s : Reads G) : Core.Check G.1 G.2 e476 e475 :=
  baseFull (.check_const 338 0 0 [] e475 e475 rfl s.c40 (by lv) ⟨by decide, by decide⟩)

private theorem h4033 (s : Reads G) : Core.Check G.1 G.2 e485 e484 :=
  baseFull (.check_const 339 0 0 [] e484 e484 rfl s.c41 (by lv) ⟨by decide, by decide⟩)

private theorem h4383 (s : Reads G) : Core.Check G.1 G.2 e531 e496 :=
  baseFull (.check_const 1115 0 0 [] e496 e496 rfl s.c38 (by lv) ⟨by decide, by decide⟩)

private theorem h6011 (s : Reads G) : Core.Check G.1 G.2 e736 e6418 :=
  baseFull (.check_const 170 1 0 [(Level.succ Level.zero)] e735 e6418 rfl s.c59 (by lv) ⟨by decide, by decide⟩)

private theorem h6015 (s : Reads G) : Core.Check G.1 G.2 e737 e29 :=
  baseFull (.check_app e736 e1 e6418 e0 e22 e0 e29 (h6011 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e22 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6016 (s : Reads G) : Core.Check G.1 G.2 e6397 e28 :=
  baseFull (.check_app e737 e4522 e29 e1 e28 e1 e28 (h6015 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6017 (s : Reads G) : Core.Check G.1 G.2 e6398 e9 :=
  baseFull (.check_app e6397 e4352 e28 e1 e9 e1 e9 (h6016 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6019 (s : Reads G) : Core.Check G.1 G.2 e6399 e123 :=
  baseFull (.check_app e467 e6398 e466 e9 e123 e9 e123 (h3971 s) (.inl rfl) (h6017 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6398] rfl e123 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6020 (s : Reads G) : Core.Check G.1 G.2 e6400 e28 :=
  baseFull (.check_app e41 e4522 e29 e1 e28 e1 e28 (h35 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6021 (s : Reads G) : Core.Check G.1 G.2 e6401 e9 :=
  baseFull (.check_app e6400 e4352 e28 e1 e9 e1 e9 (h6020 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6023 (s : Reads G) : Core.Check G.1 G.2 e6402 e9 :=
  baseFull (.check_app e6399 e6401 e123 e9 e9 e9 e9 (h6019 s) (.inl rfl) (h6021 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6401] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6025 (s : Reads G) : Core.Check G.1 G.2 e6403 e0 :=
  baseFull (.check_pi e6402 e9 e9 e9 e0 2 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6419] rfl e9 0 (by decide)) (h6023 s) (.inl rfl) (h221 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6057 (s : Reads G) : Core.Check G.1 G.2 e6420 e6403 :=
  baseFull (.check_fvar 2 e6403 ⟨by decide, by decide⟩)

private theorem h6068 (s : Reads G) : Core.Check G.1 G.2 e6404 e6438 :=
  baseFull (.check_app e476 e6398 e475 e9 e474 e9 e6438 (h4012 s) (.inl rfl) (h6017 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6398] rfl e474 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6075 (s : Reads G) : Core.Check G.1 G.2 e6405 e6439 :=
  baseFull (.check_app e6404 e6401 e6438 e9 e6437 e9 e6439 (h6068 s) (.inl rfl) (h6021 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6401] rfl e6437 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6076 (s : Reads G) : Core.Check G.1 G.2 e6433 e6398 :=
  baseFull (.check_fvar 3 e6398 ⟨by decide, by decide⟩)

private theorem h6078 (s : Reads G) : Core.Check G.1 G.2 e6434 e6402 :=
  baseFull (.check_app e6405 e6433 e6439 e6398 e6402 e6398 e6402 (h6075 s) (.inl rfl) (h6076 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6433] rfl e6402 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6080 (s : Reads G) : Core.Check G.1 G.2 e6435 e9 :=
  baseFull (.check_app e6420 e6434 e6403 e6402 e9 e6402 e9 (h6057 s) (.inl rfl) (h6078 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6434] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6081 (s : Reads G) : Core.Check G.1 G.2 e6422 e9 :=
  baseFull (.check_pi e6398 e6421 e6435 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6433] rfl e6421 0 (by decide)) (h6017 s) (.inl rfl) (h6080 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6092 (s : Reads G) : Core.Check G.1 G.2 e6409 e6445 :=
  baseFull (.check_app e485 e6398 e484 e9 e483 e9 e6445 (h4033 s) (.inl rfl) (h6017 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6398] rfl e483 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6095 (s : Reads G) : Core.Check G.1 G.2 e6410 e6446 :=
  baseFull (.check_app e6409 e6401 e6445 e9 e6444 e9 e6446 (h6092 s) (.inl rfl) (h6021 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6401] rfl e6444 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6096 (s : Reads G) : Core.Check G.1 G.2 e6441 e6401 :=
  baseFull (.check_fvar 3 e6401 ⟨by decide, by decide⟩)

private theorem h6098 (s : Reads G) : Core.Check G.1 G.2 e6442 e6402 :=
  baseFull (.check_app e6410 e6441 e6446 e6401 e6402 e6401 e6402 (h6095 s) (.inl rfl) (h6096 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6441] rfl e6402 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6100 (s : Reads G) : Core.Check G.1 G.2 e6443 e9 :=
  baseFull (.check_app e6420 e6442 e6403 e6402 e9 e6402 e9 (h6057 s) (.inl rfl) (h6098 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6442] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6101 (s : Reads G) : Core.Check G.1 G.2 e6424 e9 :=
  baseFull (.check_pi e6401 e6423 e6443 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6441] rfl e6423 0 (by decide)) (h6021 s) (.inl rfl) (h6100 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6103 (s : Reads G) : Core.Check G.1 G.2 e6429 e6402 :=
  baseFull (.check_fvar 3 e6402 ⟨by decide, by decide⟩)

private theorem h6105 (s : Reads G) : Core.Check G.1 G.2 e6430 e9 :=
  baseFull (.check_app e6420 e6429 e6403 e6402 e9 e6402 e9 (h6057 s) (.inl rfl) (h6103 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6429] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6106 (s : Reads G) : Core.Check G.1 G.2 e6431 e9 :=
  baseFull (.check_pi e6424 e6430 e6430 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6447] rfl e6430 0 (by decide)) (h6101 s) (.inl rfl) (h6105 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6107 (s : Reads G) : Core.Check G.1 G.2 e6432 e9 :=
  baseFull (.check_pi e6422 e6431 e6431 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6440] rfl e6431 0 (by decide)) (h6081 s) (.inl rfl) (h6106 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6108 (s : Reads G) : Core.Check G.1 G.2 e6428 e9 :=
  baseFull (.check_pi e6402 e6427 e6432 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6429] rfl e6427 0 (by decide)) (h6023 s) (.inl rfl) (h6107 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6109 (s : Reads G) : Core.Check G.1 G.2 e6417 e9 :=
  baseFull (.check_pi e6403 e6416 e6428 e0 e9 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e6420] rfl e6416 0 (by decide)) (h6025 s) (.inl rfl) (h6108 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6110 (s : Reads G) : Core.Check G.1 G.2 e6396 e9 :=
  baseFull (.check_pi e1 e6395 e6417 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4522] rfl e6395 0 (by decide)) (h1 s) (.inl rfl) (h6109 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6111 (s : Reads G) : Core.Check G.1 G.2 e772 e9 :=
  baseFull (.check_pi e1 e771 e6396 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4352] rfl e771 0 (by decide)) (h1 s) (.inl rfl) (h6110 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6218 (s : Reads G) : Core.Check G.1 G.2 e6464 e6514 :=
  baseFull (.check_app e531 e6398 e496 e9 e495 e9 e6514 (h4383 s) (.inl rfl) (h6017 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6398] rfl e495 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6245 (s : Reads G) : Core.Check G.1 G.2 e6465 e6417 :=
  baseFull (.check_app e6464 e6401 e6514 e9 e6513 e9 e6417 (h6218 s) (.inl rfl) (h6021 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6401] rfl e6513 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6250 (s : Reads G) : Core.Check G.1 G.2 e6478 e6403 :=
  baseFull (.check_lam e6402 e6477 e6430 e9 e9 e9 3 Level.zero (by decide) (by exact plugCorrect [e6429] rfl e6477 0 (by decide)) (h6023 s) (.inl rfl) (h6105 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h6268 (s : Reads G) : Core.Check G.1 G.2 e6479 e6522 :=
  baseFull (.check_app e6465 e6478 e6417 e6403 e6416 e6403 e6522 (h6245 s) (.inl rfl) (h6250 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6478] rfl e6416 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6275 (s : Reads G) : Core.Check G.1 G.2 e6486 e6525 :=
  baseFull (.check_app e6479 e6429 e6522 e6402 e6521 e6402 e6525 (h6268 s) (.inl rfl) (h6103 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6429] rfl e6521 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6280 (s : Reads G) : Core.Check G.1 G.2 e6440 e6422 :=
  baseFull (.check_fvar 4 e6422 ⟨by decide, by decide⟩)

private theorem h6281 (s : Reads G) : Core.Check G.1 G.2 e6526 e6398 :=
  baseFull (.check_fvar 5 e6398 ⟨by decide, by decide⟩)

private theorem h6286 (s : Reads G) : Core.Check G.1 G.2 e6527 e6529 :=
  baseFull (.check_app e6440 e6526 e6422 e6398 e6421 e6398 e6529 (h6280 s) (.inl rfl) (h6281 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6526] rfl e6421 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6292 (s : Reads G) : Core.Check G.1 G.2 e6492 e6422 :=
  baseFull (.check_lam e6398 e6491 e6527 e6529 e6421 e9 5 Level.zero (by decide) (by exact plugCorrect [e6526] rfl e6491 0 (by decide)) (h6017 s) (.inl rfl) (h6286 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h6299 (s : Reads G) : Core.Red G.1 G.2 e6530 e6435 :=
  baseFull (.red_beta e6402 e6477 e6434 e6435 (by exact plugCorrect [e6434] rfl e6477 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6303 (s : Reads G) : Core.DefEq G.1 G.2 e6530 e6435 true :=
  baseFull (.defeq_red e6530 e6435 e6435 true true false (h6299 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e6420 [e6434] (Spine.spine_app _ e6434 _ [] (Spine.spine_head e6420 (fun _ _ h => nomatch h))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h6304 (s : Reads G) : Core.DefEq G.1 G.2 e6435 e6530 true :=
  baseFull (.defeq_symm e6435 e6530 true true (h6303 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h6305 (s : Reads G) : Core.DefEq G.1 G.2 e6422 e6516 true :=
  baseFull (.defeq_pi e6398 e6398 e6421 e6515 e6435 e6530 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6433] rfl e6421 0 (by decide)) (by exact plugCorrect [e6433] rfl e6515 0 (by decide)) (fun _ => h6304 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h6307 (s : Reads G) : Core.Check G.1 G.2 e6493 e6524 :=
  baseFull (.check_app e6486 e6492 e6525 e6516 e6524 e6422 e6524 (h6275 s) (.inl rfl) (h6292 s) (fun _ => h6305 s) (by exact plugCorrect [e6492] rfl e6524 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6312 (s : Reads G) : Core.Check G.1 G.2 e6496 e6424 :=
  baseFull (.check_fvar 5 e6424 ⟨by decide, by decide⟩)

private theorem h6313 (s : Reads G) : Core.Check G.1 G.2 e6531 e6401 :=
  baseFull (.check_fvar 6 e6401 ⟨by decide, by decide⟩)

private theorem h6318 (s : Reads G) : Core.Check G.1 G.2 e6532 e6534 :=
  baseFull (.check_app e6496 e6531 e6424 e6401 e6423 e6401 e6534 (h6312 s) (.inl rfl) (h6313 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6531] rfl e6423 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6324 (s : Reads G) : Core.Check G.1 G.2 e6498 e6424 :=
  baseFull (.check_lam e6401 e6497 e6532 e6534 e6423 e9 6 Level.zero (by decide) (by exact plugCorrect [e6531] rfl e6497 0 (by decide)) (h6021 s) (.inl rfl) (h6318 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h6331 (s : Reads G) : Core.Red G.1 G.2 e6535 e6443 :=
  baseFull (.red_beta e6402 e6477 e6442 e6443 (by exact plugCorrect [e6442] rfl e6477 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6334 (s : Reads G) : Core.DefEq G.1 G.2 e6535 e6443 true :=
  baseFull (.defeq_red e6535 e6443 e6443 true true false (h6331 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e6420 [e6442] (Spine.spine_app _ e6442 _ [] (Spine.spine_head e6420 (fun _ _ h => nomatch h))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h6335 (s : Reads G) : Core.DefEq G.1 G.2 e6443 e6535 true :=
  baseFull (.defeq_symm e6443 e6535 true true (h6334 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h6336 (s : Reads G) : Core.DefEq G.1 G.2 e6424 e6518 true :=
  baseFull (.defeq_pi e6401 e6401 e6423 e6517 e6443 e6535 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6441] rfl e6423 0 (by decide)) (by exact plugCorrect [e6441] rfl e6517 0 (by decide)) (fun _ => h6335 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h6338 (s : Reads G) : Core.Check G.1 G.2 e6499 e6523 :=
  baseFull (.check_app e6493 e6498 e6524 e6518 e6523 e6424 e6523 (h6307 s) (.inl rfl) (h6324 s) (fun _ => h6336 s) (by exact plugCorrect [e6498] rfl e6523 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6340 (s : Reads G) : Core.Check G.1 G.2 e6495 e6536 :=
  baseFull (.check_lam e6424 e6494 e6499 e6523 e6523 e9 5 Level.zero (by decide) (by exact plugCorrect [e6496] rfl e6494 0 (by decide)) (h6101 s) (.inl rfl) (h6338 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h6342 (s : Reads G) : Core.Check G.1 G.2 e6490 e6537 :=
  baseFull (.check_lam e6422 e6489 e6495 e6536 e6536 e9 4 Level.zero (by decide) (by exact plugCorrect [e6440] rfl e6489 0 (by decide)) (h6081 s) (.inl rfl) (h6340 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h6350 (s : Reads G) : Core.Check G.1 G.2 e6485 e6540 :=
  baseFull (.check_lam e6402 e6484 e6490 e6537 e6539 e9 3 Level.zero (by decide) (by exact plugCorrect [e6429] rfl e6484 0 (by decide)) (h6023 s) (.inl rfl) (h6342 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h6372 (s : Reads G) : Core.Check G.1 G.2 e6476 e6545 :=
  baseFull (.check_lam e6403 e6475 e6485 e6540 e6544 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6420] rfl e6475 0 (by decide)) (h6025 s) (.inl rfl) (h6350 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h6428 (s : Reads G) : Core.Check G.1 G.2 e6463 e6551 :=
  baseFull (.check_lam e1 e6462 e6476 e6545 e6550 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e6462 0 (by decide)) (h1 s) (.inl rfl) (h6372 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h6471 (s : Reads G) : Core.Check G.1 G.2 e789 e6558 :=
  baseFull (.check_lam e1 e788 e6463 e6551 e6557 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e788 0 (by decide)) (h1 s) (.inl rfl) (h6428 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h6491 (s : Reads G) : Core.Red G.1 G.2 e6523 e6430 :=
  baseFull (.red_beta e6402 e6477 e6429 e6430 (by exact plugCorrect [e6429] rfl e6477 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6494 (s : Reads G) : Core.DefEq G.1 G.2 e6523 e6430 true :=
  baseFull (.defeq_red e6523 e6430 e6430 true true false (h6491 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e6420 [e6429] (Spine.spine_app _ e6429 _ [] (Spine.spine_head e6420 (fun _ _ h => nomatch h))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h6495 (s : Reads G) : Core.DefEq G.1 G.2 e6536 e6431 true :=
  baseFull (.defeq_pi e6424 e6424 e6523 e6430 e6523 e6430 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6447] rfl e6523 0 (by decide)) (by exact plugCorrect [e6447] rfl e6430 0 (by decide)) (fun _ => h6494 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h6496 (s : Reads G) : Core.DefEq G.1 G.2 e6537 e6432 true :=
  baseFull (.defeq_pi e6422 e6422 e6536 e6431 e6536 e6431 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6440] rfl e6536 0 (by decide)) (by exact plugCorrect [e6440] rfl e6431 0 (by decide)) (fun _ => h6495 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h6497 (s : Reads G) : Core.DefEq G.1 G.2 e6540 e6428 true :=
  baseFull (.defeq_pi e6402 e6402 e6539 e6427 e6537 e6432 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6429] rfl e6539 0 (by decide)) (by exact plugCorrect [e6429] rfl e6427 0 (by decide)) (fun _ => h6496 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h6498 (s : Reads G) : Core.DefEq G.1 G.2 e6545 e6417 true :=
  baseFull (.defeq_pi e6403 e6403 e6544 e6416 e6540 e6428 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6420] rfl e6544 0 (by decide)) (by exact plugCorrect [e6420] rfl e6416 0 (by decide)) (fun _ => h6497 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h6499 (s : Reads G) : Core.DefEq G.1 G.2 e6551 e6396 true :=
  baseFull (.defeq_pi e1 e1 e6550 e6395 e6545 e6417 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4522] rfl e6550 0 (by decide)) (by exact plugCorrect [e4522] rfl e6395 0 (by decide)) (fun _ => h6498 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h6500 (s : Reads G) : Core.DefEq G.1 G.2 e6558 e772 true :=
  baseFull (.defeq_pi e1 e1 e6557 e771 e6551 e6396 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4352] rfl e6557 0 (by decide)) (by exact plugCorrect [e4352] rfl e771 0 (by decide)) (fun _ => h6499 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e772
def declValue : Expr := e789
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "lt_or_ge") "match_1_1"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h6111 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h6471 s,.inr (relax (h6500 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 170 => (ConLeche.Name.str .anonymous "Eq")
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 337 => (ConLeche.Name.str .anonymous "Or")
  | 1115 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Or") "casesOn")
  | 338 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Or") "inl")
  | 339 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Or") "inr")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 1122).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1122)) := by decide

end VLean.TermAdmission.StringReal_privateInitPrelude0NatLt_or_geMatch_1_1
