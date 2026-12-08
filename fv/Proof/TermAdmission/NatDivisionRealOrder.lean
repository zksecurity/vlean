/- Nat.le eliminators and ordering proofs used by the exported division proofs.
   Replay terms come from the recorded typing and reduction rows.
   The final example in each namespace checks its source type and value. -/
import Proof.TermAdmission.NatDivisionLtSuccReal
import Proof.TermAdmission.NatBoolDispatchAt
import Spec.ArithmeticCertificate.Data

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofNatLeBrecOn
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


private abbrev e39 : Expr := (Expr.sort (Level.succ Level.zero))
private abbrev e51 : Expr := (Expr.const 0 [])
private abbrev e3 : Expr := (Expr.sort Level.zero)
private abbrev e718 : Expr := (Expr.pi e51 e3)
private abbrev e719 : Expr := (Expr.pi e51 e718)
private abbrev e720 : Expr := (Expr.const 65 [])
private abbrev e2 : Expr := (Expr.bvar 1)
private abbrev e724 : Expr := (Expr.app e720 e2)
private abbrev e1 : Expr := (Expr.bvar 0)
private abbrev e725 : Expr := (Expr.app e724 e1)
private abbrev e731 : Expr := (Expr.pi e725 e3)
private abbrev e732 : Expr := (Expr.pi e51 e731)
private abbrev e21 : Expr := (Expr.app e1 e2)
private abbrev e733 : Expr := (Expr.const 66 [])
private abbrev e734 : Expr := (Expr.app e733 e2)
private abbrev e735 : Expr := (Expr.app e21 e734)
private abbrev e26 : Expr := (Expr.bvar 3)
private abbrev e736 : Expr := (Expr.app e720 e26)
private abbrev e737 : Expr := (Expr.app e736 e1)
private abbrev e31 : Expr := (Expr.app e26 e2)
private abbrev e32 : Expr := (Expr.app e31 e1)
private abbrev e27 : Expr := (Expr.bvar 4)
private abbrev e57 : Expr := (Expr.const 2 [])
private abbrev e15 : Expr := (Expr.bvar 2)
private abbrev e738 : Expr := (Expr.app e57 e15)
private abbrev e739 : Expr := (Expr.app e27 e738)
private abbrev e740 : Expr := (Expr.const 67 [])
private abbrev e210 : Expr := (Expr.bvar 5)
private abbrev e741 : Expr := (Expr.app e740 e210)
private abbrev e742 : Expr := (Expr.app e741 e15)
private abbrev e743 : Expr := (Expr.app e742 e2)
private abbrev e744 : Expr := (Expr.app e739 e743)
private abbrev e745 : Expr := (Expr.pi e32 e744)
private abbrev e746 : Expr := (Expr.pi e737 e745)
private abbrev e747 : Expr := (Expr.pi e51 e746)
private abbrev e748 : Expr := (Expr.app e720 e27)
private abbrev e749 : Expr := (Expr.app e748 e1)
private abbrev e151 : Expr := (Expr.app e27 e2)
private abbrev e750 : Expr := (Expr.app e151 e1)
private abbrev e751 : Expr := (Expr.pi e749 e750)
private abbrev e752 : Expr := (Expr.pi e51 e751)
private abbrev e753 : Expr := (Expr.pi e747 e752)
private abbrev e754 : Expr := (Expr.pi e735 e753)
private abbrev e755 : Expr := (Expr.pi e732 e754)
private abbrev e756 : Expr := (Expr.pi e51 e755)
private abbrev e726 : Expr := (Expr.app e720 e15)
private abbrev e1290 : Expr := (Expr.app e726 e1)
private abbrev e1291 : Expr := (Expr.pi e1290 e3)
private abbrev e1292 : Expr := (Expr.pi e51 e1291)
private abbrev e1293 : Expr := (Expr.pi e732 e1292)
private abbrev e1294 : Expr := (Expr.pi e51 e1293)
private abbrev e1295 : Expr := (Expr.const 959 [])
private abbrev e1296 : Expr := (Expr.app e1295 e2)
private abbrev e1297 : Expr := (Expr.app e1296 e1)
private abbrev e1298 : Expr := (Expr.app e1297 e2)
private abbrev e1299 : Expr := (Expr.app e1298 e734)
private abbrev e1300 : Expr := (Expr.pi e732 e1299)
private abbrev e1301 : Expr := (Expr.pi e51 e1300)
private abbrev e1302 : Expr := (Expr.app e1295 e26)
private abbrev e1303 : Expr := (Expr.app e1302 e15)
private abbrev e1304 : Expr := (Expr.app e1303 e2)
private abbrev e1305 : Expr := (Expr.app e1304 e1)
private abbrev e184 : Expr := (Expr.app e26 e15)
private abbrev e894 : Expr := (Expr.app e184 e2)
private abbrev e1306 : Expr := (Expr.app e1295 e210)
private abbrev e1307 : Expr := (Expr.app e1306 e27)
private abbrev e1159 : Expr := (Expr.app e57 e26)
private abbrev e1308 : Expr := (Expr.app e1307 e1159)
private abbrev e1309 : Expr := (Expr.app e741 e26)
private abbrev e1310 : Expr := (Expr.app e1309 e15)
private abbrev e1311 : Expr := (Expr.app e1308 e1310)
private abbrev e1312 : Expr := (Expr.pi e894 e1311)
private abbrev e1313 : Expr := (Expr.pi e1305 e1312)
private abbrev e1314 : Expr := (Expr.pi e1290 e1313)
private abbrev e1315 : Expr := (Expr.pi e51 e1314)
private abbrev e1316 : Expr := (Expr.pi e732 e1315)
private abbrev e1317 : Expr := (Expr.pi e51 e1316)
private abbrev e2434 : Expr := (Expr.fvar 1 e51)
private abbrev e3013 : Expr := (Expr.fvar 2 e51)
private abbrev e3135 : Expr := (Expr.fvar 5 e51)
private abbrev e2423 : Expr := (Expr.fvar 0 e51)
private abbrev e4765 : Expr := (Expr.app e720 e2423)
private abbrev e4775 : Expr := (Expr.app e4765 e2434)
private abbrev e4920 : Expr := (Expr.pi e4775 e3)
private abbrev e4778 : Expr := (Expr.fvar 2 e4775)
private abbrev e4771 : Expr := (Expr.app e4765 e1)
private abbrev e4903 : Expr := (Expr.pi e4771 e3)
private abbrev e4904 : Expr := (Expr.pi e51 e4903)
private abbrev e4921 : Expr := (Expr.fvar 1 e4904)
private abbrev e4937 : Expr := (Expr.app e4765 e3013)
private abbrev e4951 : Expr := (Expr.pi e4937 e3)
private abbrev e4938 : Expr := (Expr.app e4921 e3013)
private abbrev e4946 : Expr := (Expr.fvar 3 e4937)
private abbrev e4947 : Expr := (Expr.app e4938 e4946)
private abbrev e7673 : Expr := (Expr.pi e4904 e4904)
private abbrev e7699 : Expr := (Expr.app e1295 e2423)
private abbrev e7704 : Expr := (Expr.app e7699 e4921)
private abbrev e7742 : Expr := (Expr.app e7704 e3013)
private abbrev e7751 : Expr := (Expr.app e7742 e4946)
private abbrev e1323 : Expr := (Expr.const 960 [])
private abbrev e7700 : Expr := (Expr.app e7699 e1)
private abbrev e7701 : Expr := (Expr.app e7700 e2423)
private abbrev e4906 : Expr := (Expr.app e733 e2423)
private abbrev e7702 : Expr := (Expr.app e7701 e4906)
private abbrev e7703 : Expr := (Expr.pi e4904 e7702)
private abbrev e8055 : Expr := (Expr.app e1323 e2423)
private abbrev e7705 : Expr := (Expr.app e7704 e2423)
private abbrev e7706 : Expr := (Expr.app e7705 e4906)
private abbrev e8088 : Expr := (Expr.app e8055 e4921)
private abbrev e1340 : Expr := (Expr.const 961 [])
private abbrev e7719 : Expr := (Expr.app e7699 e15)
private abbrev e7720 : Expr := (Expr.app e7719 e2)
private abbrev e7721 : Expr := (Expr.app e7720 e1)
private abbrev e7722 : Expr := (Expr.app e7699 e27)
private abbrev e7723 : Expr := (Expr.app e7722 e1159)
private abbrev e4908 : Expr := (Expr.app e740 e2423)
private abbrev e7724 : Expr := (Expr.app e4908 e26)
private abbrev e7725 : Expr := (Expr.app e7724 e15)
private abbrev e7726 : Expr := (Expr.app e7723 e7725)
private abbrev e7727 : Expr := (Expr.pi e894 e7726)
private abbrev e7728 : Expr := (Expr.pi e7721 e7727)
private abbrev e7729 : Expr := (Expr.pi e4771 e7728)
private abbrev e7730 : Expr := (Expr.pi e51 e7729)
private abbrev e7731 : Expr := (Expr.pi e4904 e7730)
private abbrev e8063 : Expr := (Expr.app e1340 e2423)
private abbrev e7732 : Expr := (Expr.app e7704 e2)
private abbrev e7733 : Expr := (Expr.app e7732 e1)
private abbrev e7734 : Expr := (Expr.app e4921 e15)
private abbrev e7735 : Expr := (Expr.app e7734 e2)
private abbrev e7736 : Expr := (Expr.app e7704 e1159)
private abbrev e7737 : Expr := (Expr.app e7736 e7725)
private abbrev e7738 : Expr := (Expr.pi e7735 e7737)
private abbrev e7739 : Expr := (Expr.pi e7733 e7738)
private abbrev e7740 : Expr := (Expr.pi e4771 e7739)
private abbrev e7741 : Expr := (Expr.pi e51 e7740)
private abbrev e8090 : Expr := (Expr.app e8063 e4921)
private abbrev e8251 : Expr := (Expr.pi e7751 e4947)
private abbrev e7755 : Expr := (Expr.fvar 4 e7751)
private abbrev e7743 : Expr := (Expr.app e7742 e1)
private abbrev e7744 : Expr := (Expr.app e4938 e2)
private abbrev e8249 : Expr := (Expr.pi e7743 e7744)
private abbrev e8250 : Expr := (Expr.pi e4937 e8249)
private abbrev e8240 : Expr := (Expr.pi e7733 e7735)
private abbrev e8241 : Expr := (Expr.pi e4771 e8240)
private abbrev e8242 : Expr := (Expr.pi e51 e8241)
private abbrev e8248 : Expr := (Expr.pi e8242 e4947)
private abbrev e8252 : Expr := (Expr.fvar 4 e8242)
private abbrev e8246 : Expr := (Expr.pi e8242 e7744)
private abbrev e8247 : Expr := (Expr.pi e4937 e8246)
private abbrev e8243 : Expr := (Expr.pi e8242 e7735)
private abbrev e8244 : Expr := (Expr.pi e4771 e8243)
private abbrev e8245 : Expr := (Expr.pi e51 e8244)
private abbrev e8058 : Expr := (Expr.app e7722 e2)
private abbrev e8059 : Expr := (Expr.app e8058 e1)
private abbrev e1329 : Expr := (Expr.app e210 e15)
private abbrev e1330 : Expr := (Expr.app e1329 e2)
private abbrev e8233 : Expr := (Expr.pi e8059 e1330)
private abbrev e8234 : Expr := (Expr.pi e4771 e8233)
private abbrev e8235 : Expr := (Expr.pi e51 e8234)
private abbrev e8236 : Expr := (Expr.pi e8235 e894)
private abbrev e8237 : Expr := (Expr.pi e4771 e8236)
private abbrev e8238 : Expr := (Expr.pi e51 e8237)
private abbrev e8239 : Expr := (Expr.pi e4904 e8238)
private abbrev e1327 : Expr := (Expr.app e1307 e2)
private abbrev e1328 : Expr := (Expr.app e1327 e1)
private abbrev e1368 : Expr := (Expr.pi e1328 e1330)
private abbrev e1369 : Expr := (Expr.pi e749 e1368)
private abbrev e1370 : Expr := (Expr.pi e51 e1369)
private abbrev e1371 : Expr := (Expr.pi e1370 e894)
private abbrev e1372 : Expr := (Expr.pi e1290 e1371)
private abbrev e1373 : Expr := (Expr.pi e51 e1372)
private abbrev e1374 : Expr := (Expr.pi e732 e1373)
private abbrev e1375 : Expr := (Expr.pi e51 e1374)
private abbrev e8301 : Expr := (Expr.app e8252 e3013)
private abbrev e8302 : Expr := (Expr.app e8301 e4946)
private abbrev e1376 : Expr := (Expr.const 68 [])
private abbrev e4905 : Expr := (Expr.app e1 e2423)
private abbrev e4907 : Expr := (Expr.app e4905 e4906)
private abbrev e4909 : Expr := (Expr.app e4908 e15)
private abbrev e4910 : Expr := (Expr.app e4909 e2)
private abbrev e4911 : Expr := (Expr.app e739 e4910)
private abbrev e4912 : Expr := (Expr.pi e32 e4911)
private abbrev e4913 : Expr := (Expr.pi e4771 e4912)
private abbrev e4914 : Expr := (Expr.pi e51 e4913)
private abbrev e4915 : Expr := (Expr.pi e4771 e750)
private abbrev e4916 : Expr := (Expr.pi e51 e4915)
private abbrev e4917 : Expr := (Expr.pi e4914 e4916)
private abbrev e4918 : Expr := (Expr.pi e4907 e4917)
private abbrev e4919 : Expr := (Expr.pi e4904 e4918)
private abbrev e8253 : Expr := (Expr.app e1376 e2423)
private abbrev e8314 : Expr := (Expr.app e7704 e738)
private abbrev e8315 : Expr := (Expr.app e8314 e4910)
private abbrev e8316 : Expr := (Expr.pi e7733 e8315)
private abbrev e8317 : Expr := (Expr.pi e4771 e8316)
private abbrev e8318 : Expr := (Expr.pi e51 e8317)
private abbrev e8319 : Expr := (Expr.pi e4771 e7733)
private abbrev e8320 : Expr := (Expr.pi e51 e8319)
private abbrev e8321 : Expr := (Expr.pi e8318 e8320)
private abbrev e8322 : Expr := (Expr.pi e7706 e8321)
private abbrev e8274 : Expr := (Expr.app e8253 e7704)
private abbrev e8275 : Expr := (Expr.app e8274 e8088)
private abbrev e8323 : Expr := (Expr.app e4765 e3135)
private abbrev e8343 : Expr := (Expr.pi e8323 e3)
private abbrev e8324 : Expr := (Expr.app e7704 e3135)
private abbrev e8335 : Expr := (Expr.fvar 6 e8323)
private abbrev e8336 : Expr := (Expr.app e8324 e8335)
private abbrev e8325 : Expr := (Expr.app e8324 e1)
private abbrev e8348 : Expr := (Expr.app e4921 e3135)
private abbrev e8349 : Expr := (Expr.app e8348 e2)
private abbrev e3137 : Expr := (Expr.app e57 e3135)
private abbrev e8350 : Expr := (Expr.app e7704 e3137)
private abbrev e8351 : Expr := (Expr.app e4908 e3135)
private abbrev e8352 : Expr := (Expr.app e8351 e15)
private abbrev e8353 : Expr := (Expr.app e8350 e8352)
private abbrev e8354 : Expr := (Expr.pi e8349 e8353)
private abbrev e8355 : Expr := (Expr.pi e8325 e8354)
private abbrev e8356 : Expr := (Expr.pi e8323 e8355)
private abbrev e8326 : Expr := (Expr.app e8090 e3135)
private abbrev e8357 : Expr := (Expr.app e8348 e8335)
private abbrev e8358 : Expr := (Expr.app e8351 e8335)
private abbrev e8359 : Expr := (Expr.app e8350 e8358)
private abbrev e8360 : Expr := (Expr.pi e8357 e8359)
private abbrev e8361 : Expr := (Expr.pi e8336 e8360)
private abbrev e8337 : Expr := (Expr.app e8326 e8335)
private abbrev e8344 : Expr := (Expr.fvar 7 e8336)
private abbrev e8345 : Expr := (Expr.app e8337 e8344)
private abbrev e8362 : Expr := (Expr.pi e8325 e8349)
private abbrev e8363 : Expr := (Expr.pi e8323 e8362)
private abbrev e8329 : Expr := (Expr.app e8252 e3135)
private abbrev e8364 : Expr := (Expr.pi e8336 e8357)
private abbrev e8339 : Expr := (Expr.app e8329 e8335)
private abbrev e8346 : Expr := (Expr.app e8339 e8344)
private abbrev e8347 : Expr := (Expr.app e8345 e8346)
private abbrev e8365 : Expr := (Expr.pi e8336 e8359)
private abbrev e8338 : Expr := (Expr.app e8337 e1)
private abbrev e8340 : Expr := (Expr.app e8339 e1)
private abbrev e8341 : Expr := (Expr.app e8338 e8340)
private abbrev e8342 : Expr := (Expr.lam e8336 e8341)
private abbrev e8366 : Expr := (Expr.app e8351 e2)
private abbrev e8367 : Expr := (Expr.app e8350 e8366)
private abbrev e8368 : Expr := (Expr.pi e8325 e8367)
private abbrev e8369 : Expr := (Expr.pi e8323 e8368)
private abbrev e8327 : Expr := (Expr.app e8326 e2)
private abbrev e8328 : Expr := (Expr.app e8327 e1)
private abbrev e8330 : Expr := (Expr.app e8329 e2)
private abbrev e8331 : Expr := (Expr.app e8330 e1)
private abbrev e8332 : Expr := (Expr.app e8328 e8331)
private abbrev e8333 : Expr := (Expr.lam e8325 e8332)
private abbrev e8334 : Expr := (Expr.lam e8323 e8333)
private abbrev e8276 : Expr := (Expr.app e8090 e15)
private abbrev e8277 : Expr := (Expr.app e8276 e2)
private abbrev e8278 : Expr := (Expr.app e8277 e1)
private abbrev e8303 : Expr := (Expr.app e8252 e15)
private abbrev e8304 : Expr := (Expr.app e8303 e2)
private abbrev e8305 : Expr := (Expr.app e8304 e1)
private abbrev e8306 : Expr := (Expr.app e8278 e8305)
private abbrev e8307 : Expr := (Expr.lam e7733 e8306)
private abbrev e8308 : Expr := (Expr.lam e4771 e8307)
private abbrev e8309 : Expr := (Expr.lam e51 e8308)
private abbrev e8310 : Expr := (Expr.app e8275 e8309)
private abbrev e8370 : Expr := (Expr.pi e4937 e7743)
private abbrev e8311 : Expr := (Expr.app e8310 e3013)
private abbrev e8312 : Expr := (Expr.app e8311 e4946)
private abbrev e8313 : Expr := (Expr.app e8302 e8312)
private abbrev e8290 : Expr := (Expr.app e1 e3013)
private abbrev e8297 : Expr := (Expr.app e8290 e4946)
private abbrev e1389 : Expr := (Expr.app e894 e1)
private abbrev e8279 : Expr := (Expr.app e8278 e1389)
private abbrev e8280 : Expr := (Expr.lam e7733 e8279)
private abbrev e8281 : Expr := (Expr.lam e4771 e8280)
private abbrev e8282 : Expr := (Expr.lam e51 e8281)
private abbrev e8283 : Expr := (Expr.app e8275 e8282)
private abbrev e8292 : Expr := (Expr.app e8283 e3013)
private abbrev e8298 : Expr := (Expr.app e8292 e4946)
private abbrev e8299 : Expr := (Expr.app e8297 e8298)
private abbrev e8300 : Expr := (Expr.lam e8242 e8299)
private abbrev e8291 : Expr := (Expr.app e8290 e2)
private abbrev e8293 : Expr := (Expr.app e8292 e2)
private abbrev e8294 : Expr := (Expr.app e8291 e8293)
private abbrev e8295 : Expr := (Expr.lam e8242 e8294)
private abbrev e8296 : Expr := (Expr.lam e4937 e8295)
private abbrev e599 : Expr := (Expr.app e1 e15)
private abbrev e933 : Expr := (Expr.app e599 e2)
private abbrev e8284 : Expr := (Expr.app e8283 e15)
private abbrev e8285 : Expr := (Expr.app e8284 e2)
private abbrev e8286 : Expr := (Expr.app e933 e8285)
private abbrev e8287 : Expr := (Expr.lam e8242 e8286)
private abbrev e8288 : Expr := (Expr.lam e4771 e8287)
private abbrev e8289 : Expr := (Expr.lam e51 e8288)
private abbrev e8254 : Expr := (Expr.app e7699 e26)
private abbrev e8255 : Expr := (Expr.app e8253 e8254)
private abbrev e8256 : Expr := (Expr.app e8055 e26)
private abbrev e8257 : Expr := (Expr.app e8255 e8256)
private abbrev e8075 : Expr := (Expr.app e7699 e210)
private abbrev e8076 : Expr := (Expr.app e8075 e2)
private abbrev e8077 : Expr := (Expr.app e8076 e1)
private abbrev e219 : Expr := (Expr.bvar 6)
private abbrev e8258 : Expr := (Expr.app e8063 e219)
private abbrev e8259 : Expr := (Expr.app e8258 e15)
private abbrev e8260 : Expr := (Expr.app e8259 e2)
private abbrev e8261 : Expr := (Expr.app e8260 e1)
private abbrev e8262 : Expr := (Expr.app e8261 e1389)
private abbrev e8263 : Expr := (Expr.lam e8077 e8262)
private abbrev e8264 : Expr := (Expr.lam e4771 e8263)
private abbrev e8265 : Expr := (Expr.lam e51 e8264)
private abbrev e8266 : Expr := (Expr.app e8257 e8265)
private abbrev e8267 : Expr := (Expr.app e8266 e15)
private abbrev e8268 : Expr := (Expr.app e8267 e2)
private abbrev e8269 : Expr := (Expr.app e933 e8268)
private abbrev e8270 : Expr := (Expr.lam e8235 e8269)
private abbrev e8271 : Expr := (Expr.lam e4771 e8270)
private abbrev e8272 : Expr := (Expr.lam e51 e8271)
private abbrev e8273 : Expr := (Expr.lam e4904 e8272)
private abbrev e1377 : Expr := (Expr.app e1376 e27)
private abbrev e1378 : Expr := (Expr.app e1295 e27)
private abbrev e1379 : Expr := (Expr.app e1378 e26)
private abbrev e1380 : Expr := (Expr.app e1377 e1379)
private abbrev e1381 : Expr := (Expr.app e1323 e27)
private abbrev e1382 : Expr := (Expr.app e1381 e26)
private abbrev e1383 : Expr := (Expr.app e1380 e1382)
private abbrev e1353 : Expr := (Expr.app e720 e210)
private abbrev e1354 : Expr := (Expr.app e1353 e1)
private abbrev e1355 : Expr := (Expr.app e1295 e219)
private abbrev e1356 : Expr := (Expr.app e1355 e210)
private abbrev e1357 : Expr := (Expr.app e1356 e2)
private abbrev e1358 : Expr := (Expr.app e1357 e1)
private abbrev e214 : Expr := (Expr.bvar 7)
private abbrev e1384 : Expr := (Expr.app e1340 e214)
private abbrev e1385 : Expr := (Expr.app e1384 e219)
private abbrev e1386 : Expr := (Expr.app e1385 e15)
private abbrev e1387 : Expr := (Expr.app e1386 e2)
private abbrev e1388 : Expr := (Expr.app e1387 e1)
private abbrev e1390 : Expr := (Expr.app e1388 e1389)
private abbrev e1391 : Expr := (Expr.lam e1358 e1390)
private abbrev e1392 : Expr := (Expr.lam e1354 e1391)
private abbrev e1393 : Expr := (Expr.lam e51 e1392)
private abbrev e1394 : Expr := (Expr.app e1383 e1393)
private abbrev e1395 : Expr := (Expr.app e1394 e15)
private abbrev e1396 : Expr := (Expr.app e1395 e2)
private abbrev e1397 : Expr := (Expr.app e933 e1396)
private abbrev e1398 : Expr := (Expr.lam e1370 e1397)
private abbrev e1399 : Expr := (Expr.lam e1290 e1398)
private abbrev e1400 : Expr := (Expr.lam e51 e1399)
private abbrev e1401 : Expr := (Expr.lam e732 e1400)
private abbrev e1402 : Expr := (Expr.lam e51 e1401)

structure Reads (G : Context) : Prop where
  c7 : G.1.constType 0 0 e39 0
  c63 : G.1.constType 65 0 e719 0
  c66 : G.1.constType 68 0 e756 0
  c96 : G.1.constType 959 0 e1294 0
  c97 : G.1.constType 960 0 e1301 0
  c98 : G.1.constType 961 0 e1317 0

private theorem h17 (s : Reads G) : Core.Check G.1 G.2 e3 e39 :=
  baseFull (.check_sort Level.zero ⟨by decide, by decide⟩)

private theorem h866 (s : Reads G) : Core.Check G.1 G.2 e51 e39 :=
  baseFull (.check_const 0 0 0 [] e39 e39 rfl s.c7 (by lv) ⟨by decide, by decide⟩)

private theorem h904 (s : Reads G) : Core.Check G.1 G.2 e2434 e51 :=
  baseFull (.check_fvar 1 e51 ⟨by decide, by decide⟩)

private theorem h3295 (s : Reads G) : Core.Check G.1 G.2 e3013 e51 :=
  baseFull (.check_fvar 2 e51 ⟨by decide, by decide⟩)

private theorem h3540 (s : Reads G) : Core.Check G.1 G.2 e3135 e51 :=
  baseFull (.check_fvar 5 e51 ⟨by decide, by decide⟩)

private theorem h3868 (s : Reads G) : Core.Check G.1 G.2 e2423 e51 :=
  baseFull (.check_fvar 0 e51 ⟨by decide, by decide⟩)

private theorem h9050 (s : Reads G) : Core.Check G.1 G.2 e720 e719 :=
  baseFull (.check_const 65 0 0 [] e719 e719 rfl s.c63 (by lv) ⟨by decide, by decide⟩)

private theorem h9051 (s : Reads G) : Core.Check G.1 G.2 e4765 e718 :=
  baseFull (.check_app e720 e2423 e719 e51 e718 e51 e718 (h9050 s) (.inl rfl) (h3868 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2423] rfl e718 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9093 (s : Reads G) : Core.Check G.1 G.2 e4775 e3 :=
  baseFull (.check_app e4765 e2434 e718 e51 e3 e51 e3 (h9051 s) (.inl rfl) (h904 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2434] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9497 (s : Reads G) : Core.Check G.1 G.2 e4920 e39 :=
  baseFull (.check_pi e4775 e3 e3 e3 e39 2 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4778] rfl e3 0 (by decide)) (h9093 s) (.inl rfl) (h17 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h9498 (s : Reads G) : Core.Check G.1 G.2 e4904 e39 :=
  baseFull (.check_pi e51 e4903 e4920 e39 e39 1 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e2434] rfl e4903 0 (by decide)) (h866 s) (.inl rfl) (h9497 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h9530 (s : Reads G) : Core.Check G.1 G.2 e4921 e4904 :=
  baseFull (.check_fvar 1 e4904 ⟨by decide, by decide⟩)

private theorem h9561 (s : Reads G) : Core.Check G.1 G.2 e4937 e3 :=
  baseFull (.check_app e4765 e3013 e718 e51 e3 e51 e3 (h9051 s) (.inl rfl) (h3295 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3013] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9574 (s : Reads G) : Core.Check G.1 G.2 e4938 e4951 :=
  baseFull (.check_app e4921 e3013 e4904 e51 e4903 e51 e4951 (h9530 s) (.inl rfl) (h3295 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3013] rfl e4903 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9575 (s : Reads G) : Core.Check G.1 G.2 e4946 e4937 :=
  baseFull (.check_fvar 3 e4937 ⟨by decide, by decide⟩)

private theorem h9577 (s : Reads G) : Core.Check G.1 G.2 e4947 e3 :=
  baseFull (.check_app e4938 e4946 e4951 e4937 e3 e4937 e3 (h9574 s) (.inl rfl) (h9575 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4946] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17714 (s : Reads G) : Core.Check G.1 G.2 e1295 e1294 :=
  baseFull (.check_const 959 0 0 [] e1294 e1294 rfl s.c96 (by lv) ⟨by decide, by decide⟩)

private theorem h17715 (s : Reads G) : Core.Check G.1 G.2 e7699 e7673 :=
  baseFull (.check_app e1295 e2423 e1294 e51 e1293 e51 e7673 (h17714 s) (.inl rfl) (h3868 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2423] rfl e1293 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17716 (s : Reads G) : Core.Check G.1 G.2 e7704 e4904 :=
  baseFull (.check_app e7699 e4921 e7673 e4904 e4904 e4904 e4904 (h17715 s) (.inl rfl) (h9530 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4921] rfl e4904 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17845 (s : Reads G) : Core.Check G.1 G.2 e7742 e4951 :=
  baseFull (.check_app e7704 e3013 e4904 e51 e4903 e51 e4951 (h17716 s) (.inl rfl) (h3295 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3013] rfl e4903 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17846 (s : Reads G) : Core.Check G.1 G.2 e7751 e3 :=
  baseFull (.check_app e7742 e4946 e4951 e4937 e3 e4937 e3 (h17845 s) (.inl rfl) (h9575 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4946] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18831 (s : Reads G) : Core.Check G.1 G.2 e1323 e1301 :=
  baseFull (.check_const 960 0 0 [] e1301 e1301 rfl s.c97 (by lv) ⟨by decide, by decide⟩)

private theorem h18832 (s : Reads G) : Core.Check G.1 G.2 e8055 e7703 :=
  baseFull (.check_app e1323 e2423 e1301 e51 e1300 e51 e7703 (h18831 s) (.inl rfl) (h3868 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2423] rfl e1300 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18833 (s : Reads G) : Core.Check G.1 G.2 e8088 e7706 :=
  baseFull (.check_app e8055 e4921 e7703 e4904 e7702 e4904 e7706 (h18832 s) (.inl rfl) (h9530 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4921] rfl e7702 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18966 (s : Reads G) : Core.Check G.1 G.2 e1340 e1317 :=
  baseFull (.check_const 961 0 0 [] e1317 e1317 rfl s.c98 (by lv) ⟨by decide, by decide⟩)

private theorem h18967 (s : Reads G) : Core.Check G.1 G.2 e8063 e7731 :=
  baseFull (.check_app e1340 e2423 e1317 e51 e1316 e51 e7731 (h18966 s) (.inl rfl) (h3868 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2423] rfl e1316 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18968 (s : Reads G) : Core.Check G.1 G.2 e8090 e7741 :=
  baseFull (.check_app e8063 e4921 e7731 e4904 e7730 e4904 e7741 (h18967 s) (.inl rfl) (h9530 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4921] rfl e7730 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19513 (s : Reads G) : Core.Check G.1 G.2 e8251 e3 :=
  baseFull (.check_pi e7751 e4947 e4947 e3 e3 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e7755] rfl e4947 0 (by decide)) (h17846 s) (.inl rfl) (h9577 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h19514 (s : Reads G) : Core.Check G.1 G.2 e8250 e3 :=
  baseFull (.check_pi e4937 e8249 e8251 e3 e3 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e4946] rfl e8249 0 (by decide)) (h9561 s) (.inl rfl) (h19513 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h19515 (s : Reads G) : Core.Check G.1 G.2 e8242 e3 :=
  baseFull (.check_pi e51 e8241 e8250 e39 e3 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e3013] rfl e8241 0 (by decide)) (h866 s) (.inl rfl) (h19514 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h19517 (s : Reads G) : Core.Check G.1 G.2 e8248 e3 :=
  baseFull (.check_pi e8242 e4947 e4947 e3 e3 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8252] rfl e4947 0 (by decide)) (h19515 s) (.inl rfl) (h9577 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h19518 (s : Reads G) : Core.Check G.1 G.2 e8247 e3 :=
  baseFull (.check_pi e4937 e8246 e8248 e3 e3 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e4946] rfl e8246 0 (by decide)) (h9561 s) (.inl rfl) (h19517 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h19519 (s : Reads G) : Core.Check G.1 G.2 e8245 e3 :=
  baseFull (.check_pi e51 e8244 e8247 e39 e3 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e3013] rfl e8244 0 (by decide)) (h866 s) (.inl rfl) (h19518 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h19520 (s : Reads G) : Core.Check G.1 G.2 e8239 e3 :=
  baseFull (.check_pi e4904 e8238 e8245 e39 e3 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4921] rfl e8238 0 (by decide)) (h9498 s) (.inl rfl) (h19519 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h19521 (s : Reads G) : Core.Check G.1 G.2 e1375 e3 :=
  baseFull (.check_pi e51 e1374 e8239 e39 e3 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e2423] rfl e1374 0 (by decide)) (h866 s) (.inl rfl) (h19520 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h19629 (s : Reads G) : Core.Check G.1 G.2 e8252 e8242 :=
  baseFull (.check_fvar 4 e8242 ⟨by decide, by decide⟩)

private theorem h19630 (s : Reads G) : Core.Check G.1 G.2 e8301 e8250 :=
  baseFull (.check_app e8252 e3013 e8242 e51 e8241 e51 e8250 (h19629 s) (.inl rfl) (h3295 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3013] rfl e8241 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19631 (s : Reads G) : Core.Check G.1 G.2 e8302 e8251 :=
  baseFull (.check_app e8301 e4946 e8250 e4937 e8249 e4937 e8251 (h19630 s) (.inl rfl) (h9575 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4946] rfl e8249 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19632 (s : Reads G) : Core.Check G.1 G.2 e1376 e756 :=
  baseFull (.check_const 68 0 0 [] e756 e756 rfl s.c66 (by lv) ⟨by decide, by decide⟩)

private theorem h19633 (s : Reads G) : Core.Check G.1 G.2 e8253 e4919 :=
  baseFull (.check_app e1376 e2423 e756 e51 e755 e51 e4919 (h19632 s) (.inl rfl) (h3868 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2423] rfl e755 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19665 (s : Reads G) : Core.Check G.1 G.2 e8274 e8322 :=
  baseFull (.check_app e8253 e7704 e4919 e4904 e4918 e4904 e8322 (h19633 s) (.inl rfl) (h17716 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7704] rfl e4918 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19667 (s : Reads G) : Core.Check G.1 G.2 e8275 e8321 :=
  baseFull (.check_app e8274 e8088 e8322 e7706 e8321 e7706 e8321 (h19665 s) (.inl rfl) (h18833 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8088] rfl e8321 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19690 (s : Reads G) : Core.Check G.1 G.2 e8323 e3 :=
  baseFull (.check_app e4765 e3135 e718 e51 e3 e51 e3 (h9051 s) (.inl rfl) (h3540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3135] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19707 (s : Reads G) : Core.Check G.1 G.2 e8324 e8343 :=
  baseFull (.check_app e7704 e3135 e4904 e51 e4903 e51 e8343 (h17716 s) (.inl rfl) (h3540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3135] rfl e4903 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19708 (s : Reads G) : Core.Check G.1 G.2 e8335 e8323 :=
  baseFull (.check_fvar 6 e8323 ⟨by decide, by decide⟩)

private theorem h19710 (s : Reads G) : Core.Check G.1 G.2 e8336 e3 :=
  baseFull (.check_app e8324 e8335 e8343 e8323 e3 e8323 e3 (h19707 s) (.inl rfl) (h19708 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8335] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19734 (s : Reads G) : Core.Check G.1 G.2 e8326 e8356 :=
  baseFull (.check_app e8090 e3135 e7741 e51 e7740 e51 e8356 (h18968 s) (.inl rfl) (h3540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3135] rfl e7740 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19744 (s : Reads G) : Core.Check G.1 G.2 e8337 e8361 :=
  baseFull (.check_app e8326 e8335 e8356 e8323 e8355 e8323 e8361 (h19734 s) (.inl rfl) (h19708 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8335] rfl e8355 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19745 (s : Reads G) : Core.Check G.1 G.2 e8344 e8336 :=
  baseFull (.check_fvar 7 e8336 ⟨by decide, by decide⟩)

private theorem h19747 (s : Reads G) : Core.Check G.1 G.2 e8345 e8360 :=
  baseFull (.check_app e8337 e8344 e8361 e8336 e8360 e8336 e8360 (h19744 s) (.inl rfl) (h19745 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8344] rfl e8360 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19750 (s : Reads G) : Core.Check G.1 G.2 e8329 e8363 :=
  baseFull (.check_app e8252 e3135 e8242 e51 e8241 e51 e8363 (h19629 s) (.inl rfl) (h3540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3135] rfl e8241 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19752 (s : Reads G) : Core.Check G.1 G.2 e8339 e8364 :=
  baseFull (.check_app e8329 e8335 e8363 e8323 e8362 e8323 e8364 (h19750 s) (.inl rfl) (h19708 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8335] rfl e8362 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19754 (s : Reads G) : Core.Check G.1 G.2 e8346 e8357 :=
  baseFull (.check_app e8339 e8344 e8364 e8336 e8357 e8336 e8357 (h19752 s) (.inl rfl) (h19745 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8344] rfl e8357 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19756 (s : Reads G) : Core.Check G.1 G.2 e8347 e8359 :=
  baseFull (.check_app e8345 e8346 e8360 e8357 e8359 e8357 e8359 (h19747 s) (.inl rfl) (h19754 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8346] rfl e8359 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19758 (s : Reads G) : Core.Check G.1 G.2 e8342 e8365 :=
  baseFull (.check_lam e8336 e8341 e8347 e8359 e8359 e3 7 Level.zero (by decide) (by exact plugCorrect [e8344] rfl e8341 0 (by decide)) (h19710 s) (.inl rfl) (h19756 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h19768 (s : Reads G) : Core.Check G.1 G.2 e8334 e8369 :=
  baseFull (.check_lam e8323 e8333 e8342 e8365 e8368 e3 6 Level.zero (by decide) (by exact plugCorrect [e8335] rfl e8333 0 (by decide)) (h19690 s) (.inl rfl) (h19758 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h19788 (s : Reads G) : Core.Check G.1 G.2 e8309 e8318 :=
  baseFull (.check_lam e51 e8308 e8334 e8369 e8317 e39 5 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e3135] rfl e8308 0 (by decide)) (h866 s) (.inl rfl) (h19768 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h19790 (s : Reads G) : Core.Check G.1 G.2 e8310 e8320 :=
  baseFull (.check_app e8275 e8309 e8321 e8318 e8320 e8318 e8320 (h19667 s) (.inl rfl) (h19788 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8309] rfl e8320 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19792 (s : Reads G) : Core.Check G.1 G.2 e8311 e8370 :=
  baseFull (.check_app e8310 e3013 e8320 e51 e8319 e51 e8370 (h19790 s) (.inl rfl) (h3295 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3013] rfl e8319 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19793 (s : Reads G) : Core.Check G.1 G.2 e8312 e7751 :=
  baseFull (.check_app e8311 e4946 e8370 e4937 e7743 e4937 e7751 (h19792 s) (.inl rfl) (h9575 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4946] rfl e7743 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19795 (s : Reads G) : Core.Check G.1 G.2 e8313 e4947 :=
  baseFull (.check_app e8302 e8312 e8251 e7751 e4947 e7751 e4947 (h19631 s) (.inl rfl) (h19793 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8312] rfl e4947 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19797 (s : Reads G) : Core.Check G.1 G.2 e8300 e8248 :=
  baseFull (.check_lam e8242 e8299 e8313 e4947 e4947 e3 4 Level.zero (by decide) (by exact plugCorrect [e8252] rfl e8299 0 (by decide)) (h19515 s) (.inl rfl) (h19795 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h19803 (s : Reads G) : Core.Check G.1 G.2 e8296 e8247 :=
  baseFull (.check_lam e4937 e8295 e8300 e8248 e8246 e3 3 Level.zero (by decide) (by exact plugCorrect [e4946] rfl e8295 0 (by decide)) (h9561 s) (.inl rfl) (h19797 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h19813 (s : Reads G) : Core.Check G.1 G.2 e8289 e8245 :=
  baseFull (.check_lam e51 e8288 e8296 e8247 e8244 e39 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e3013] rfl e8288 0 (by decide)) (h866 s) (.inl rfl) (h19803 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h19841 (s : Reads G) : Core.Check G.1 G.2 e8273 e8239 :=
  baseFull (.check_lam e4904 e8272 e8289 e8245 e8238 e39 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4921] rfl e8272 0 (by decide)) (h9498 s) (.inl rfl) (h19813 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h19879 (s : Reads G) : Core.Check G.1 G.2 e1402 e1375 :=
  baseFull (.check_lam e51 e1401 e8273 e8239 e1374 e39 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e2423] rfl e1401 0 (by decide)) (h866 s) (.inl rfl) (h19841 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e1375
def declValue : Expr := e1402
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le") "brecOn"),0,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h19521 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h19879 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 65 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le")
  | 959 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le") "below")
  | 960 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le") "below") "refl")
  | 961 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le") "below") "step")
  | 68 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le") "rec")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .thmDecl cv v => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 962).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 962)) := by decide

end VLean.TermAdmission.NatProofNatLeBrecOn

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofNatLeBelowCasesOn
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


private abbrev e39 : Expr := (Expr.sort (Level.succ Level.zero))
private abbrev e51 : Expr := (Expr.const 0 [])
private abbrev e52 : Expr := (Expr.pi e51 e51)
private abbrev e3 : Expr := (Expr.sort Level.zero)
private abbrev e718 : Expr := (Expr.pi e51 e3)
private abbrev e719 : Expr := (Expr.pi e51 e718)
private abbrev e720 : Expr := (Expr.const 65 [])
private abbrev e1 : Expr := (Expr.bvar 0)
private abbrev e721 : Expr := (Expr.app e720 e1)
private abbrev e722 : Expr := (Expr.app e721 e1)
private abbrev e723 : Expr := (Expr.pi e51 e722)
private abbrev e2 : Expr := (Expr.bvar 1)
private abbrev e724 : Expr := (Expr.app e720 e2)
private abbrev e725 : Expr := (Expr.app e724 e1)
private abbrev e15 : Expr := (Expr.bvar 2)
private abbrev e726 : Expr := (Expr.app e720 e15)
private abbrev e57 : Expr := (Expr.const 2 [])
private abbrev e58 : Expr := (Expr.app e57 e2)
private abbrev e727 : Expr := (Expr.app e726 e58)
private abbrev e728 : Expr := (Expr.pi e725 e727)
private abbrev e729 : Expr := (Expr.pi e51 e728)
private abbrev e730 : Expr := (Expr.pi e51 e729)
private abbrev e731 : Expr := (Expr.pi e725 e3)
private abbrev e732 : Expr := (Expr.pi e51 e731)
private abbrev e1290 : Expr := (Expr.app e726 e1)
private abbrev e1291 : Expr := (Expr.pi e1290 e3)
private abbrev e1292 : Expr := (Expr.pi e51 e1291)
private abbrev e1293 : Expr := (Expr.pi e732 e1292)
private abbrev e1294 : Expr := (Expr.pi e51 e1293)
private abbrev e1295 : Expr := (Expr.const 959 [])
private abbrev e1296 : Expr := (Expr.app e1295 e2)
private abbrev e1297 : Expr := (Expr.app e1296 e1)
private abbrev e1298 : Expr := (Expr.app e1297 e2)
private abbrev e733 : Expr := (Expr.const 66 [])
private abbrev e734 : Expr := (Expr.app e733 e2)
private abbrev e1299 : Expr := (Expr.app e1298 e734)
private abbrev e1300 : Expr := (Expr.pi e732 e1299)
private abbrev e1301 : Expr := (Expr.pi e51 e1300)
private abbrev e26 : Expr := (Expr.bvar 3)
private abbrev e1302 : Expr := (Expr.app e1295 e26)
private abbrev e1303 : Expr := (Expr.app e1302 e15)
private abbrev e1304 : Expr := (Expr.app e1303 e2)
private abbrev e1305 : Expr := (Expr.app e1304 e1)
private abbrev e184 : Expr := (Expr.app e26 e15)
private abbrev e894 : Expr := (Expr.app e184 e2)
private abbrev e210 : Expr := (Expr.bvar 5)
private abbrev e1306 : Expr := (Expr.app e1295 e210)
private abbrev e27 : Expr := (Expr.bvar 4)
private abbrev e1307 : Expr := (Expr.app e1306 e27)
private abbrev e1159 : Expr := (Expr.app e57 e26)
private abbrev e1308 : Expr := (Expr.app e1307 e1159)
private abbrev e740 : Expr := (Expr.const 67 [])
private abbrev e741 : Expr := (Expr.app e740 e210)
private abbrev e1309 : Expr := (Expr.app e741 e26)
private abbrev e1310 : Expr := (Expr.app e1309 e15)
private abbrev e1311 : Expr := (Expr.app e1308 e1310)
private abbrev e1312 : Expr := (Expr.pi e894 e1311)
private abbrev e1313 : Expr := (Expr.pi e1305 e1312)
private abbrev e1314 : Expr := (Expr.pi e1290 e1313)
private abbrev e1315 : Expr := (Expr.pi e51 e1314)
private abbrev e1316 : Expr := (Expr.pi e732 e1315)
private abbrev e1317 : Expr := (Expr.pi e51 e1316)
private abbrev e1318 : Expr := (Expr.pi e1305 e3)
private abbrev e1319 : Expr := (Expr.pi e1290 e1318)
private abbrev e1320 : Expr := (Expr.pi e51 e1319)
private abbrev e599 : Expr := (Expr.app e1 e15)
private abbrev e1321 : Expr := (Expr.app e733 e15)
private abbrev e1322 : Expr := (Expr.app e599 e1321)
private abbrev e1323 : Expr := (Expr.const 960 [])
private abbrev e1324 : Expr := (Expr.app e1323 e15)
private abbrev e1325 : Expr := (Expr.app e1324 e2)
private abbrev e1326 : Expr := (Expr.app e1322 e1325)
private abbrev e748 : Expr := (Expr.app e720 e27)
private abbrev e749 : Expr := (Expr.app e748 e1)
private abbrev e1327 : Expr := (Expr.app e1307 e2)
private abbrev e1328 : Expr := (Expr.app e1327 e1)
private abbrev e1329 : Expr := (Expr.app e210 e15)
private abbrev e1330 : Expr := (Expr.app e1329 e2)
private abbrev e1331 : Expr := (Expr.app e210 e26)
private abbrev e1332 : Expr := (Expr.app e1331 e15)
private abbrev e1333 : Expr := (Expr.app e1332 e2)
private abbrev e219 : Expr := (Expr.bvar 6)
private abbrev e1334 : Expr := (Expr.app e57 e27)
private abbrev e1335 : Expr := (Expr.app e219 e1334)
private abbrev e246 : Expr := (Expr.bvar 8)
private abbrev e1336 : Expr := (Expr.app e740 e246)
private abbrev e1337 : Expr := (Expr.app e1336 e27)
private abbrev e1338 : Expr := (Expr.app e1337 e26)
private abbrev e1339 : Expr := (Expr.app e1335 e1338)
private abbrev e1340 : Expr := (Expr.const 961 [])
private abbrev e1341 : Expr := (Expr.app e1340 e246)
private abbrev e214 : Expr := (Expr.bvar 7)
private abbrev e1342 : Expr := (Expr.app e1341 e214)
private abbrev e1343 : Expr := (Expr.app e1342 e27)
private abbrev e1344 : Expr := (Expr.app e1343 e26)
private abbrev e1345 : Expr := (Expr.app e1344 e15)
private abbrev e1346 : Expr := (Expr.app e1345 e2)
private abbrev e1347 : Expr := (Expr.app e1339 e1346)
private abbrev e1348 : Expr := (Expr.pi e1333 e1347)
private abbrev e1349 : Expr := (Expr.pi e1330 e1348)
private abbrev e1350 : Expr := (Expr.pi e1328 e1349)
private abbrev e1351 : Expr := (Expr.pi e749 e1350)
private abbrev e1352 : Expr := (Expr.pi e51 e1351)
private abbrev e1353 : Expr := (Expr.app e720 e210)
private abbrev e1354 : Expr := (Expr.app e1353 e1)
private abbrev e1355 : Expr := (Expr.app e1295 e219)
private abbrev e1356 : Expr := (Expr.app e1355 e210)
private abbrev e1357 : Expr := (Expr.app e1356 e2)
private abbrev e1358 : Expr := (Expr.app e1357 e1)
private abbrev e1359 : Expr := (Expr.app e1330 e1)
private abbrev e1360 : Expr := (Expr.pi e1358 e1359)
private abbrev e1361 : Expr := (Expr.pi e1354 e1360)
private abbrev e1362 : Expr := (Expr.pi e51 e1361)
private abbrev e1363 : Expr := (Expr.pi e1352 e1362)
private abbrev e1364 : Expr := (Expr.pi e1326 e1363)
private abbrev e1365 : Expr := (Expr.pi e1320 e1364)
private abbrev e1366 : Expr := (Expr.pi e732 e1365)
private abbrev e1367 : Expr := (Expr.pi e51 e1366)
private abbrev e2434 : Expr := (Expr.fvar 1 e51)
private abbrev e2818 : Expr := (Expr.fvar 3 e51)
private abbrev e2823 : Expr := (Expr.app e57 e2818)
private abbrev e3013 : Expr := (Expr.fvar 2 e51)
private abbrev e3154 : Expr := (Expr.fvar 8 e51)
private abbrev e2423 : Expr := (Expr.fvar 0 e51)
private abbrev e4765 : Expr := (Expr.app e720 e2423)
private abbrev e4775 : Expr := (Expr.app e4765 e2434)
private abbrev e4920 : Expr := (Expr.pi e4775 e3)
private abbrev e4778 : Expr := (Expr.fvar 2 e4775)
private abbrev e4771 : Expr := (Expr.app e4765 e1)
private abbrev e4903 : Expr := (Expr.pi e4771 e3)
private abbrev e4904 : Expr := (Expr.pi e51 e4903)
private abbrev e4921 : Expr := (Expr.fvar 1 e4904)
private abbrev e4766 : Expr := (Expr.app e4765 e2423)
private abbrev e4906 : Expr := (Expr.app e733 e2423)
private abbrev e4937 : Expr := (Expr.app e4765 e3013)
private abbrev e4946 : Expr := (Expr.fvar 3 e4937)
private abbrev e4772 : Expr := (Expr.app e4765 e58)
private abbrev e4773 : Expr := (Expr.pi e4771 e4772)
private abbrev e4774 : Expr := (Expr.pi e51 e4773)
private abbrev e4908 : Expr := (Expr.app e740 e2423)
private abbrev e7673 : Expr := (Expr.pi e4904 e4904)
private abbrev e7699 : Expr := (Expr.app e1295 e2423)
private abbrev e7704 : Expr := (Expr.app e7699 e4921)
private abbrev e4951 : Expr := (Expr.pi e4937 e3)
private abbrev e7742 : Expr := (Expr.app e7704 e3013)
private abbrev e7751 : Expr := (Expr.app e7742 e4946)
private abbrev e8109 : Expr := (Expr.pi e7751 e3)
private abbrev e7755 : Expr := (Expr.fvar 4 e7751)
private abbrev e7743 : Expr := (Expr.app e7742 e1)
private abbrev e8107 : Expr := (Expr.pi e7743 e3)
private abbrev e8108 : Expr := (Expr.pi e4937 e8107)
private abbrev e7732 : Expr := (Expr.app e7704 e2)
private abbrev e7733 : Expr := (Expr.app e7732 e1)
private abbrev e8085 : Expr := (Expr.pi e7733 e3)
private abbrev e8086 : Expr := (Expr.pi e4771 e8085)
private abbrev e8087 : Expr := (Expr.pi e51 e8086)
private abbrev e8110 : Expr := (Expr.fvar 2 e8087)
private abbrev e7705 : Expr := (Expr.app e7704 e2423)
private abbrev e8133 : Expr := (Expr.app e7705 e1)
private abbrev e8134 : Expr := (Expr.pi e8133 e3)
private abbrev e8135 : Expr := (Expr.pi e4766 e8134)
private abbrev e8111 : Expr := (Expr.app e8110 e2423)
private abbrev e7706 : Expr := (Expr.app e7705 e4906)
private abbrev e8136 : Expr := (Expr.pi e7706 e3)
private abbrev e8112 : Expr := (Expr.app e8111 e4906)
private abbrev e7700 : Expr := (Expr.app e7699 e1)
private abbrev e7701 : Expr := (Expr.app e7700 e2423)
private abbrev e7702 : Expr := (Expr.app e7701 e4906)
private abbrev e7703 : Expr := (Expr.pi e4904 e7702)
private abbrev e8055 : Expr := (Expr.app e1323 e2423)
private abbrev e8088 : Expr := (Expr.app e8055 e4921)
private abbrev e8113 : Expr := (Expr.app e8112 e8088)
private abbrev e8138 : Expr := (Expr.app e4765 e2818)
private abbrev e8173 : Expr := (Expr.pi e8138 e3)
private abbrev e8139 : Expr := (Expr.app e7704 e2818)
private abbrev e8159 : Expr := (Expr.fvar 4 e8138)
private abbrev e8160 : Expr := (Expr.app e8139 e8159)
private abbrev e8141 : Expr := (Expr.app e4921 e2818)
private abbrev e8161 : Expr := (Expr.app e8141 e8159)
private abbrev e8140 : Expr := (Expr.app e8139 e1)
private abbrev e8185 : Expr := (Expr.pi e8140 e3)
private abbrev e8186 : Expr := (Expr.pi e8138 e8185)
private abbrev e8143 : Expr := (Expr.app e8110 e2818)
private abbrev e8187 : Expr := (Expr.pi e8160 e3)
private abbrev e8162 : Expr := (Expr.app e8143 e8159)
private abbrev e8174 : Expr := (Expr.fvar 5 e8160)
private abbrev e8175 : Expr := (Expr.app e8162 e8174)
private abbrev e8189 : Expr := (Expr.app e4765 e2823)
private abbrev e8190 : Expr := (Expr.app e7704 e2823)
private abbrev e8191 : Expr := (Expr.app e8190 e1)
private abbrev e8192 : Expr := (Expr.pi e8191 e3)
private abbrev e8193 : Expr := (Expr.pi e8189 e8192)
private abbrev e8146 : Expr := (Expr.app e8110 e2823)
private abbrev e8194 : Expr := (Expr.pi e8138 e8189)
private abbrev e8147 : Expr := (Expr.app e4908 e2818)
private abbrev e8164 : Expr := (Expr.app e8147 e8159)
private abbrev e8195 : Expr := (Expr.app e8190 e8164)
private abbrev e8196 : Expr := (Expr.pi e8195 e3)
private abbrev e8165 : Expr := (Expr.app e8146 e8164)
private abbrev e7719 : Expr := (Expr.app e7699 e15)
private abbrev e7720 : Expr := (Expr.app e7719 e2)
private abbrev e7721 : Expr := (Expr.app e7720 e1)
private abbrev e7722 : Expr := (Expr.app e7699 e27)
private abbrev e7723 : Expr := (Expr.app e7722 e1159)
private abbrev e7724 : Expr := (Expr.app e4908 e26)
private abbrev e7725 : Expr := (Expr.app e7724 e15)
private abbrev e7726 : Expr := (Expr.app e7723 e7725)
private abbrev e7727 : Expr := (Expr.pi e894 e7726)
private abbrev e7728 : Expr := (Expr.pi e7721 e7727)
private abbrev e7729 : Expr := (Expr.pi e4771 e7728)
private abbrev e7730 : Expr := (Expr.pi e51 e7729)
private abbrev e7731 : Expr := (Expr.pi e4904 e7730)
private abbrev e8063 : Expr := (Expr.app e1340 e2423)
private abbrev e7734 : Expr := (Expr.app e4921 e15)
private abbrev e7735 : Expr := (Expr.app e7734 e2)
private abbrev e7736 : Expr := (Expr.app e7704 e1159)
private abbrev e7737 : Expr := (Expr.app e7736 e7725)
private abbrev e7738 : Expr := (Expr.pi e7735 e7737)
private abbrev e7739 : Expr := (Expr.pi e7733 e7738)
private abbrev e7740 : Expr := (Expr.pi e4771 e7739)
private abbrev e7741 : Expr := (Expr.pi e51 e7740)
private abbrev e8090 : Expr := (Expr.app e8063 e4921)
private abbrev e8142 : Expr := (Expr.app e8141 e2)
private abbrev e8197 : Expr := (Expr.app e8147 e15)
private abbrev e8198 : Expr := (Expr.app e8190 e8197)
private abbrev e8199 : Expr := (Expr.pi e8142 e8198)
private abbrev e8200 : Expr := (Expr.pi e8140 e8199)
private abbrev e8201 : Expr := (Expr.pi e8138 e8200)
private abbrev e8150 : Expr := (Expr.app e8090 e2818)
private abbrev e8202 : Expr := (Expr.pi e8161 e8195)
private abbrev e8203 : Expr := (Expr.pi e8160 e8202)
private abbrev e8166 : Expr := (Expr.app e8150 e8159)
private abbrev e8176 : Expr := (Expr.app e8166 e8174)
private abbrev e8181 : Expr := (Expr.fvar 6 e8161)
private abbrev e8182 : Expr := (Expr.app e8176 e8181)
private abbrev e8183 : Expr := (Expr.app e8165 e8182)
private abbrev e8455 : Expr := (Expr.app e8176 e1)
private abbrev e8456 : Expr := (Expr.app e8165 e8455)
private abbrev e8457 : Expr := (Expr.pi e8161 e8456)
private abbrev e8450 : Expr := (Expr.app e8166 e2)
private abbrev e8451 : Expr := (Expr.app e8450 e1)
private abbrev e8452 : Expr := (Expr.app e8165 e8451)
private abbrev e8453 : Expr := (Expr.pi e8161 e8452)
private abbrev e8454 : Expr := (Expr.pi e8160 e8453)
private abbrev e8442 : Expr := (Expr.app e8146 e8197)
private abbrev e8443 : Expr := (Expr.app e8150 e15)
private abbrev e8444 : Expr := (Expr.app e8443 e2)
private abbrev e8445 : Expr := (Expr.app e8444 e1)
private abbrev e8446 : Expr := (Expr.app e8442 e8445)
private abbrev e8447 : Expr := (Expr.pi e8142 e8446)
private abbrev e8448 : Expr := (Expr.pi e8140 e8447)
private abbrev e8449 : Expr := (Expr.pi e8138 e8448)
private abbrev e8414 : Expr := (Expr.app e8110 e1159)
private abbrev e8415 : Expr := (Expr.app e8414 e7725)
private abbrev e8399 : Expr := (Expr.app e8090 e26)
private abbrev e8400 : Expr := (Expr.app e8399 e15)
private abbrev e8401 : Expr := (Expr.app e8400 e2)
private abbrev e8402 : Expr := (Expr.app e8401 e1)
private abbrev e8416 : Expr := (Expr.app e8415 e8402)
private abbrev e8417 : Expr := (Expr.pi e7735 e8416)
private abbrev e8418 : Expr := (Expr.pi e7733 e8417)
private abbrev e8419 : Expr := (Expr.pi e4771 e8418)
private abbrev e8420 : Expr := (Expr.pi e51 e8419)
private abbrev e8439 : Expr := (Expr.pi e8420 e8175)
private abbrev e8458 : Expr := (Expr.fvar 6 e8420)
private abbrev e8440 : Expr := (Expr.pi e8113 e8439)
private abbrev e8441 : Expr := (Expr.fvar 6 e8113)
private abbrev e8435 : Expr := (Expr.app e8162 e15)
private abbrev e8436 : Expr := (Expr.pi e8420 e8435)
private abbrev e8437 : Expr := (Expr.pi e8113 e8436)
private abbrev e8438 : Expr := (Expr.pi e8160 e8437)
private abbrev e8429 : Expr := (Expr.app e8143 e26)
private abbrev e8430 : Expr := (Expr.app e8429 e15)
private abbrev e8431 : Expr := (Expr.pi e8420 e8430)
private abbrev e8432 : Expr := (Expr.pi e8113 e8431)
private abbrev e8433 : Expr := (Expr.pi e8140 e8432)
private abbrev e8434 : Expr := (Expr.pi e8138 e8433)
private abbrev e8421 : Expr := (Expr.app e8110 e27)
private abbrev e8422 : Expr := (Expr.app e8421 e26)
private abbrev e8423 : Expr := (Expr.app e8422 e15)
private abbrev e8424 : Expr := (Expr.pi e8420 e8423)
private abbrev e8425 : Expr := (Expr.pi e8113 e8424)
private abbrev e8426 : Expr := (Expr.pi e7733 e8425)
private abbrev e8427 : Expr := (Expr.pi e4771 e8426)
private abbrev e8428 : Expr := (Expr.pi e51 e8427)
private abbrev e8373 : Expr := (Expr.app e26 e2423)
private abbrev e8374 : Expr := (Expr.app e8373 e4906)
private abbrev e8398 : Expr := (Expr.app e8374 e8088)
private abbrev e1418 : Expr := (Expr.app e246 e1159)
private abbrev e8380 : Expr := (Expr.app e1418 e7725)
private abbrev e8403 : Expr := (Expr.app e8380 e8402)
private abbrev e8404 : Expr := (Expr.pi e7735 e8403)
private abbrev e8405 : Expr := (Expr.pi e7733 e8404)
private abbrev e8406 : Expr := (Expr.pi e4771 e8405)
private abbrev e8407 : Expr := (Expr.pi e51 e8406)
private abbrev e403 : Expr := (Expr.app e210 e27)
private abbrev e804 : Expr := (Expr.app e403 e26)
private abbrev e1124 : Expr := (Expr.app e804 e15)
private abbrev e8408 : Expr := (Expr.pi e8407 e1124)
private abbrev e8409 : Expr := (Expr.pi e8398 e8408)
private abbrev e8410 : Expr := (Expr.pi e7733 e8409)
private abbrev e8411 : Expr := (Expr.pi e4771 e8410)
private abbrev e8412 : Expr := (Expr.pi e51 e8411)
private abbrev e8413 : Expr := (Expr.pi e8087 e8412)
private abbrev e8052 : Expr := (Expr.pi e7721 e3)
private abbrev e8053 : Expr := (Expr.pi e4771 e8052)
private abbrev e8054 : Expr := (Expr.pi e51 e8053)
private abbrev e8254 : Expr := (Expr.app e7699 e26)
private abbrev e8371 : Expr := (Expr.app e8254 e2)
private abbrev e8372 : Expr := (Expr.app e8371 e1)
private abbrev e8375 : Expr := (Expr.app e8055 e27)
private abbrev e8376 : Expr := (Expr.app e8374 e8375)
private abbrev e8377 : Expr := (Expr.app e7699 e214)
private abbrev e8378 : Expr := (Expr.app e8377 e2)
private abbrev e8379 : Expr := (Expr.app e8378 e1)
private abbrev e1416 : Expr := (Expr.app e246 e15)
private abbrev e1417 : Expr := (Expr.app e1416 e2)
private abbrev e1158 : Expr := (Expr.bvar 9)
private abbrev e8381 : Expr := (Expr.app e8063 e1158)
private abbrev e8382 : Expr := (Expr.app e8381 e26)
private abbrev e8383 : Expr := (Expr.app e8382 e15)
private abbrev e8384 : Expr := (Expr.app e8383 e2)
private abbrev e8385 : Expr := (Expr.app e8384 e1)
private abbrev e8386 : Expr := (Expr.app e8380 e8385)
private abbrev e8387 : Expr := (Expr.pi e1417 e8386)
private abbrev e8388 : Expr := (Expr.pi e8379 e8387)
private abbrev e8389 : Expr := (Expr.pi e4771 e8388)
private abbrev e8390 : Expr := (Expr.pi e51 e8389)
private abbrev e8391 : Expr := (Expr.pi e8390 e1124)
private abbrev e8392 : Expr := (Expr.pi e8376 e8391)
private abbrev e8393 : Expr := (Expr.pi e8372 e8392)
private abbrev e8394 : Expr := (Expr.pi e4771 e8393)
private abbrev e8395 : Expr := (Expr.pi e51 e8394)
private abbrev e8396 : Expr := (Expr.pi e8054 e8395)
private abbrev e8397 : Expr := (Expr.pi e4904 e8396)
private abbrev e736 : Expr := (Expr.app e720 e26)
private abbrev e737 : Expr := (Expr.app e736 e1)
private abbrev e1378 : Expr := (Expr.app e1295 e27)
private abbrev e1379 : Expr := (Expr.app e1378 e26)
private abbrev e1403 : Expr := (Expr.app e1379 e2)
private abbrev e1404 : Expr := (Expr.app e1403 e1)
private abbrev e1030 : Expr := (Expr.app e26 e210)
private abbrev e1405 : Expr := (Expr.app e733 e210)
private abbrev e1406 : Expr := (Expr.app e1030 e1405)
private abbrev e1407 : Expr := (Expr.app e1323 e210)
private abbrev e1408 : Expr := (Expr.app e1407 e27)
private abbrev e1409 : Expr := (Expr.app e1406 e1408)
private abbrev e1410 : Expr := (Expr.app e720 e214)
private abbrev e1411 : Expr := (Expr.app e1410 e1)
private abbrev e1412 : Expr := (Expr.app e1295 e246)
private abbrev e1413 : Expr := (Expr.app e1412 e214)
private abbrev e1414 : Expr := (Expr.app e1413 e2)
private abbrev e1415 : Expr := (Expr.app e1414 e1)
private abbrev e1419 : Expr := (Expr.bvar 10)
private abbrev e1420 : Expr := (Expr.app e740 e1419)
private abbrev e1421 : Expr := (Expr.app e1420 e26)
private abbrev e1422 : Expr := (Expr.app e1421 e15)
private abbrev e1423 : Expr := (Expr.app e1418 e1422)
private abbrev e1424 : Expr := (Expr.app e1340 e1419)
private abbrev e1425 : Expr := (Expr.app e1424 e1158)
private abbrev e1426 : Expr := (Expr.app e1425 e26)
private abbrev e1427 : Expr := (Expr.app e1426 e15)
private abbrev e1428 : Expr := (Expr.app e1427 e2)
private abbrev e1429 : Expr := (Expr.app e1428 e1)
private abbrev e1430 : Expr := (Expr.app e1423 e1429)
private abbrev e1431 : Expr := (Expr.pi e1417 e1430)
private abbrev e1432 : Expr := (Expr.pi e1415 e1431)
private abbrev e1433 : Expr := (Expr.pi e1411 e1432)
private abbrev e1434 : Expr := (Expr.pi e51 e1433)
private abbrev e1435 : Expr := (Expr.pi e1434 e1124)
private abbrev e1436 : Expr := (Expr.pi e1409 e1435)
private abbrev e1437 : Expr := (Expr.pi e1404 e1436)
private abbrev e1438 : Expr := (Expr.pi e737 e1437)
private abbrev e1439 : Expr := (Expr.pi e51 e1438)
private abbrev e1440 : Expr := (Expr.pi e1320 e1439)
private abbrev e1441 : Expr := (Expr.pi e732 e1440)
private abbrev e1442 : Expr := (Expr.pi e51 e1441)
private abbrev e1443 : Expr := (Expr.const 966 [])
private abbrev e4905 : Expr := (Expr.app e1 e2423)
private abbrev e4907 : Expr := (Expr.app e4905 e4906)
private abbrev e8056 : Expr := (Expr.app e8055 e2)
private abbrev e8057 : Expr := (Expr.app e4907 e8056)
private abbrev e8058 : Expr := (Expr.app e7722 e2)
private abbrev e8059 : Expr := (Expr.app e8058 e1)
private abbrev e8060 : Expr := (Expr.app e4908 e27)
private abbrev e8061 : Expr := (Expr.app e8060 e26)
private abbrev e8062 : Expr := (Expr.app e1335 e8061)
private abbrev e8064 : Expr := (Expr.app e8063 e214)
private abbrev e8065 : Expr := (Expr.app e8064 e27)
private abbrev e8066 : Expr := (Expr.app e8065 e26)
private abbrev e8067 : Expr := (Expr.app e8066 e15)
private abbrev e8068 : Expr := (Expr.app e8067 e2)
private abbrev e8069 : Expr := (Expr.app e8062 e8068)
private abbrev e8070 : Expr := (Expr.pi e1333 e8069)
private abbrev e8071 : Expr := (Expr.pi e1330 e8070)
private abbrev e8072 : Expr := (Expr.pi e8059 e8071)
private abbrev e8073 : Expr := (Expr.pi e4771 e8072)
private abbrev e8074 : Expr := (Expr.pi e51 e8073)
private abbrev e8075 : Expr := (Expr.app e7699 e210)
private abbrev e8076 : Expr := (Expr.app e8075 e2)
private abbrev e8077 : Expr := (Expr.app e8076 e1)
private abbrev e8078 : Expr := (Expr.pi e8077 e1359)
private abbrev e8079 : Expr := (Expr.pi e4771 e8078)
private abbrev e8080 : Expr := (Expr.pi e51 e8079)
private abbrev e8081 : Expr := (Expr.pi e8074 e8080)
private abbrev e8082 : Expr := (Expr.pi e8057 e8081)
private abbrev e8083 : Expr := (Expr.pi e8054 e8082)
private abbrev e8084 : Expr := (Expr.pi e4904 e8083)
private abbrev e8459 : Expr := (Expr.app e1443 e2423)
private abbrev e8089 : Expr := (Expr.app e4907 e8088)
private abbrev e8091 : Expr := (Expr.app e8090 e27)
private abbrev e8092 : Expr := (Expr.app e8091 e26)
private abbrev e8093 : Expr := (Expr.app e8092 e15)
private abbrev e8094 : Expr := (Expr.app e8093 e2)
private abbrev e8095 : Expr := (Expr.app e8062 e8094)
private abbrev e8096 : Expr := (Expr.pi e1333 e8095)
private abbrev e8097 : Expr := (Expr.pi e7735 e8096)
private abbrev e8098 : Expr := (Expr.pi e7733 e8097)
private abbrev e8099 : Expr := (Expr.pi e4771 e8098)
private abbrev e8100 : Expr := (Expr.pi e51 e8099)
private abbrev e8101 : Expr := (Expr.pi e7733 e1359)
private abbrev e8102 : Expr := (Expr.pi e4771 e8101)
private abbrev e8103 : Expr := (Expr.pi e51 e8102)
private abbrev e8104 : Expr := (Expr.pi e8100 e8103)
private abbrev e8105 : Expr := (Expr.pi e8089 e8104)
private abbrev e8106 : Expr := (Expr.pi e8087 e8105)
private abbrev e8480 : Expr := (Expr.app e8459 e4921)
private abbrev e8114 : Expr := (Expr.app e8110 e26)
private abbrev e8115 : Expr := (Expr.app e8114 e15)
private abbrev e8116 : Expr := (Expr.app e8115 e2)
private abbrev e8117 : Expr := (Expr.app e8110 e1334)
private abbrev e8118 : Expr := (Expr.app e8117 e8061)
private abbrev e8119 : Expr := (Expr.app e8118 e8094)
private abbrev e8120 : Expr := (Expr.pi e8116 e8119)
private abbrev e8121 : Expr := (Expr.pi e7735 e8120)
private abbrev e8122 : Expr := (Expr.pi e7733 e8121)
private abbrev e8123 : Expr := (Expr.pi e4771 e8122)
private abbrev e8124 : Expr := (Expr.pi e51 e8123)
private abbrev e8125 : Expr := (Expr.app e8110 e15)
private abbrev e8126 : Expr := (Expr.app e8125 e2)
private abbrev e8127 : Expr := (Expr.app e8126 e1)
private abbrev e8128 : Expr := (Expr.pi e7733 e8127)
private abbrev e8129 : Expr := (Expr.pi e4771 e8128)
private abbrev e8130 : Expr := (Expr.pi e51 e8129)
private abbrev e8131 : Expr := (Expr.pi e8124 e8130)
private abbrev e8132 : Expr := (Expr.pi e8113 e8131)
private abbrev e8497 : Expr := (Expr.app e8480 e8110)
private abbrev e8528 : Expr := (Expr.app e8497 e8441)
private abbrev e8548 : Expr := (Expr.app e4765 e3154)
private abbrev e8575 : Expr := (Expr.pi e8548 e3)
private abbrev e8549 : Expr := (Expr.app e7704 e3154)
private abbrev e8564 : Expr := (Expr.fvar 9 e8548)
private abbrev e8565 : Expr := (Expr.app e8549 e8564)
private abbrev e8551 : Expr := (Expr.app e4921 e3154)
private abbrev e8566 : Expr := (Expr.app e8551 e8564)
private abbrev e8550 : Expr := (Expr.app e8549 e1)
private abbrev e8585 : Expr := (Expr.pi e8550 e3)
private abbrev e8586 : Expr := (Expr.pi e8548 e8585)
private abbrev e8553 : Expr := (Expr.app e8110 e3154)
private abbrev e8587 : Expr := (Expr.pi e8565 e3)
private abbrev e8567 : Expr := (Expr.app e8553 e8564)
private abbrev e8576 : Expr := (Expr.fvar 10 e8565)
private abbrev e8577 : Expr := (Expr.app e8567 e8576)
private abbrev e8534 : Expr := (Expr.fvar 7 e8420)
private abbrev e8552 : Expr := (Expr.app e8551 e2)
private abbrev e3170 : Expr := (Expr.app e57 e3154)
private abbrev e8589 : Expr := (Expr.app e8110 e3170)
private abbrev e8590 : Expr := (Expr.app e4908 e3154)
private abbrev e8591 : Expr := (Expr.app e8590 e15)
private abbrev e8592 : Expr := (Expr.app e8589 e8591)
private abbrev e8593 : Expr := (Expr.app e8090 e3154)
private abbrev e8594 : Expr := (Expr.app e8593 e15)
private abbrev e8595 : Expr := (Expr.app e8594 e2)
private abbrev e8596 : Expr := (Expr.app e8595 e1)
private abbrev e8597 : Expr := (Expr.app e8592 e8596)
private abbrev e8598 : Expr := (Expr.pi e8552 e8597)
private abbrev e8599 : Expr := (Expr.pi e8550 e8598)
private abbrev e8600 : Expr := (Expr.pi e8548 e8599)
private abbrev e8556 : Expr := (Expr.app e8534 e3154)
private abbrev e8601 : Expr := (Expr.app e8590 e8564)
private abbrev e8602 : Expr := (Expr.app e8589 e8601)
private abbrev e8603 : Expr := (Expr.app e8593 e8564)
private abbrev e8604 : Expr := (Expr.app e8603 e2)
private abbrev e8605 : Expr := (Expr.app e8604 e1)
private abbrev e8606 : Expr := (Expr.app e8602 e8605)
private abbrev e8607 : Expr := (Expr.pi e8566 e8606)
private abbrev e8608 : Expr := (Expr.pi e8565 e8607)
private abbrev e8569 : Expr := (Expr.app e8556 e8564)
private abbrev e8609 : Expr := (Expr.app e8603 e8576)
private abbrev e8610 : Expr := (Expr.app e8609 e1)
private abbrev e8611 : Expr := (Expr.app e8602 e8610)
private abbrev e8612 : Expr := (Expr.pi e8566 e8611)
private abbrev e8578 : Expr := (Expr.app e8569 e8576)
private abbrev e8582 : Expr := (Expr.fvar 11 e8566)
private abbrev e8613 : Expr := (Expr.app e8609 e8582)
private abbrev e8614 : Expr := (Expr.app e8602 e8613)
private abbrev e8583 : Expr := (Expr.app e8578 e8582)
private abbrev e8615 : Expr := (Expr.pi e8577 e8614)
private abbrev e8584 : Expr := (Expr.lam e8577 e8583)
private abbrev e8588 : Expr := (Expr.fvar 12 e8577)
private abbrev e8616 : Expr := (Expr.app e8609 e2)
private abbrev e8617 : Expr := (Expr.app e8602 e8616)
private abbrev e8618 : Expr := (Expr.pi e8577 e8617)
private abbrev e8619 : Expr := (Expr.pi e8566 e8618)
private abbrev e8579 : Expr := (Expr.app e8578 e2)
private abbrev e8580 : Expr := (Expr.lam e8577 e8579)
private abbrev e8581 : Expr := (Expr.lam e8566 e8580)
private abbrev e8568 : Expr := (Expr.app e8567 e2)
private abbrev e8620 : Expr := (Expr.app e8603 e15)
private abbrev e8621 : Expr := (Expr.app e8620 e2)
private abbrev e8622 : Expr := (Expr.app e8602 e8621)
private abbrev e8623 : Expr := (Expr.pi e8568 e8622)
private abbrev e8624 : Expr := (Expr.pi e8566 e8623)
private abbrev e8625 : Expr := (Expr.pi e8565 e8624)
private abbrev e8570 : Expr := (Expr.app e8569 e15)
private abbrev e8571 : Expr := (Expr.app e8570 e2)
private abbrev e8572 : Expr := (Expr.lam e8568 e8571)
private abbrev e8573 : Expr := (Expr.lam e8566 e8572)
private abbrev e8574 : Expr := (Expr.lam e8565 e8573)
private abbrev e8554 : Expr := (Expr.app e8553 e15)
private abbrev e8555 : Expr := (Expr.app e8554 e2)
private abbrev e8626 : Expr := (Expr.app e8590 e26)
private abbrev e8627 : Expr := (Expr.app e8589 e8626)
private abbrev e8628 : Expr := (Expr.app e8593 e26)
private abbrev e8629 : Expr := (Expr.app e8628 e15)
private abbrev e8630 : Expr := (Expr.app e8629 e2)
private abbrev e8631 : Expr := (Expr.app e8627 e8630)
private abbrev e8632 : Expr := (Expr.pi e8555 e8631)
private abbrev e8633 : Expr := (Expr.pi e8552 e8632)
private abbrev e8634 : Expr := (Expr.pi e8550 e8633)
private abbrev e8635 : Expr := (Expr.pi e8548 e8634)
private abbrev e8557 : Expr := (Expr.app e8556 e26)
private abbrev e8558 : Expr := (Expr.app e8557 e15)
private abbrev e8559 : Expr := (Expr.app e8558 e2)
private abbrev e8560 : Expr := (Expr.lam e8555 e8559)
private abbrev e8561 : Expr := (Expr.lam e8552 e8560)
private abbrev e8562 : Expr := (Expr.lam e8550 e8561)
private abbrev e8563 : Expr := (Expr.lam e8548 e8562)
private abbrev e8535 : Expr := (Expr.app e8534 e27)
private abbrev e8536 : Expr := (Expr.app e8535 e26)
private abbrev e8537 : Expr := (Expr.app e8536 e15)
private abbrev e8538 : Expr := (Expr.app e8537 e2)
private abbrev e8539 : Expr := (Expr.lam e8116 e8538)
private abbrev e8540 : Expr := (Expr.lam e7735 e8539)
private abbrev e8541 : Expr := (Expr.lam e7733 e8540)
private abbrev e8542 : Expr := (Expr.lam e4771 e8541)
private abbrev e8543 : Expr := (Expr.lam e51 e8542)
private abbrev e8544 : Expr := (Expr.app e8528 e8543)
private abbrev e8205 : Expr := (Expr.app e8143 e2)
private abbrev e8206 : Expr := (Expr.app e8205 e1)
private abbrev e8207 : Expr := (Expr.pi e8140 e8206)
private abbrev e8208 : Expr := (Expr.pi e8138 e8207)
private abbrev e8545 : Expr := (Expr.app e8544 e2818)
private abbrev e8209 : Expr := (Expr.app e8162 e1)
private abbrev e8210 : Expr := (Expr.pi e8160 e8209)
private abbrev e8546 : Expr := (Expr.app e8545 e8159)
private abbrev e8547 : Expr := (Expr.app e8546 e8174)
private abbrev e1459 : Expr := (Expr.app e1124 e2)
private abbrev e8499 : Expr := (Expr.lam e8116 e1459)
private abbrev e8500 : Expr := (Expr.lam e7735 e8499)
private abbrev e8501 : Expr := (Expr.lam e7733 e8500)
private abbrev e8502 : Expr := (Expr.lam e4771 e8501)
private abbrev e8503 : Expr := (Expr.lam e51 e8502)
private abbrev e8529 : Expr := (Expr.app e8528 e8503)
private abbrev e8530 : Expr := (Expr.app e8529 e2818)
private abbrev e8531 : Expr := (Expr.app e8530 e8159)
private abbrev e8532 : Expr := (Expr.app e8531 e8174)
private abbrev e8533 : Expr := (Expr.lam e8420 e8532)
private abbrev e8498 : Expr := (Expr.app e8497 e2)
private abbrev e8504 : Expr := (Expr.app e8498 e8503)
private abbrev e8513 : Expr := (Expr.app e8504 e2818)
private abbrev e8520 : Expr := (Expr.app e8513 e8159)
private abbrev e8525 : Expr := (Expr.app e8520 e8174)
private abbrev e8526 : Expr := (Expr.lam e8420 e8525)
private abbrev e8527 : Expr := (Expr.lam e8113 e8526)
private abbrev e8521 : Expr := (Expr.app e8520 e15)
private abbrev e8522 : Expr := (Expr.lam e8420 e8521)
private abbrev e8523 : Expr := (Expr.lam e8113 e8522)
private abbrev e8524 : Expr := (Expr.lam e8160 e8523)
private abbrev e8514 : Expr := (Expr.app e8513 e26)
private abbrev e8515 : Expr := (Expr.app e8514 e15)
private abbrev e8516 : Expr := (Expr.lam e8420 e8515)
private abbrev e8517 : Expr := (Expr.lam e8113 e8516)
private abbrev e8518 : Expr := (Expr.lam e8140 e8517)
private abbrev e8519 : Expr := (Expr.lam e8138 e8518)
private abbrev e8505 : Expr := (Expr.app e8504 e27)
private abbrev e8506 : Expr := (Expr.app e8505 e26)
private abbrev e8507 : Expr := (Expr.app e8506 e15)
private abbrev e8508 : Expr := (Expr.lam e8420 e8507)
private abbrev e8509 : Expr := (Expr.lam e8113 e8508)
private abbrev e8510 : Expr := (Expr.lam e7733 e8509)
private abbrev e8511 : Expr := (Expr.lam e4771 e8510)
private abbrev e8512 : Expr := (Expr.lam e51 e8511)
private abbrev e8481 : Expr := (Expr.app e8480 e210)
private abbrev e8482 : Expr := (Expr.app e8481 e2)
private abbrev e1456 : Expr := (Expr.app e1158 e26)
private abbrev e1457 : Expr := (Expr.app e1456 e15)
private abbrev e1458 : Expr := (Expr.app e1457 e2)
private abbrev e1460 : Expr := (Expr.lam e1458 e1459)
private abbrev e8483 : Expr := (Expr.lam e7735 e1460)
private abbrev e8484 : Expr := (Expr.lam e7733 e8483)
private abbrev e8485 : Expr := (Expr.lam e4771 e8484)
private abbrev e8486 : Expr := (Expr.lam e51 e8485)
private abbrev e8487 : Expr := (Expr.app e8482 e8486)
private abbrev e8488 : Expr := (Expr.app e8487 e27)
private abbrev e8489 : Expr := (Expr.app e8488 e26)
private abbrev e8490 : Expr := (Expr.app e8489 e15)
private abbrev e8491 : Expr := (Expr.lam e8407 e8490)
private abbrev e8492 : Expr := (Expr.lam e8398 e8491)
private abbrev e8493 : Expr := (Expr.lam e7733 e8492)
private abbrev e8494 : Expr := (Expr.lam e4771 e8493)
private abbrev e8495 : Expr := (Expr.lam e51 e8494)
private abbrev e8496 : Expr := (Expr.lam e8087 e8495)
private abbrev e8460 : Expr := (Expr.app e8459 e219)
private abbrev e8461 : Expr := (Expr.app e8460 e210)
private abbrev e8462 : Expr := (Expr.app e8461 e2)
private abbrev e8463 : Expr := (Expr.app e7699 e246)
private abbrev e8464 : Expr := (Expr.app e8463 e2)
private abbrev e8465 : Expr := (Expr.app e8464 e1)
private abbrev e1454 : Expr := (Expr.app e1158 e15)
private abbrev e1455 : Expr := (Expr.app e1454 e2)
private abbrev e1461 : Expr := (Expr.lam e1455 e1460)
private abbrev e8466 : Expr := (Expr.lam e8465 e1461)
private abbrev e8467 : Expr := (Expr.lam e4771 e8466)
private abbrev e8468 : Expr := (Expr.lam e51 e8467)
private abbrev e8469 : Expr := (Expr.app e8462 e8468)
private abbrev e8470 : Expr := (Expr.app e8469 e27)
private abbrev e8471 : Expr := (Expr.app e8470 e26)
private abbrev e8472 : Expr := (Expr.app e8471 e15)
private abbrev e8473 : Expr := (Expr.lam e8390 e8472)
private abbrev e8474 : Expr := (Expr.lam e8376 e8473)
private abbrev e8475 : Expr := (Expr.lam e8372 e8474)
private abbrev e8476 : Expr := (Expr.lam e4771 e8475)
private abbrev e8477 : Expr := (Expr.lam e51 e8476)
private abbrev e8478 : Expr := (Expr.lam e8054 e8477)
private abbrev e8479 : Expr := (Expr.lam e4904 e8478)
private abbrev e1444 : Expr := (Expr.app e1443 e214)
private abbrev e1445 : Expr := (Expr.app e1444 e219)
private abbrev e1446 : Expr := (Expr.app e1445 e210)
private abbrev e1447 : Expr := (Expr.app e1446 e2)
private abbrev e1448 : Expr := (Expr.app e720 e246)
private abbrev e1449 : Expr := (Expr.app e1448 e1)
private abbrev e1450 : Expr := (Expr.app e1295 e1158)
private abbrev e1451 : Expr := (Expr.app e1450 e246)
private abbrev e1452 : Expr := (Expr.app e1451 e2)
private abbrev e1453 : Expr := (Expr.app e1452 e1)
private abbrev e1462 : Expr := (Expr.lam e1453 e1461)
private abbrev e1463 : Expr := (Expr.lam e1449 e1462)
private abbrev e1464 : Expr := (Expr.lam e51 e1463)
private abbrev e1465 : Expr := (Expr.app e1447 e1464)
private abbrev e1466 : Expr := (Expr.app e1465 e27)
private abbrev e1467 : Expr := (Expr.app e1466 e26)
private abbrev e1468 : Expr := (Expr.app e1467 e15)
private abbrev e1469 : Expr := (Expr.lam e1434 e1468)
private abbrev e1470 : Expr := (Expr.lam e1409 e1469)
private abbrev e1471 : Expr := (Expr.lam e1404 e1470)
private abbrev e1472 : Expr := (Expr.lam e737 e1471)
private abbrev e1473 : Expr := (Expr.lam e51 e1472)
private abbrev e1474 : Expr := (Expr.lam e1320 e1473)
private abbrev e1475 : Expr := (Expr.lam e732 e1474)
private abbrev e1476 : Expr := (Expr.lam e51 e1475)

structure Reads (G : Context) : Prop where
  c7 : G.1.constType 0 0 e39 0
  c9 : G.1.constType 2 0 e52 0
  c63 : G.1.constType 65 0 e719 0
  c64 : G.1.constType 66 0 e723 0
  c65 : G.1.constType 67 0 e730 0
  c96 : G.1.constType 959 0 e1294 0
  c97 : G.1.constType 960 0 e1301 0
  c98 : G.1.constType 961 0 e1317 0
  c99 : G.1.constType 966 0 e1367 0

private theorem h17 (s : Reads G) : Core.Check G.1 G.2 e3 e39 :=
  baseFull (.check_sort Level.zero ⟨by decide, by decide⟩)

private theorem h866 (s : Reads G) : Core.Check G.1 G.2 e51 e39 :=
  baseFull (.check_const 0 0 0 [] e39 e39 rfl s.c7 (by lv) ⟨by decide, by decide⟩)

private theorem h904 (s : Reads G) : Core.Check G.1 G.2 e2434 e51 :=
  baseFull (.check_fvar 1 e51 ⟨by decide, by decide⟩)

private theorem h909 (s : Reads G) : Core.Check G.1 G.2 e57 e52 :=
  baseFull (.check_const 2 0 0 [] e52 e52 rfl s.c9 (by lv) ⟨by decide, by decide⟩)

private theorem h2612 (s : Reads G) : Core.Check G.1 G.2 e2818 e51 :=
  baseFull (.check_fvar 3 e51 ⟨by decide, by decide⟩)

private theorem h2629 (s : Reads G) : Core.Check G.1 G.2 e2823 e51 :=
  baseFull (.check_app e57 e2818 e52 e51 e51 e51 e51 (h909 s) (.inl rfl) (h2612 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2818] rfl e51 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3295 (s : Reads G) : Core.Check G.1 G.2 e3013 e51 :=
  baseFull (.check_fvar 2 e51 ⟨by decide, by decide⟩)

private theorem h3610 (s : Reads G) : Core.Check G.1 G.2 e3154 e51 :=
  baseFull (.check_fvar 8 e51 ⟨by decide, by decide⟩)

private theorem h3868 (s : Reads G) : Core.Check G.1 G.2 e2423 e51 :=
  baseFull (.check_fvar 0 e51 ⟨by decide, by decide⟩)

private theorem h9050 (s : Reads G) : Core.Check G.1 G.2 e720 e719 :=
  baseFull (.check_const 65 0 0 [] e719 e719 rfl s.c63 (by lv) ⟨by decide, by decide⟩)

private theorem h9051 (s : Reads G) : Core.Check G.1 G.2 e4765 e718 :=
  baseFull (.check_app e720 e2423 e719 e51 e718 e51 e718 (h9050 s) (.inl rfl) (h3868 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2423] rfl e718 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9093 (s : Reads G) : Core.Check G.1 G.2 e4775 e3 :=
  baseFull (.check_app e4765 e2434 e718 e51 e3 e51 e3 (h9051 s) (.inl rfl) (h904 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2434] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9497 (s : Reads G) : Core.Check G.1 G.2 e4920 e39 :=
  baseFull (.check_pi e4775 e3 e3 e3 e39 2 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4778] rfl e3 0 (by decide)) (h9093 s) (.inl rfl) (h17 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h9498 (s : Reads G) : Core.Check G.1 G.2 e4904 e39 :=
  baseFull (.check_pi e51 e4903 e4920 e39 e39 1 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e2434] rfl e4903 0 (by decide)) (h866 s) (.inl rfl) (h9497 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h9530 (s : Reads G) : Core.Check G.1 G.2 e4921 e4904 :=
  baseFull (.check_fvar 1 e4904 ⟨by decide, by decide⟩)

private theorem h9537 (s : Reads G) : Core.Check G.1 G.2 e733 e723 :=
  baseFull (.check_const 66 0 0 [] e723 e723 rfl s.c64 (by lv) ⟨by decide, by decide⟩)

private theorem h9538 (s : Reads G) : Core.Check G.1 G.2 e4906 e4766 :=
  baseFull (.check_app e733 e2423 e723 e51 e722 e51 e4766 (h9537 s) (.inl rfl) (h3868 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2423] rfl e722 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9561 (s : Reads G) : Core.Check G.1 G.2 e4937 e3 :=
  baseFull (.check_app e4765 e3013 e718 e51 e3 e51 e3 (h9051 s) (.inl rfl) (h3295 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3013] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9575 (s : Reads G) : Core.Check G.1 G.2 e4946 e4937 :=
  baseFull (.check_fvar 3 e4937 ⟨by decide, by decide⟩)

private theorem h9585 (s : Reads G) : Core.Check G.1 G.2 e740 e730 :=
  baseFull (.check_const 67 0 0 [] e730 e730 rfl s.c65 (by lv) ⟨by decide, by decide⟩)

private theorem h9586 (s : Reads G) : Core.Check G.1 G.2 e4908 e4774 :=
  baseFull (.check_app e740 e2423 e730 e51 e729 e51 e4774 (h9585 s) (.inl rfl) (h3868 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2423] rfl e729 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17714 (s : Reads G) : Core.Check G.1 G.2 e1295 e1294 :=
  baseFull (.check_const 959 0 0 [] e1294 e1294 rfl s.c96 (by lv) ⟨by decide, by decide⟩)

private theorem h17715 (s : Reads G) : Core.Check G.1 G.2 e7699 e7673 :=
  baseFull (.check_app e1295 e2423 e1294 e51 e1293 e51 e7673 (h17714 s) (.inl rfl) (h3868 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2423] rfl e1293 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17716 (s : Reads G) : Core.Check G.1 G.2 e7704 e4904 :=
  baseFull (.check_app e7699 e4921 e7673 e4904 e4904 e4904 e4904 (h17715 s) (.inl rfl) (h9530 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4921] rfl e4904 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17845 (s : Reads G) : Core.Check G.1 G.2 e7742 e4951 :=
  baseFull (.check_app e7704 e3013 e4904 e51 e4903 e51 e4951 (h17716 s) (.inl rfl) (h3295 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3013] rfl e4903 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17846 (s : Reads G) : Core.Check G.1 G.2 e7751 e3 :=
  baseFull (.check_app e7742 e4946 e4951 e4937 e3 e4937 e3 (h17845 s) (.inl rfl) (h9575 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4946] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18770 (s : Reads G) : Core.Check G.1 G.2 e8109 e39 :=
  baseFull (.check_pi e7751 e3 e3 e3 e39 4 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e7755] rfl e3 0 (by decide)) (h17846 s) (.inl rfl) (h17 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h18771 (s : Reads G) : Core.Check G.1 G.2 e8108 e39 :=
  baseFull (.check_pi e4937 e8107 e8109 e3 e39 3 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4946] rfl e8107 0 (by decide)) (h9561 s) (.inl rfl) (h18770 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h18772 (s : Reads G) : Core.Check G.1 G.2 e8087 e39 :=
  baseFull (.check_pi e51 e8086 e8108 e39 e39 2 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e3013] rfl e8086 0 (by decide)) (h866 s) (.inl rfl) (h18771 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h18816 (s : Reads G) : Core.Check G.1 G.2 e8110 e8087 :=
  baseFull (.check_fvar 2 e8087 ⟨by decide, by decide⟩)

private theorem h18822 (s : Reads G) : Core.Check G.1 G.2 e8111 e8135 :=
  baseFull (.check_app e8110 e2423 e8087 e51 e8086 e51 e8135 (h18816 s) (.inl rfl) (h3868 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2423] rfl e8086 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18829 (s : Reads G) : Core.Check G.1 G.2 e8112 e8136 :=
  baseFull (.check_app e8111 e4906 e8135 e4766 e8134 e4766 e8136 (h18822 s) (.inl rfl) (h9538 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4906] rfl e8134 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18831 (s : Reads G) : Core.Check G.1 G.2 e1323 e1301 :=
  baseFull (.check_const 960 0 0 [] e1301 e1301 rfl s.c97 (by lv) ⟨by decide, by decide⟩)

private theorem h18832 (s : Reads G) : Core.Check G.1 G.2 e8055 e7703 :=
  baseFull (.check_app e1323 e2423 e1301 e51 e1300 e51 e7703 (h18831 s) (.inl rfl) (h3868 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2423] rfl e1300 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18833 (s : Reads G) : Core.Check G.1 G.2 e8088 e7706 :=
  baseFull (.check_app e8055 e4921 e7703 e4904 e7702 e4904 e7706 (h18832 s) (.inl rfl) (h9530 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4921] rfl e7702 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18835 (s : Reads G) : Core.Check G.1 G.2 e8113 e3 :=
  baseFull (.check_app e8112 e8088 e8136 e7706 e3 e7706 e3 (h18829 s) (.inl rfl) (h18833 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8088] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18876 (s : Reads G) : Core.Check G.1 G.2 e8138 e3 :=
  baseFull (.check_app e4765 e2818 e718 e51 e3 e51 e3 (h9051 s) (.inl rfl) (h2612 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2818] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18905 (s : Reads G) : Core.Check G.1 G.2 e8139 e8173 :=
  baseFull (.check_app e7704 e2818 e4904 e51 e4903 e51 e8173 (h17716 s) (.inl rfl) (h2612 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2818] rfl e4903 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18906 (s : Reads G) : Core.Check G.1 G.2 e8159 e8138 :=
  baseFull (.check_fvar 4 e8138 ⟨by decide, by decide⟩)

private theorem h18908 (s : Reads G) : Core.Check G.1 G.2 e8160 e3 :=
  baseFull (.check_app e8139 e8159 e8173 e8138 e3 e8138 e3 (h18905 s) (.inl rfl) (h18906 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8159] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18923 (s : Reads G) : Core.Check G.1 G.2 e8141 e8173 :=
  baseFull (.check_app e4921 e2818 e4904 e51 e4903 e51 e8173 (h9530 s) (.inl rfl) (h2612 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2818] rfl e4903 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18924 (s : Reads G) : Core.Check G.1 G.2 e8161 e3 :=
  baseFull (.check_app e8141 e8159 e8173 e8138 e3 e8138 e3 (h18923 s) (.inl rfl) (h18906 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8159] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18935 (s : Reads G) : Core.Check G.1 G.2 e8143 e8186 :=
  baseFull (.check_app e8110 e2818 e8087 e51 e8086 e51 e8186 (h18816 s) (.inl rfl) (h2612 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2818] rfl e8086 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18938 (s : Reads G) : Core.Check G.1 G.2 e8162 e8187 :=
  baseFull (.check_app e8143 e8159 e8186 e8138 e8185 e8138 e8187 (h18935 s) (.inl rfl) (h18906 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8159] rfl e8185 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18939 (s : Reads G) : Core.Check G.1 G.2 e8174 e8160 :=
  baseFull (.check_fvar 5 e8160 ⟨by decide, by decide⟩)

private theorem h18941 (s : Reads G) : Core.Check G.1 G.2 e8175 e3 :=
  baseFull (.check_app e8162 e8174 e8187 e8160 e3 e8160 e3 (h18938 s) (.inl rfl) (h18939 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8174] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18951 (s : Reads G) : Core.Check G.1 G.2 e8146 e8193 :=
  baseFull (.check_app e8110 e2823 e8087 e51 e8086 e51 e8193 (h18816 s) (.inl rfl) (h2629 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2823] rfl e8086 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18955 (s : Reads G) : Core.Check G.1 G.2 e8147 e8194 :=
  baseFull (.check_app e4908 e2818 e4774 e51 e4773 e51 e8194 (h9586 s) (.inl rfl) (h2612 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2818] rfl e4773 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18957 (s : Reads G) : Core.Check G.1 G.2 e8164 e8189 :=
  baseFull (.check_app e8147 e8159 e8194 e8138 e8189 e8138 e8189 (h18955 s) (.inl rfl) (h18906 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8159] rfl e8189 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18964 (s : Reads G) : Core.Check G.1 G.2 e8165 e8196 :=
  baseFull (.check_app e8146 e8164 e8193 e8189 e8192 e8189 e8196 (h18951 s) (.inl rfl) (h18957 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8164] rfl e8192 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18966 (s : Reads G) : Core.Check G.1 G.2 e1340 e1317 :=
  baseFull (.check_const 961 0 0 [] e1317 e1317 rfl s.c98 (by lv) ⟨by decide, by decide⟩)

private theorem h18967 (s : Reads G) : Core.Check G.1 G.2 e8063 e7731 :=
  baseFull (.check_app e1340 e2423 e1317 e51 e1316 e51 e7731 (h18966 s) (.inl rfl) (h3868 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2423] rfl e1316 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18968 (s : Reads G) : Core.Check G.1 G.2 e8090 e7741 :=
  baseFull (.check_app e8063 e4921 e7731 e4904 e7730 e4904 e7741 (h18967 s) (.inl rfl) (h9530 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4921] rfl e7730 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18980 (s : Reads G) : Core.Check G.1 G.2 e8150 e8201 :=
  baseFull (.check_app e8090 e2818 e7741 e51 e7740 e51 e8201 (h18968 s) (.inl rfl) (h2612 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2818] rfl e7740 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18987 (s : Reads G) : Core.Check G.1 G.2 e8166 e8203 :=
  baseFull (.check_app e8150 e8159 e8201 e8138 e8200 e8138 e8203 (h18980 s) (.inl rfl) (h18906 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8159] rfl e8200 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18989 (s : Reads G) : Core.Check G.1 G.2 e8176 e8202 :=
  baseFull (.check_app e8166 e8174 e8203 e8160 e8202 e8160 e8202 (h18987 s) (.inl rfl) (h18939 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8174] rfl e8202 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18990 (s : Reads G) : Core.Check G.1 G.2 e8181 e8161 :=
  baseFull (.check_fvar 6 e8161 ⟨by decide, by decide⟩)

private theorem h18992 (s : Reads G) : Core.Check G.1 G.2 e8182 e8195 :=
  baseFull (.check_app e8176 e8181 e8202 e8161 e8195 e8161 e8195 (h18989 s) (.inl rfl) (h18990 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8181] rfl e8195 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18994 (s : Reads G) : Core.Check G.1 G.2 e8183 e3 :=
  baseFull (.check_app e8165 e8182 e8196 e8195 e3 e8195 e3 (h18964 s) (.inl rfl) (h18992 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8182] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20068 (s : Reads G) : Core.Check G.1 G.2 e8457 e3 :=
  baseFull (.check_pi e8161 e8456 e8183 e3 e3 6 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8181] rfl e8456 0 (by decide)) (h18924 s) (.inl rfl) (h18994 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h20069 (s : Reads G) : Core.Check G.1 G.2 e8454 e3 :=
  baseFull (.check_pi e8160 e8453 e8457 e3 e3 5 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8174] rfl e8453 0 (by decide)) (h18908 s) (.inl rfl) (h20068 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h20070 (s : Reads G) : Core.Check G.1 G.2 e8449 e3 :=
  baseFull (.check_pi e8138 e8448 e8454 e3 e3 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8159] rfl e8448 0 (by decide)) (h18876 s) (.inl rfl) (h20069 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h20071 (s : Reads G) : Core.Check G.1 G.2 e8420 e3 :=
  baseFull (.check_pi e51 e8419 e8449 e39 e3 3 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e2818] rfl e8419 0 (by decide)) (h866 s) (.inl rfl) (h20070 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h20073 (s : Reads G) : Core.Check G.1 G.2 e8439 e3 :=
  baseFull (.check_pi e8420 e8175 e8175 e3 e3 6 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8458] rfl e8175 0 (by decide)) (h20071 s) (.inl rfl) (h18941 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h20074 (s : Reads G) : Core.Check G.1 G.2 e8440 e3 :=
  baseFull (.check_pi e8113 e8439 e8439 e3 e3 6 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8441] rfl e8439 0 (by decide)) (h18835 s) (.inl rfl) (h20073 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h20075 (s : Reads G) : Core.Check G.1 G.2 e8438 e3 :=
  baseFull (.check_pi e8160 e8437 e8440 e3 e3 5 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8174] rfl e8437 0 (by decide)) (h18908 s) (.inl rfl) (h20074 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h20076 (s : Reads G) : Core.Check G.1 G.2 e8434 e3 :=
  baseFull (.check_pi e8138 e8433 e8438 e3 e3 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8159] rfl e8433 0 (by decide)) (h18876 s) (.inl rfl) (h20075 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h20077 (s : Reads G) : Core.Check G.1 G.2 e8428 e3 :=
  baseFull (.check_pi e51 e8427 e8434 e39 e3 3 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e2818] rfl e8427 0 (by decide)) (h866 s) (.inl rfl) (h20076 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h20078 (s : Reads G) : Core.Check G.1 G.2 e8413 e3 :=
  baseFull (.check_pi e8087 e8412 e8428 e39 e3 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e8110] rfl e8412 0 (by decide)) (h18772 s) (.inl rfl) (h20077 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h20079 (s : Reads G) : Core.Check G.1 G.2 e8397 e3 :=
  baseFull (.check_pi e4904 e8396 e8413 e39 e3 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4921] rfl e8396 0 (by decide)) (h9498 s) (.inl rfl) (h20078 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h20080 (s : Reads G) : Core.Check G.1 G.2 e1442 e3 :=
  baseFull (.check_pi e51 e1441 e8397 e39 e3 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e2423] rfl e1441 0 (by decide)) (h866 s) (.inl rfl) (h20079 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h20237 (s : Reads G) : Core.Check G.1 G.2 e1443 e1367 :=
  baseFull (.check_const 966 0 0 [] e1367 e1367 rfl s.c99 (by lv) ⟨by decide, by decide⟩)

private theorem h20238 (s : Reads G) : Core.Check G.1 G.2 e8459 e8084 :=
  baseFull (.check_app e1443 e2423 e1367 e51 e1366 e51 e8084 (h20237 s) (.inl rfl) (h3868 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2423] rfl e1366 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20239 (s : Reads G) : Core.Check G.1 G.2 e8480 e8106 :=
  baseFull (.check_app e8459 e4921 e8084 e4904 e8083 e4904 e8106 (h20238 s) (.inl rfl) (h9530 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4921] rfl e8083 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20240 (s : Reads G) : Core.Check G.1 G.2 e8497 e8132 :=
  baseFull (.check_app e8480 e8110 e8106 e8087 e8105 e8087 e8132 (h20239 s) (.inl rfl) (h18816 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8110] rfl e8105 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20241 (s : Reads G) : Core.Check G.1 G.2 e8441 e8113 :=
  baseFull (.check_fvar 6 e8113 ⟨by decide, by decide⟩)

private theorem h20243 (s : Reads G) : Core.Check G.1 G.2 e8528 e8131 :=
  baseFull (.check_app e8497 e8441 e8132 e8113 e8131 e8113 e8131 (h20240 s) (.inl rfl) (h20241 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8441] rfl e8131 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20277 (s : Reads G) : Core.Check G.1 G.2 e8548 e3 :=
  baseFull (.check_app e4765 e3154 e718 e51 e3 e51 e3 (h9051 s) (.inl rfl) (h3610 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3154] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20302 (s : Reads G) : Core.Check G.1 G.2 e8549 e8575 :=
  baseFull (.check_app e7704 e3154 e4904 e51 e4903 e51 e8575 (h17716 s) (.inl rfl) (h3610 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3154] rfl e4903 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20303 (s : Reads G) : Core.Check G.1 G.2 e8564 e8548 :=
  baseFull (.check_fvar 9 e8548 ⟨by decide, by decide⟩)

private theorem h20305 (s : Reads G) : Core.Check G.1 G.2 e8565 e3 :=
  baseFull (.check_app e8549 e8564 e8575 e8548 e3 e8548 e3 (h20302 s) (.inl rfl) (h20303 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8564] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20318 (s : Reads G) : Core.Check G.1 G.2 e8551 e8575 :=
  baseFull (.check_app e4921 e3154 e4904 e51 e4903 e51 e8575 (h9530 s) (.inl rfl) (h3610 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3154] rfl e4903 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20319 (s : Reads G) : Core.Check G.1 G.2 e8566 e3 :=
  baseFull (.check_app e8551 e8564 e8575 e8548 e3 e8548 e3 (h20318 s) (.inl rfl) (h20303 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8564] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20329 (s : Reads G) : Core.Check G.1 G.2 e8553 e8586 :=
  baseFull (.check_app e8110 e3154 e8087 e51 e8086 e51 e8586 (h18816 s) (.inl rfl) (h3610 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3154] rfl e8086 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20332 (s : Reads G) : Core.Check G.1 G.2 e8567 e8587 :=
  baseFull (.check_app e8553 e8564 e8586 e8548 e8585 e8548 e8587 (h20329 s) (.inl rfl) (h20303 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8564] rfl e8585 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20333 (s : Reads G) : Core.Check G.1 G.2 e8576 e8565 :=
  baseFull (.check_fvar 10 e8565 ⟨by decide, by decide⟩)

private theorem h20335 (s : Reads G) : Core.Check G.1 G.2 e8577 e3 :=
  baseFull (.check_app e8567 e8576 e8587 e8565 e3 e8565 e3 (h20332 s) (.inl rfl) (h20333 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8576] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20337 (s : Reads G) : Core.Check G.1 G.2 e8534 e8420 :=
  baseFull (.check_fvar 7 e8420 ⟨by decide, by decide⟩)

private theorem h20355 (s : Reads G) : Core.Check G.1 G.2 e8556 e8600 :=
  baseFull (.check_app e8534 e3154 e8420 e51 e8419 e51 e8600 (h20337 s) (.inl rfl) (h3610 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3154] rfl e8419 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20368 (s : Reads G) : Core.Check G.1 G.2 e8569 e8608 :=
  baseFull (.check_app e8556 e8564 e8600 e8548 e8599 e8548 e8608 (h20355 s) (.inl rfl) (h20303 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8564] rfl e8599 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20376 (s : Reads G) : Core.Check G.1 G.2 e8578 e8612 :=
  baseFull (.check_app e8569 e8576 e8608 e8565 e8607 e8565 e8612 (h20368 s) (.inl rfl) (h20333 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8576] rfl e8607 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20377 (s : Reads G) : Core.Check G.1 G.2 e8582 e8566 :=
  baseFull (.check_fvar 11 e8566 ⟨by decide, by decide⟩)

private theorem h20383 (s : Reads G) : Core.Check G.1 G.2 e8583 e8614 :=
  baseFull (.check_app e8578 e8582 e8612 e8566 e8611 e8566 e8614 (h20376 s) (.inl rfl) (h20377 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8582] rfl e8611 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20385 (s : Reads G) : Core.Check G.1 G.2 e8584 e8615 :=
  baseFull (.check_lam e8577 e8583 e8583 e8614 e8614 e3 12 Level.zero (by decide) (by exact plugCorrect [e8588] rfl e8583 0 (by decide)) (h20335 s) (.inl rfl) (h20383 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h20393 (s : Reads G) : Core.Check G.1 G.2 e8581 e8619 :=
  baseFull (.check_lam e8566 e8580 e8584 e8615 e8618 e3 11 Level.zero (by decide) (by exact plugCorrect [e8582] rfl e8580 0 (by decide)) (h20319 s) (.inl rfl) (h20385 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h20407 (s : Reads G) : Core.Check G.1 G.2 e8574 e8625 :=
  baseFull (.check_lam e8565 e8573 e8581 e8619 e8624 e3 10 Level.zero (by decide) (by exact plugCorrect [e8576] rfl e8573 0 (by decide)) (h20305 s) (.inl rfl) (h20393 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h20434 (s : Reads G) : Core.Check G.1 G.2 e8563 e8635 :=
  baseFull (.check_lam e8548 e8562 e8574 e8625 e8634 e3 9 Level.zero (by decide) (by exact plugCorrect [e8564] rfl e8562 0 (by decide)) (h20277 s) (.inl rfl) (h20407 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h20476 (s : Reads G) : Core.Check G.1 G.2 e8543 e8124 :=
  baseFull (.check_lam e51 e8542 e8563 e8635 e8123 e39 8 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e3154] rfl e8542 0 (by decide)) (h866 s) (.inl rfl) (h20434 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h20478 (s : Reads G) : Core.Check G.1 G.2 e8544 e8130 :=
  baseFull (.check_app e8528 e8543 e8131 e8124 e8130 e8124 e8130 (h20243 s) (.inl rfl) (h20476 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8543] rfl e8130 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20479 (s : Reads G) : Core.Check G.1 G.2 e8545 e8208 :=
  baseFull (.check_app e8544 e2818 e8130 e51 e8129 e51 e8208 (h20478 s) (.inl rfl) (h2612 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2818] rfl e8129 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20480 (s : Reads G) : Core.Check G.1 G.2 e8546 e8210 :=
  baseFull (.check_app e8545 e8159 e8208 e8138 e8207 e8138 e8210 (h20479 s) (.inl rfl) (h18906 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8159] rfl e8207 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20481 (s : Reads G) : Core.Check G.1 G.2 e8547 e8175 :=
  baseFull (.check_app e8546 e8174 e8210 e8160 e8209 e8160 e8175 (h20480 s) (.inl rfl) (h18939 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8174] rfl e8209 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20483 (s : Reads G) : Core.Check G.1 G.2 e8533 e8439 :=
  baseFull (.check_lam e8420 e8532 e8547 e8175 e8175 e3 7 Level.zero (by decide) (by exact plugCorrect [e8534] rfl e8532 0 (by decide)) (h20071 s) (.inl rfl) (h20481 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h20485 (s : Reads G) : Core.Check G.1 G.2 e8527 e8440 :=
  baseFull (.check_lam e8113 e8526 e8533 e8439 e8439 e3 6 Level.zero (by decide) (by exact plugCorrect [e8441] rfl e8526 0 (by decide)) (h18835 s) (.inl rfl) (h20483 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h20493 (s : Reads G) : Core.Check G.1 G.2 e8524 e8438 :=
  baseFull (.check_lam e8160 e8523 e8527 e8440 e8437 e3 5 Level.zero (by decide) (by exact plugCorrect [e8174] rfl e8523 0 (by decide)) (h18908 s) (.inl rfl) (h20485 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h20507 (s : Reads G) : Core.Check G.1 G.2 e8519 e8434 :=
  baseFull (.check_lam e8138 e8518 e8524 e8438 e8433 e3 4 Level.zero (by decide) (by exact plugCorrect [e8159] rfl e8518 0 (by decide)) (h18876 s) (.inl rfl) (h20493 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h20527 (s : Reads G) : Core.Check G.1 G.2 e8512 e8428 :=
  baseFull (.check_lam e51 e8511 e8519 e8434 e8427 e39 3 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e2818] rfl e8511 0 (by decide)) (h866 s) (.inl rfl) (h20507 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h20565 (s : Reads G) : Core.Check G.1 G.2 e8496 e8413 :=
  baseFull (.check_lam e8087 e8495 e8512 e8428 e8412 e39 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e8110] rfl e8495 0 (by decide)) (h18772 s) (.inl rfl) (h20527 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h20626 (s : Reads G) : Core.Check G.1 G.2 e8479 e8397 :=
  baseFull (.check_lam e4904 e8478 e8496 e8413 e8396 e39 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4921] rfl e8478 0 (by decide)) (h9498 s) (.inl rfl) (h20565 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h20708 (s : Reads G) : Core.Check G.1 G.2 e1476 e1442 :=
  baseFull (.check_lam e51 e1475 e8479 e8397 e1441 e39 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e2423] rfl e1475 0 (by decide)) (h866 s) (.inl rfl) (h20626 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e1442
def declValue : Expr := e1476
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le") "below") "casesOn"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h20080 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h20708 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 65 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le")
  | 959 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le") "below")
  | 966 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le") "below") "rec")
  | 960 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le") "below") "refl")
  | 961 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le") "below") "step")
  | 66 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le") "refl")
  | 67 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le") "step")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 965).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 965)) := by decide

end VLean.TermAdmission.NatProofNatLeBelowCasesOn

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProof_privateInitPrelude0NatDiv_rec_lemmaMatch_1_1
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
private abbrev e527 : Expr := (Expr.const 28 [(Level.param 0)])
private abbrev e528 : Expr := (Expr.app e527 e7)
private abbrev e529 : Expr := (Expr.app e528 e5)
private abbrev e530 : Expr := (Expr.pi e529 e8)
private abbrev e531 : Expr := (Expr.pi e1 e530)
private abbrev e532 : Expr := (Expr.pi e2 e531)
private abbrev e541 : Expr := (Expr.const 28 [Level.zero])
private abbrev e542 : Expr := (Expr.app e541 e1)
private abbrev e543 : Expr := (Expr.app e542 e5)
private abbrev e544 : Expr := (Expr.pi e1 e543)
private abbrev e1886 : Expr := (Expr.const 76 [(Level.param 0)])
private abbrev e1887 : Expr := (Expr.app e1886 e5)
private abbrev e1888 : Expr := (Expr.pi e1887 e11)
private abbrev e1889 : Expr := (Expr.pi e2 e1888)
private abbrev e1895 : Expr := (Expr.const 76 [Level.zero])
private abbrev e1896 : Expr := (Expr.app e1895 e1)
private abbrev e760 : Expr := (Expr.pi e9 e9)
private abbrev e2789 : Expr := (Expr.pi e9 e760)
private abbrev e2790 : Expr := (Expr.const 334 [])
private abbrev e45 : Expr := (Expr.bvar 3)
private abbrev e2791 : Expr := (Expr.app e2790 e45)
private abbrev e2792 : Expr := (Expr.app e2791 e8)
private abbrev e2793 : Expr := (Expr.pi e7 e2792)
private abbrev e2794 : Expr := (Expr.pi e7 e2793)
private abbrev e2795 : Expr := (Expr.pi e9 e2794)
private abbrev e2796 : Expr := (Expr.pi e9 e2795)
private abbrev e2797 : Expr := (Expr.app e2790 e7)
private abbrev e2798 : Expr := (Expr.app e2797 e5)
private abbrev e256 : Expr := (Expr.sort (Level.param 0))
private abbrev e2799 : Expr := (Expr.pi e2798 e256)
private abbrev e2813 : Expr := (Expr.app e2790 e8)
private abbrev e2814 : Expr := (Expr.app e2813 e7)
private abbrev e2800 : Expr := (Expr.const 335 [])
private abbrev e69 : Expr := (Expr.bvar 5)
private abbrev e2815 : Expr := (Expr.app e2800 e69)
private abbrev e50 : Expr := (Expr.bvar 4)
private abbrev e2816 : Expr := (Expr.app e2815 e50)
private abbrev e2817 : Expr := (Expr.app e2816 e7)
private abbrev e2818 : Expr := (Expr.app e2817 e5)
private abbrev e2819 : Expr := (Expr.app e45 e2818)
private abbrev e2820 : Expr := (Expr.pi e45 e2819)
private abbrev e2821 : Expr := (Expr.pi e45 e2820)
private abbrev e90 : Expr := (Expr.app e8 e7)
private abbrev e2822 : Expr := (Expr.pi e2821 e90)
private abbrev e2823 : Expr := (Expr.pi e2814 e2822)
private abbrev e2824 : Expr := (Expr.pi e2799 e2823)
private abbrev e2825 : Expr := (Expr.pi e9 e2824)
private abbrev e2826 : Expr := (Expr.pi e9 e2825)
private abbrev e4977 : Expr := (Expr.app e19 e5)
private abbrev e4978 : Expr := (Expr.pi e4977 e11)
private abbrev e4979 : Expr := (Expr.pi e0 e4978)
private abbrev e17 : Expr := (Expr.const 74 [Level.zero])
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e4980 : Expr := (Expr.pi e20 e29)
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e32 : Expr := (Expr.const 75 [])
private abbrev e33 : Expr := (Expr.app e18 e32)
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e4972 : Expr := (Expr.fvar 1 e1)
private abbrev e5315 : Expr := (Expr.app e541 e7)
private abbrev e5316 : Expr := (Expr.app e5315 e5)
private abbrev e5317 : Expr := (Expr.pi e5316 e8)
private abbrev e5318 : Expr := (Expr.pi e1 e5317)
private abbrev e5319 : Expr := (Expr.pi e0 e5318)
private abbrev e537 : Expr := (Expr.const 31 [Level.zero])
private abbrev e5320 : Expr := (Expr.pi e543 e1)
private abbrev e5321 : Expr := (Expr.pi e1 e5320)
private abbrev e538 : Expr := (Expr.app e537 e1)
private abbrev e555 : Expr := (Expr.const 32 [])
private abbrev e683 : Expr := (Expr.natLit 0)
private abbrev e6030 : Expr := (Expr.app e542 e683)
private abbrev e6031 : Expr := (Expr.pi e6030 e1)
private abbrev e684 : Expr := (Expr.app e538 e683)
private abbrev e685 : Expr := (Expr.app e555 e683)
private abbrev e686 : Expr := (Expr.app e684 e685)
private abbrev e11438 : Expr := (Expr.app e1895 e5)
private abbrev e11439 : Expr := (Expr.pi e11438 e11)
private abbrev e11440 : Expr := (Expr.pi e0 e11439)
private abbrev e1893 : Expr := (Expr.const 79 [Level.zero])
private abbrev e11441 : Expr := (Expr.pi e1896 e29)
private abbrev e1894 : Expr := (Expr.app e1893 e1)
private abbrev e1908 : Expr := (Expr.const 80 [])
private abbrev e1909 : Expr := (Expr.app e1894 e1908)
private abbrev e12559 : Expr := (Expr.app e33 e4972)
private abbrev e2836 : Expr := (Expr.app e1909 e686)
private abbrev e15980 : Expr := (Expr.app e2836 e4972)
private abbrev e15981 : Expr := (Expr.app e2790 e15980)
private abbrev e15982 : Expr := (Expr.app e12559 e4964)
private abbrev e15983 : Expr := (Expr.app e15981 e15982)
private abbrev e15984 : Expr := (Expr.pi e15983 e9)
private abbrev e15995 : Expr := (Expr.fvar 2 e15983)
private abbrev e15996 : Expr := (Expr.fvar 2 e15984)
private abbrev e16014 : Expr := (Expr.app e15981 e8)
private abbrev e16015 : Expr := (Expr.pi e7 e16014)
private abbrev e16016 : Expr := (Expr.pi e15980 e16015)
private abbrev e16017 : Expr := (Expr.pi e9 e16016)
private abbrev e15985 : Expr := (Expr.app e2800 e15980)
private abbrev e16018 : Expr := (Expr.pi e15982 e15983)
private abbrev e16019 : Expr := (Expr.pi e15980 e16018)
private abbrev e15986 : Expr := (Expr.app e15985 e15982)
private abbrev e16006 : Expr := (Expr.fvar 3 e15980)
private abbrev e16007 : Expr := (Expr.app e15986 e16006)
private abbrev e16011 : Expr := (Expr.fvar 4 e15982)
private abbrev e16012 : Expr := (Expr.app e16007 e16011)
private abbrev e16013 : Expr := (Expr.app e15996 e16012)
private abbrev e16008 : Expr := (Expr.app e16007 e5)
private abbrev e16009 : Expr := (Expr.app e15996 e16008)
private abbrev e16010 : Expr := (Expr.pi e15982 e16009)
private abbrev e15987 : Expr := (Expr.app e15986 e7)
private abbrev e15988 : Expr := (Expr.app e15987 e5)
private abbrev e15997 : Expr := (Expr.app e15996 e15988)
private abbrev e15998 : Expr := (Expr.pi e15982 e15997)
private abbrev e15999 : Expr := (Expr.pi e15980 e15998)
private abbrev e16003 : Expr := (Expr.fvar 3 e15983)
private abbrev e16004 : Expr := (Expr.app e15996 e16003)
private abbrev e16005 : Expr := (Expr.pi e15999 e16004)
private abbrev e16020 : Expr := (Expr.fvar 4 e15999)
private abbrev e16000 : Expr := (Expr.app e15996 e7)
private abbrev e16001 : Expr := (Expr.pi e15999 e16000)
private abbrev e16002 : Expr := (Expr.pi e15983 e16001)
private abbrev e15989 : Expr := (Expr.app e45 e15988)
private abbrev e15990 : Expr := (Expr.pi e15982 e15989)
private abbrev e15991 : Expr := (Expr.pi e15980 e15990)
private abbrev e15992 : Expr := (Expr.pi e15991 e90)
private abbrev e15993 : Expr := (Expr.pi e15983 e15992)
private abbrev e15994 : Expr := (Expr.pi e15984 e15993)
private abbrev e2837 : Expr := (Expr.app e2836 e5)
private abbrev e2838 : Expr := (Expr.app e2790 e2837)
private abbrev e2839 : Expr := (Expr.app e33 e5)
private abbrev e15963 : Expr := (Expr.app e2839 e4964)
private abbrev e15964 : Expr := (Expr.app e2838 e15963)
private abbrev e15965 : Expr := (Expr.pi e15964 e9)
private abbrev e2843 : Expr := (Expr.app e2836 e7)
private abbrev e2844 : Expr := (Expr.app e2790 e2843)
private abbrev e34 : Expr := (Expr.app e33 e7)
private abbrev e15966 : Expr := (Expr.app e34 e4964)
private abbrev e15967 : Expr := (Expr.app e2844 e15966)
private abbrev e2847 : Expr := (Expr.app e2836 e8)
private abbrev e46 : Expr := (Expr.app e33 e45)
private abbrev e15968 : Expr := (Expr.app e46 e4964)
private abbrev e2849 : Expr := (Expr.app e2836 e50)
private abbrev e2850 : Expr := (Expr.app e2800 e2849)
private abbrev e88 : Expr := (Expr.app e33 e50)
private abbrev e15969 : Expr := (Expr.app e88 e4964)
private abbrev e15970 : Expr := (Expr.app e2850 e15969)
private abbrev e15971 : Expr := (Expr.app e15970 e7)
private abbrev e15972 : Expr := (Expr.app e15971 e5)
private abbrev e15973 : Expr := (Expr.app e45 e15972)
private abbrev e15974 : Expr := (Expr.pi e15968 e15973)
private abbrev e15975 : Expr := (Expr.pi e2847 e15974)
private abbrev e15976 : Expr := (Expr.pi e15975 e90)
private abbrev e15977 : Expr := (Expr.pi e15967 e15976)
private abbrev e15978 : Expr := (Expr.pi e15965 e15977)
private abbrev e15979 : Expr := (Expr.pi e1 e15978)
private abbrev e2840 : Expr := (Expr.app e2839 e7)
private abbrev e2841 : Expr := (Expr.app e2838 e2840)
private abbrev e2842 : Expr := (Expr.pi e2841 e9)
private abbrev e2845 : Expr := (Expr.app e34 e8)
private abbrev e2846 : Expr := (Expr.app e2844 e2845)
private abbrev e2848 : Expr := (Expr.app e46 e50)
private abbrev e2851 : Expr := (Expr.app e88 e69)
private abbrev e2852 : Expr := (Expr.app e2850 e2851)
private abbrev e2853 : Expr := (Expr.app e2852 e7)
private abbrev e2854 : Expr := (Expr.app e2853 e5)
private abbrev e2855 : Expr := (Expr.app e45 e2854)
private abbrev e2856 : Expr := (Expr.pi e2848 e2855)
private abbrev e2857 : Expr := (Expr.pi e2847 e2856)
private abbrev e2858 : Expr := (Expr.pi e2857 e90)
private abbrev e2859 : Expr := (Expr.pi e2846 e2858)
private abbrev e2860 : Expr := (Expr.pi e2842 e2859)
private abbrev e2861 : Expr := (Expr.pi e1 e2860)
private abbrev e2862 : Expr := (Expr.pi e1 e2861)
private abbrev e16059 : Expr := (Expr.pi e2798 e9)
private abbrev e16060 : Expr := (Expr.pi e16059 e2823)
private abbrev e16061 : Expr := (Expr.pi e9 e16060)
private abbrev e16062 : Expr := (Expr.pi e9 e16061)
private abbrev e2863 : Expr := (Expr.const 1000 [Level.zero])
private abbrev e16063 : Expr := (Expr.app e15981 e5)
private abbrev e16064 : Expr := (Expr.pi e16063 e9)
private abbrev e16065 : Expr := (Expr.app e15981 e7)
private abbrev e16066 : Expr := (Expr.app e15985 e50)
private abbrev e16067 : Expr := (Expr.app e16066 e7)
private abbrev e16068 : Expr := (Expr.app e16067 e5)
private abbrev e16069 : Expr := (Expr.app e45 e16068)
private abbrev e16070 : Expr := (Expr.pi e45 e16069)
private abbrev e16071 : Expr := (Expr.pi e15980 e16070)
private abbrev e16072 : Expr := (Expr.pi e16071 e90)
private abbrev e16073 : Expr := (Expr.pi e16065 e16072)
private abbrev e16074 : Expr := (Expr.pi e16064 e16073)
private abbrev e16075 : Expr := (Expr.pi e9 e16074)
private abbrev e16033 : Expr := (Expr.app e2863 e15980)
private abbrev e16034 : Expr := (Expr.app e16033 e15982)
private abbrev e16044 : Expr := (Expr.app e15996 e5)
private abbrev e16045 : Expr := (Expr.lam e15983 e16044)
private abbrev e16076 : Expr := (Expr.app e16045 e15988)
private abbrev e16077 : Expr := (Expr.pi e15982 e16076)
private abbrev e16078 : Expr := (Expr.pi e15980 e16077)
private abbrev e16079 : Expr := (Expr.app e16045 e7)
private abbrev e16080 : Expr := (Expr.pi e16078 e16079)
private abbrev e16081 : Expr := (Expr.pi e15983 e16080)
private abbrev e16046 : Expr := (Expr.app e16034 e16045)
private abbrev e16082 : Expr := (Expr.app e16045 e16003)
private abbrev e16083 : Expr := (Expr.pi e16078 e16082)
private abbrev e16051 : Expr := (Expr.app e16046 e16003)
private abbrev e16084 : Expr := (Expr.fvar 5 e15980)
private abbrev e16090 : Expr := (Expr.app e15986 e16084)
private abbrev e16091 : Expr := (Expr.app e16090 e5)
private abbrev e16092 : Expr := (Expr.app e15996 e16091)
private abbrev e16093 : Expr := (Expr.pi e15982 e16092)
private abbrev e16085 : Expr := (Expr.app e16020 e16084)
private abbrev e16088 : Expr := (Expr.fvar 6 e15982)
private abbrev e16094 : Expr := (Expr.app e16090 e16088)
private abbrev e16095 : Expr := (Expr.app e15996 e16094)
private abbrev e16089 : Expr := (Expr.app e16085 e16088)
private abbrev e16086 : Expr := (Expr.app e16085 e5)
private abbrev e16087 : Expr := (Expr.lam e15982 e16086)
private abbrev e16054 : Expr := (Expr.app e16020 e7)
private abbrev e16055 : Expr := (Expr.app e16054 e5)
private abbrev e16056 : Expr := (Expr.lam e15982 e16055)
private abbrev e16057 : Expr := (Expr.lam e15980 e16056)
private abbrev e16098 : Expr := (Expr.app e16045 e16012)
private abbrev e16096 : Expr := (Expr.app e16045 e16008)
private abbrev e16097 : Expr := (Expr.pi e15982 e16096)
private abbrev e16058 : Expr := (Expr.app e16051 e16057)
private abbrev e16099 : Expr := (Expr.pi e15999 e16082)
private abbrev e91 : Expr := (Expr.app e90 e5)
private abbrev e16038 : Expr := (Expr.lam e15982 e91)
private abbrev e16039 : Expr := (Expr.lam e15980 e16038)
private abbrev e16052 : Expr := (Expr.app e16051 e16039)
private abbrev e16053 : Expr := (Expr.lam e15999 e16052)
private abbrev e16100 : Expr := (Expr.pi e15999 e16079)
private abbrev e16101 : Expr := (Expr.pi e15983 e16100)
private abbrev e16047 : Expr := (Expr.app e16046 e7)
private abbrev e16048 : Expr := (Expr.app e16047 e16039)
private abbrev e16049 : Expr := (Expr.lam e15999 e16048)
private abbrev e16050 : Expr := (Expr.lam e15983 e16049)
private abbrev e345 : Expr := (Expr.app e45 e5)
private abbrev e16035 : Expr := (Expr.lam e15983 e345)
private abbrev e16102 : Expr := (Expr.app e16035 e7)
private abbrev e16103 : Expr := (Expr.pi e15991 e16102)
private abbrev e16104 : Expr := (Expr.pi e15983 e16103)
private abbrev e16105 : Expr := (Expr.pi e15984 e16104)
private abbrev e16036 : Expr := (Expr.app e16034 e16035)
private abbrev e16037 : Expr := (Expr.app e16036 e7)
private abbrev e16040 : Expr := (Expr.app e16037 e16039)
private abbrev e16041 : Expr := (Expr.lam e15991 e16040)
private abbrev e16042 : Expr := (Expr.lam e15983 e16041)
private abbrev e16043 : Expr := (Expr.lam e15984 e16042)
private abbrev e2864 : Expr := (Expr.app e2836 e45)
private abbrev e2867 : Expr := (Expr.app e2790 e2864)
private abbrev e16022 : Expr := (Expr.app e2867 e15968)
private abbrev e16023 : Expr := (Expr.lam e16022 e345)
private abbrev e16106 : Expr := (Expr.app e16023 e7)
private abbrev e16107 : Expr := (Expr.pi e15975 e16106)
private abbrev e16108 : Expr := (Expr.pi e15967 e16107)
private abbrev e16109 : Expr := (Expr.pi e15965 e16108)
private abbrev e16110 : Expr := (Expr.pi e1 e16109)
private abbrev e2865 : Expr := (Expr.app e2863 e2864)
private abbrev e16021 : Expr := (Expr.app e2865 e15968)
private abbrev e16024 : Expr := (Expr.app e16021 e16023)
private abbrev e16025 : Expr := (Expr.app e16024 e7)
private abbrev e16026 : Expr := (Expr.lam e15969 e91)
private abbrev e16027 : Expr := (Expr.lam e2864 e16026)
private abbrev e16028 : Expr := (Expr.app e16025 e16027)
private abbrev e16029 : Expr := (Expr.lam e15975 e16028)
private abbrev e16030 : Expr := (Expr.lam e15967 e16029)
private abbrev e16031 : Expr := (Expr.lam e15965 e16030)
private abbrev e16032 : Expr := (Expr.lam e1 e16031)
private abbrev e2868 : Expr := (Expr.app e2867 e2848)
private abbrev e2869 : Expr := (Expr.lam e2868 e345)
private abbrev e16111 : Expr := (Expr.app e2869 e7)
private abbrev e16112 : Expr := (Expr.pi e2857 e16111)
private abbrev e16113 : Expr := (Expr.pi e2846 e16112)
private abbrev e16114 : Expr := (Expr.pi e2842 e16113)
private abbrev e16115 : Expr := (Expr.pi e1 e16114)
private abbrev e16116 : Expr := (Expr.pi e1 e16115)
private abbrev e2866 : Expr := (Expr.app e2865 e2848)
private abbrev e2870 : Expr := (Expr.app e2866 e2869)
private abbrev e2871 : Expr := (Expr.app e2870 e7)
private abbrev e2872 : Expr := (Expr.lam e2851 e91)
private abbrev e2873 : Expr := (Expr.lam e2864 e2872)
private abbrev e2874 : Expr := (Expr.app e2871 e2873)
private abbrev e2875 : Expr := (Expr.lam e2857 e2874)
private abbrev e2876 : Expr := (Expr.lam e2846 e2875)
private abbrev e2877 : Expr := (Expr.lam e2842 e2876)
private abbrev e2878 : Expr := (Expr.lam e1 e2877)
private abbrev e2879 : Expr := (Expr.lam e1 e2878)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 74 1 e13 0
  c4 : G.1.constType 75 0 e20 0
  c38 : G.1.constType 31 1 e532 0
  c40 : G.1.constType 32 0 e544 0
  c96 : G.1.constType 79 1 e1889 0
  c98 : G.1.constType 80 0 e1896 0
  c123 : G.1.constType 334 0 e2789 0
  c124 : G.1.constType 335 0 e2796 0
  c126 : G.1.constType 1000 1 e2826 0
  nat : Core.NatSlots G.1
  natAddr : G.1.natAddress 0 = true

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

private theorem h59 (s : Reads G) : Core.Check G.1 G.2 e4972 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h222 (s : Reads G) : Core.Check G.1 G.2 e9 e0 :=
  baseFull (.check_sort Level.zero ⟨by decide, by decide⟩)

private theorem h977 (s : Reads G) : Core.Check G.1 G.2 e537 e5319 :=
  baseFull (.check_const 31 1 0 [Level.zero] e532 e5319 rfl s.c38 (by lv) ⟨by decide, by decide⟩)

private theorem h984 (s : Reads G) : Core.Check G.1 G.2 e538 e5321 :=
  baseFull (.check_app e537 e1 e5319 e0 e5318 e0 e5321 (h977 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e5318 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h994 (s : Reads G) : Core.Check G.1 G.2 e555 e544 :=
  baseFull (.check_const 32 0 0 [] e544 e544 rfl s.c40 (by lv) ⟨by decide, by decide⟩)

private theorem h2677 (s : Reads G) : Core.Check G.1 G.2 e683 e1 :=
  baseFull (.check_nat 0 0 0 e0 (by unfold natBounded; decide) s.natAddr s.c1 s.nat ⟨by decide, by decide⟩)

private theorem h2682 (s : Reads G) : Core.Check G.1 G.2 e684 e6031 :=
  baseFull (.check_app e538 e683 e5321 e1 e5320 e1 e6031 (h984 s) (.inl rfl) (h2677 s) (fun h => (h rfl).elim) (by exact plugCorrect [e683] rfl e5320 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2683 (s : Reads G) : Core.Check G.1 G.2 e685 e6030 :=
  baseFull (.check_app e555 e683 e544 e1 e543 e1 e6030 (h994 s) (.inl rfl) (h2677 s) (fun h => (h rfl).elim) (by exact plugCorrect [e683] rfl e543 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2685 (s : Reads G) : Core.Check G.1 G.2 e686 e1 :=
  baseFull (.check_app e684 e685 e6031 e6030 e1 e6030 e1 (h2682 s) (.inl rfl) (h2683 s) (fun h => (h rfl).elim) (by exact plugCorrect [e685] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16696 (s : Reads G) : Core.Check G.1 G.2 e1893 e11440 :=
  baseFull (.check_const 79 1 0 [Level.zero] e1889 e11440 rfl s.c96 (by lv) ⟨by decide, by decide⟩)

private theorem h16700 (s : Reads G) : Core.Check G.1 G.2 e1894 e11441 :=
  baseFull (.check_app e1893 e1 e11440 e0 e11439 e0 e11441 (h16696 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e11439 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16702 (s : Reads G) : Core.Check G.1 G.2 e1908 e1896 :=
  baseFull (.check_const 80 0 0 [] e1896 e1896 rfl s.c98 (by lv) ⟨by decide, by decide⟩)

private theorem h16704 (s : Reads G) : Core.Check G.1 G.2 e1909 e29 :=
  baseFull (.check_app e1894 e1908 e11441 e1896 e29 e1896 e29 (h16700 s) (.inl rfl) (h16702 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1908] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20643 (s : Reads G) : Core.Check G.1 G.2 e12559 e28 :=
  baseFull (.check_app e33 e4972 e29 e1 e28 e1 e28 (h55 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28539 (s : Reads G) : Core.Check G.1 G.2 e2790 e2789 :=
  baseFull (.check_const 334 0 0 [] e2789 e2789 rfl s.c123 (by lv) ⟨by decide, by decide⟩)

private theorem h28850 (s : Reads G) : Core.Check G.1 G.2 e2800 e2796 :=
  baseFull (.check_const 335 0 0 [] e2796 e2796 rfl s.c124 (by lv) ⟨by decide, by decide⟩)

private theorem h29431 (s : Reads G) : Core.Check G.1 G.2 e2836 e28 :=
  baseFull (.check_app e1909 e686 e29 e1 e28 e1 e28 (h16704 s) (.inl rfl) (h2685 s) (fun h => (h rfl).elim) (by exact plugCorrect [e686] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29432 (s : Reads G) : Core.Check G.1 G.2 e15980 e9 :=
  baseFull (.check_app e2836 e4972 e28 e1 e9 e1 e9 (h29431 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29434 (s : Reads G) : Core.Check G.1 G.2 e15981 e760 :=
  baseFull (.check_app e2790 e15980 e2789 e9 e760 e9 e760 (h28539 s) (.inl rfl) (h29432 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15980] rfl e760 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29435 (s : Reads G) : Core.Check G.1 G.2 e15982 e9 :=
  baseFull (.check_app e12559 e4964 e28 e1 e9 e1 e9 (h20643 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29437 (s : Reads G) : Core.Check G.1 G.2 e15983 e9 :=
  baseFull (.check_app e15981 e15982 e760 e9 e9 e9 e9 (h29434 s) (.inl rfl) (h29435 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15982] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29439 (s : Reads G) : Core.Check G.1 G.2 e15984 e0 :=
  baseFull (.check_pi e15983 e9 e9 e9 e0 2 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e15995] rfl e9 0 (by decide)) (h29437 s) (.inl rfl) (h222 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h29476 (s : Reads G) : Core.Check G.1 G.2 e15996 e15984 :=
  baseFull (.check_fvar 2 e15984 ⟨by decide, by decide⟩)

private theorem h29489 (s : Reads G) : Core.Check G.1 G.2 e15985 e16017 :=
  baseFull (.check_app e2800 e15980 e2796 e9 e2795 e9 e16017 (h28850 s) (.inl rfl) (h29432 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15980] rfl e2795 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29498 (s : Reads G) : Core.Check G.1 G.2 e15986 e16019 :=
  baseFull (.check_app e15985 e15982 e16017 e9 e16016 e9 e16019 (h29489 s) (.inl rfl) (h29435 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15982] rfl e16016 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29499 (s : Reads G) : Core.Check G.1 G.2 e16006 e15980 :=
  baseFull (.check_fvar 3 e15980 ⟨by decide, by decide⟩)

private theorem h29501 (s : Reads G) : Core.Check G.1 G.2 e16007 e16018 :=
  baseFull (.check_app e15986 e16006 e16019 e15980 e16018 e15980 e16018 (h29498 s) (.inl rfl) (h29499 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16006] rfl e16018 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29502 (s : Reads G) : Core.Check G.1 G.2 e16011 e15982 :=
  baseFull (.check_fvar 4 e15982 ⟨by decide, by decide⟩)

private theorem h29504 (s : Reads G) : Core.Check G.1 G.2 e16012 e15983 :=
  baseFull (.check_app e16007 e16011 e16018 e15982 e15983 e15982 e15983 (h29501 s) (.inl rfl) (h29502 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16011] rfl e15983 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29506 (s : Reads G) : Core.Check G.1 G.2 e16013 e9 :=
  baseFull (.check_app e15996 e16012 e15984 e15983 e9 e15983 e9 (h29476 s) (.inl rfl) (h29504 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16012] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29507 (s : Reads G) : Core.Check G.1 G.2 e16010 e9 :=
  baseFull (.check_pi e15982 e16009 e16013 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e16011] rfl e16009 0 (by decide)) (h29435 s) (.inl rfl) (h29506 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h29508 (s : Reads G) : Core.Check G.1 G.2 e15999 e9 :=
  baseFull (.check_pi e15980 e15998 e16010 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e16006] rfl e15998 0 (by decide)) (h29432 s) (.inl rfl) (h29507 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h29510 (s : Reads G) : Core.Check G.1 G.2 e16003 e15983 :=
  baseFull (.check_fvar 3 e15983 ⟨by decide, by decide⟩)

private theorem h29512 (s : Reads G) : Core.Check G.1 G.2 e16004 e9 :=
  baseFull (.check_app e15996 e16003 e15984 e15983 e9 e15983 e9 (h29476 s) (.inl rfl) (h29510 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16003] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29513 (s : Reads G) : Core.Check G.1 G.2 e16005 e9 :=
  baseFull (.check_pi e15999 e16004 e16004 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e16020] rfl e16004 0 (by decide)) (h29508 s) (.inl rfl) (h29512 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h29514 (s : Reads G) : Core.Check G.1 G.2 e16002 e9 :=
  baseFull (.check_pi e15983 e16001 e16005 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e16003] rfl e16001 0 (by decide)) (h29437 s) (.inl rfl) (h29513 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h29515 (s : Reads G) : Core.Check G.1 G.2 e15994 e9 :=
  baseFull (.check_pi e15984 e15993 e16002 e0 e9 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e15996] rfl e15993 0 (by decide)) (h29439 s) (.inl rfl) (h29514 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h29516 (s : Reads G) : Core.Check G.1 G.2 e15979 e9 :=
  baseFull (.check_pi e1 e15978 e15994 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4972] rfl e15978 0 (by decide)) (h1 s) (.inl rfl) (h29515 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h29517 (s : Reads G) : Core.Check G.1 G.2 e2862 e9 :=
  baseFull (.check_pi e1 e2861 e15979 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4964] rfl e2861 0 (by decide)) (h1 s) (.inl rfl) (h29516 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h29587 (s : Reads G) : Core.Check G.1 G.2 e2863 e16062 :=
  baseFull (.check_const 1000 1 0 [Level.zero] e2826 e16062 rfl s.c126 (by lv) ⟨by decide, by decide⟩)

private theorem h29617 (s : Reads G) : Core.Check G.1 G.2 e16033 e16075 :=
  baseFull (.check_app e2863 e15980 e16062 e9 e16061 e9 e16075 (h29587 s) (.inl rfl) (h29432 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15980] rfl e16061 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29642 (s : Reads G) : Core.Check G.1 G.2 e16034 e15994 :=
  baseFull (.check_app e16033 e15982 e16075 e9 e16074 e9 e15994 (h29617 s) (.inl rfl) (h29435 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15982] rfl e16074 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29647 (s : Reads G) : Core.Check G.1 G.2 e16045 e15984 :=
  baseFull (.check_lam e15983 e16044 e16004 e9 e9 e9 3 Level.zero (by decide) (by exact plugCorrect [e16003] rfl e16044 0 (by decide)) (h29437 s) (.inl rfl) (h29512 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h29662 (s : Reads G) : Core.Check G.1 G.2 e16046 e16081 :=
  baseFull (.check_app e16034 e16045 e15994 e15984 e15993 e15984 e16081 (h29642 s) (.inl rfl) (h29647 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16045] rfl e15993 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29667 (s : Reads G) : Core.Check G.1 G.2 e16051 e16083 :=
  baseFull (.check_app e16046 e16003 e16081 e15983 e16080 e15983 e16083 (h29662 s) (.inl rfl) (h29510 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16003] rfl e16080 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29680 (s : Reads G) : Core.Check G.1 G.2 e16020 e15999 :=
  baseFull (.check_fvar 4 e15999 ⟨by decide, by decide⟩)

private theorem h29681 (s : Reads G) : Core.Check G.1 G.2 e16084 e15980 :=
  baseFull (.check_fvar 5 e15980 ⟨by decide, by decide⟩)

private theorem h29688 (s : Reads G) : Core.Check G.1 G.2 e16085 e16093 :=
  baseFull (.check_app e16020 e16084 e15999 e15980 e15998 e15980 e16093 (h29680 s) (.inl rfl) (h29681 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16084] rfl e15998 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29689 (s : Reads G) : Core.Check G.1 G.2 e16088 e15982 :=
  baseFull (.check_fvar 6 e15982 ⟨by decide, by decide⟩)

private theorem h29694 (s : Reads G) : Core.Check G.1 G.2 e16089 e16095 :=
  baseFull (.check_app e16085 e16088 e16093 e15982 e16092 e15982 e16095 (h29688 s) (.inl rfl) (h29689 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16088] rfl e16092 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29700 (s : Reads G) : Core.Check G.1 G.2 e16087 e16093 :=
  baseFull (.check_lam e15982 e16086 e16089 e16095 e16092 e9 6 Level.zero (by decide) (by exact plugCorrect [e16088] rfl e16086 0 (by decide)) (h29435 s) (.inl rfl) (h29694 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h29710 (s : Reads G) : Core.Check G.1 G.2 e16057 e15999 :=
  baseFull (.check_lam e15980 e16056 e16087 e16093 e15998 e9 5 Level.zero (by decide) (by exact plugCorrect [e16084] rfl e16056 0 (by decide)) (h29432 s) (.inl rfl) (h29700 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h29720 (s : Reads G) : Core.Red G.1 G.2 e16098 e16013 :=
  baseFull (.red_beta e15983 e16044 e16012 e16013 (by exact plugCorrect [e16012] rfl e16044 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29724 (s : Reads G) : Core.DefEq G.1 G.2 e16098 e16013 true :=
  baseFull (.defeq_red e16098 e16013 e16013 true true false (h29720 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e15996 [e16012] (Spine.spine_app _ e16012 _ [] (Spine.spine_head e15996 (fun _ _ h => nomatch h))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h29725 (s : Reads G) : Core.DefEq G.1 G.2 e16013 e16098 true :=
  baseFull (.defeq_symm e16013 e16098 true true (h29724 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h29726 (s : Reads G) : Core.DefEq G.1 G.2 e16010 e16097 true :=
  baseFull (.defeq_pi e15982 e15982 e16009 e16096 e16013 e16098 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e16011] rfl e16009 0 (by decide)) (by exact plugCorrect [e16011] rfl e16096 0 (by decide)) (fun _ => h29725 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h29727 (s : Reads G) : Core.DefEq G.1 G.2 e15999 e16078 true :=
  baseFull (.defeq_pi e15980 e15980 e15998 e16077 e16010 e16097 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e16006] rfl e15998 0 (by decide)) (by exact plugCorrect [e16006] rfl e16077 0 (by decide)) (fun _ => h29726 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h29729 (s : Reads G) : Core.Check G.1 G.2 e16058 e16082 :=
  baseFull (.check_app e16051 e16057 e16083 e16078 e16082 e15999 e16082 (h29667 s) (.inl rfl) (h29710 s) (fun _ => h29727 s) (by exact plugCorrect [e16057] rfl e16082 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29731 (s : Reads G) : Core.Check G.1 G.2 e16053 e16099 :=
  baseFull (.check_lam e15999 e16052 e16058 e16082 e16082 e9 4 Level.zero (by decide) (by exact plugCorrect [e16020] rfl e16052 0 (by decide)) (h29508 s) (.inl rfl) (h29729 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h29737 (s : Reads G) : Core.Check G.1 G.2 e16050 e16101 :=
  baseFull (.check_lam e15983 e16049 e16053 e16099 e16100 e9 3 Level.zero (by decide) (by exact plugCorrect [e16003] rfl e16049 0 (by decide)) (h29437 s) (.inl rfl) (h29731 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h29754 (s : Reads G) : Core.Check G.1 G.2 e16043 e16105 :=
  baseFull (.check_lam e15984 e16042 e16050 e16101 e16104 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e15996] rfl e16042 0 (by decide)) (h29439 s) (.inl rfl) (h29737 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h29801 (s : Reads G) : Core.Check G.1 G.2 e16032 e16110 :=
  baseFull (.check_lam e1 e16031 e16043 e16105 e16109 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e16031 0 (by decide)) (h1 s) (.inl rfl) (h29754 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h29834 (s : Reads G) : Core.Check G.1 G.2 e2879 e16116 :=
  baseFull (.check_lam e1 e2878 e16032 e16110 e16115 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e2878 0 (by decide)) (h1 s) (.inl rfl) (h29801 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h29849 (s : Reads G) : Core.Red G.1 G.2 e16082 e16004 :=
  baseFull (.red_beta e15983 e16044 e16003 e16004 (by exact plugCorrect [e16003] rfl e16044 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29852 (s : Reads G) : Core.DefEq G.1 G.2 e16082 e16004 true :=
  baseFull (.defeq_red e16082 e16004 e16004 true true false (h29849 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e15996 [e16003] (Spine.spine_app _ e16003 _ [] (Spine.spine_head e15996 (fun _ _ h => nomatch h))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h29853 (s : Reads G) : Core.DefEq G.1 G.2 e16099 e16005 true :=
  baseFull (.defeq_pi e15999 e15999 e16082 e16004 e16082 e16004 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e16020] rfl e16082 0 (by decide)) (by exact plugCorrect [e16020] rfl e16004 0 (by decide)) (fun _ => h29852 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h29854 (s : Reads G) : Core.DefEq G.1 G.2 e16101 e16002 true :=
  baseFull (.defeq_pi e15983 e15983 e16100 e16001 e16099 e16005 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e16003] rfl e16100 0 (by decide)) (by exact plugCorrect [e16003] rfl e16001 0 (by decide)) (fun _ => h29853 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h29855 (s : Reads G) : Core.DefEq G.1 G.2 e16105 e15994 true :=
  baseFull (.defeq_pi e15984 e15984 e16104 e15993 e16101 e16002 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e15996] rfl e16104 0 (by decide)) (by exact plugCorrect [e15996] rfl e15993 0 (by decide)) (fun _ => h29854 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h29856 (s : Reads G) : Core.DefEq G.1 G.2 e16110 e15979 true :=
  baseFull (.defeq_pi e1 e1 e16109 e15978 e16105 e15994 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4972] rfl e16109 0 (by decide)) (by exact plugCorrect [e4972] rfl e15978 0 (by decide)) (fun _ => h29855 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h29857 (s : Reads G) : Core.DefEq G.1 G.2 e16116 e2862 true :=
  baseFull (.defeq_pi e1 e1 e16115 e2861 e16110 e15979 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e16115 0 (by decide)) (by exact plugCorrect [e4964] rfl e2861 0 (by decide)) (fun _ => h29856 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e2862
def declValue : Expr := e2879
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "div_rec_lemma") "match_1_1"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h29517 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h29834 s,.inr (relax (h29857 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 334 => (ConLeche.Name.str .anonymous "And")
  | 1000 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "And") "casesOn")
  | 335 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "And") "intro")
  | 74 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LE") "le")
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 31 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "OfNat") "ofNat")
  | 75 => (ConLeche.Name.str .anonymous "instLENat")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | 32 => (ConLeche.Name.str .anonymous "instOfNatNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 999).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 999)) := by decide

end VLean.TermAdmission.NatProof_privateInitPrelude0NatDiv_rec_lemmaMatch_1_1

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofNatLt_of_lt_of_le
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
private abbrev e36 : Expr := (Expr.pi e1 e1)
private abbrev e1886 : Expr := (Expr.const 76 [(Level.param 0)])
private abbrev e1887 : Expr := (Expr.app e1886 e5)
private abbrev e1888 : Expr := (Expr.pi e1887 e11)
private abbrev e1889 : Expr := (Expr.pi e2 e1888)
private abbrev e1895 : Expr := (Expr.const 76 [Level.zero])
private abbrev e1896 : Expr := (Expr.app e1895 e1)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e17 : Expr := (Expr.const 74 [Level.zero])
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e32 : Expr := (Expr.const 75 [])
private abbrev e33 : Expr := (Expr.app e18 e32)
private abbrev e109 : Expr := (Expr.app e33 e8)
private abbrev e665 : Expr := (Expr.app e109 e7)
private abbrev e50 : Expr := (Expr.bvar 4)
private abbrev e88 : Expr := (Expr.app e33 e50)
private abbrev e2690 : Expr := (Expr.app e88 e8)
private abbrev e2691 : Expr := (Expr.pi e665 e2690)
private abbrev e2692 : Expr := (Expr.pi e665 e2691)
private abbrev e2693 : Expr := (Expr.pi e1 e2692)
private abbrev e2694 : Expr := (Expr.pi e1 e2693)
private abbrev e2695 : Expr := (Expr.pi e1 e2694)
private abbrev e14 : Expr := (Expr.proj 71 0 e5)
private abbrev e15 : Expr := (Expr.lam e6 e14)
private abbrev e16 : Expr := (Expr.lam e2 e15)
private abbrev e26 : Expr := (Expr.const 72 [Level.zero])
private abbrev e27 : Expr := (Expr.app e26 e1)
private abbrev e30 : Expr := (Expr.const 65 [])
private abbrev e31 : Expr := (Expr.app e27 e30)
private abbrev e1890 : Expr := (Expr.proj 76 0 e5)
private abbrev e1891 : Expr := (Expr.lam e1887 e1890)
private abbrev e1892 : Expr := (Expr.lam e2 e1891)
private abbrev e1900 : Expr := (Expr.const 77 [Level.zero])
private abbrev e1901 : Expr := (Expr.app e1900 e1)
private abbrev e1906 : Expr := (Expr.const 70 [])
private abbrev e1907 : Expr := (Expr.app e1901 e1906)
private abbrev e37 : Expr := (Expr.const 2 [])
private abbrev e40 : Expr := (Expr.app e37 e7)
private abbrev e1902 : Expr := (Expr.app e30 e40)
private abbrev e1903 : Expr := (Expr.app e1902 e5)
private abbrev e1904 : Expr := (Expr.lam e1 e1903)
private abbrev e1905 : Expr := (Expr.lam e1 e1904)
private abbrev e4977 : Expr := (Expr.app e19 e5)
private abbrev e4978 : Expr := (Expr.pi e4977 e11)
private abbrev e4979 : Expr := (Expr.pi e0 e4978)
private abbrev e4980 : Expr := (Expr.pi e20 e29)
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e4972 : Expr := (Expr.fvar 1 e1)
private abbrev e4967 : Expr := (Expr.app e37 e4964)
private abbrev e5091 : Expr := (Expr.lam e4977 e14)
private abbrev e5092 : Expr := (Expr.lam e0 e5091)
private abbrev e5093 : Expr := (Expr.app e5092 e1)
private abbrev e5094 : Expr := (Expr.app e5093 e32)
private abbrev e5097 : Expr := (Expr.lam e20 e14)
private abbrev e5098 : Expr := (Expr.app e5097 e32)
private abbrev e5099 : Expr := (Expr.proj 71 0 e32)
private abbrev e5256 : Expr := (Expr.app e5094 e4967)
private abbrev e4968 : Expr := (Expr.app e33 e4967)
private abbrev e5258 : Expr := (Expr.app e5099 e4967)
private abbrev e5243 : Expr := (Expr.app e30 e4967)
private abbrev e5965 : Expr := (Expr.fvar 2 e1)
private abbrev e11438 : Expr := (Expr.app e1895 e5)
private abbrev e11439 : Expr := (Expr.pi e11438 e11)
private abbrev e11440 : Expr := (Expr.pi e0 e11439)
private abbrev e1893 : Expr := (Expr.const 79 [Level.zero])
private abbrev e11441 : Expr := (Expr.pi e1896 e29)
private abbrev e1894 : Expr := (Expr.app e1893 e1)
private abbrev e1908 : Expr := (Expr.const 80 [])
private abbrev e1909 : Expr := (Expr.app e1894 e1908)
private abbrev e11432 : Expr := (Expr.app e1909 e4964)
private abbrev e11436 : Expr := (Expr.app e11432 e4972)
private abbrev e11455 : Expr := (Expr.app e5256 e4972)
private abbrev e11449 : Expr := (Expr.app e4968 e4972)
private abbrev e11456 : Expr := (Expr.lam e11438 e1890)
private abbrev e11457 : Expr := (Expr.lam e0 e11456)
private abbrev e11458 : Expr := (Expr.app e11457 e1)
private abbrev e11459 : Expr := (Expr.app e11458 e1908)
private abbrev e11460 : Expr := (Expr.app e11459 e4964)
private abbrev e11461 : Expr := (Expr.app e11460 e4972)
private abbrev e11462 : Expr := (Expr.lam e1896 e1890)
private abbrev e11463 : Expr := (Expr.app e11462 e1908)
private abbrev e11464 : Expr := (Expr.proj 76 0 e1908)
private abbrev e11465 : Expr := (Expr.app e11464 e4964)
private abbrev e11466 : Expr := (Expr.app e11465 e4972)
private abbrev e11467 : Expr := (Expr.app e5258 e4972)
private abbrev e11468 : Expr := (Expr.app e5243 e4972)
private abbrev e11469 : Expr := (Expr.app e1906 e4964)
private abbrev e11470 : Expr := (Expr.app e11469 e4972)
private abbrev e11471 : Expr := (Expr.app e1905 e4964)
private abbrev e11472 : Expr := (Expr.app e11471 e4972)
private abbrev e5276 : Expr := (Expr.app e5243 e5)
private abbrev e11473 : Expr := (Expr.lam e1 e5276)
private abbrev e11474 : Expr := (Expr.app e11473 e4972)
private abbrev e11651 : Expr := (Expr.app e11432 e5965)
private abbrev e12559 : Expr := (Expr.app e33 e4972)
private abbrev e12629 : Expr := (Expr.app e12559 e5965)
private abbrev e15702 : Expr := (Expr.pi e12629 e11651)
private abbrev e12632 : Expr := (Expr.fvar 3 e12629)
private abbrev e15703 : Expr := (Expr.pi e11436 e15702)
private abbrev e15704 : Expr := (Expr.fvar 3 e11436)
private abbrev e12560 : Expr := (Expr.app e12559 e7)
private abbrev e15694 : Expr := (Expr.app e11432 e8)
private abbrev e15699 : Expr := (Expr.pi e12560 e15694)
private abbrev e15700 : Expr := (Expr.pi e11436 e15699)
private abbrev e15701 : Expr := (Expr.pi e1 e15700)
private abbrev e15693 : Expr := (Expr.app e11432 e7)
private abbrev e15695 : Expr := (Expr.pi e665 e15694)
private abbrev e15696 : Expr := (Expr.pi e15693 e15695)
private abbrev e15697 : Expr := (Expr.pi e1 e15696)
private abbrev e15698 : Expr := (Expr.pi e1 e15697)
private abbrev e1981 : Expr := (Expr.app e1909 e8)
private abbrev e2775 : Expr := (Expr.app e1981 e7)
private abbrev e1983 : Expr := (Expr.app e1909 e50)
private abbrev e2776 : Expr := (Expr.app e1983 e8)
private abbrev e2777 : Expr := (Expr.pi e665 e2776)
private abbrev e2778 : Expr := (Expr.pi e2775 e2777)
private abbrev e2779 : Expr := (Expr.pi e1 e2778)
private abbrev e2780 : Expr := (Expr.pi e1 e2779)
private abbrev e2781 : Expr := (Expr.pi e1 e2780)
private abbrev e2782 : Expr := (Expr.const 981 [])
private abbrev e15714 : Expr := (Expr.app e4968 e7)
private abbrev e6602 : Expr := (Expr.app e4968 e8)
private abbrev e15715 : Expr := (Expr.pi e665 e6602)
private abbrev e15716 : Expr := (Expr.pi e15714 e15715)
private abbrev e15717 : Expr := (Expr.pi e1 e15716)
private abbrev e15718 : Expr := (Expr.pi e1 e15717)
private abbrev e15705 : Expr := (Expr.app e2782 e4967)
private abbrev e15719 : Expr := (Expr.pi e12560 e6602)
private abbrev e15720 : Expr := (Expr.pi e11449 e15719)
private abbrev e15721 : Expr := (Expr.pi e1 e15720)
private abbrev e15710 : Expr := (Expr.app e15705 e4972)
private abbrev e15722 : Expr := (Expr.app e4968 e5965)
private abbrev e15723 : Expr := (Expr.pi e12629 e15722)
private abbrev e15724 : Expr := (Expr.pi e11449 e15723)
private abbrev e15713 : Expr := (Expr.app e15710 e5965)
private abbrev e15711 : Expr := (Expr.app e15710 e5)
private abbrev e15712 : Expr := (Expr.lam e1 e15711)
private abbrev e15706 : Expr := (Expr.app e15705 e7)
private abbrev e15707 : Expr := (Expr.app e15706 e5)
private abbrev e15708 : Expr := (Expr.lam e1 e15707)
private abbrev e15709 : Expr := (Expr.lam e1 e15708)
private abbrev e38 : Expr := (Expr.app e37 e8)
private abbrev e39 : Expr := (Expr.app e33 e38)
private abbrev e3026 : Expr := (Expr.app e39 e7)
private abbrev e51 : Expr := (Expr.app e37 e50)
private abbrev e52 : Expr := (Expr.app e33 e51)
private abbrev e15725 : Expr := (Expr.app e52 e8)
private abbrev e15726 : Expr := (Expr.pi e665 e15725)
private abbrev e15727 : Expr := (Expr.pi e3026 e15726)
private abbrev e15728 : Expr := (Expr.pi e1 e15727)
private abbrev e15729 : Expr := (Expr.pi e1 e15728)
private abbrev e15730 : Expr := (Expr.pi e1 e15729)
private abbrev e2783 : Expr := (Expr.app e2782 e38)
private abbrev e2784 : Expr := (Expr.app e2783 e7)
private abbrev e2785 : Expr := (Expr.app e2784 e5)
private abbrev e2786 : Expr := (Expr.lam e1 e2785)
private abbrev e2787 : Expr := (Expr.lam e1 e2786)
private abbrev e2788 : Expr := (Expr.lam e1 e2787)
private abbrev e15732 : Expr := (Expr.app e5256 e5965)
private abbrev e15733 : Expr := (Expr.app e11460 e5965)
private abbrev e15734 : Expr := (Expr.app e11465 e5965)
private abbrev e15735 : Expr := (Expr.app e5258 e5965)
private abbrev e15736 : Expr := (Expr.app e5243 e5965)
private abbrev e15737 : Expr := (Expr.app e11469 e5965)
private abbrev e15738 : Expr := (Expr.app e11471 e5965)
private abbrev e15739 : Expr := (Expr.app e11473 e5965)
private abbrev e15731 : Expr := (Expr.fvar 3 e11449)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 74 1 e13 0
  c4 : G.1.constType 75 0 e20 0
  c7 : G.1.constType 2 0 e36 0
  c96 : G.1.constType 79 1 e1889 0
  c98 : G.1.constType 80 0 e1896 0
  c100 : G.1.constType 70 0 e29 0
  c121 : G.1.constType 981 0 e2695 0
  v2 : G.1.constValue 74 e16 0
  v4 : G.1.constValue 75 e31 0
  v96 : G.1.constValue 79 e1892 0
  v98 : G.1.constValue 80 e1907 0
  v100 : G.1.constValue 70 e1905 0
  plain2 : G.1.natOpClass 74 = 0
  elim2 : G.1.eliminator 74 = false
  plain4 : G.1.natOpClass 75 = 0
  elim4 : G.1.eliminator 75 = false
  plain6 : G.1.natOpClass 65 = 0
  elim6 : G.1.eliminator 65 = false
  plain96 : G.1.natOpClass 79 = 0
  elim96 : G.1.eliminator 79 = false
  plain98 : G.1.natOpClass 80 = 0
  elim98 : G.1.eliminator 80 = false
  plain100 : G.1.natOpClass 70 = 0
  elim100 : G.1.eliminator 70 = false
  le : NatWitnessLE.Slots G
  lt : NatWitnessLT.Slots G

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

private theorem h59 (s : Reads G) : Core.Check G.1 G.2 e4972 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h64 (s : Reads G) : Core.Check G.1 G.2 e37 e36 :=
  baseFull (.check_const 2 0 0 [] e36 e36 rfl s.c7 (by lv) ⟨by decide, by decide⟩)

private theorem h65 (s : Reads G) : Core.Check G.1 G.2 e4967 e1 :=
  baseFull (.check_app e37 e4964 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h366 (s : Reads G) : Core.Red G.1 G.2 e17 e5092 :=
  baseFull (.red_delta 74 1 0 [Level.zero] e16 e13 e5092 rfl s.plain2 s.elim2 s.v2 s.c2 (by lv) ⟨by decide, by decide⟩)

private theorem h367 (s : Reads G) : Core.Red G.1 G.2 e18 e5093 :=
  baseFull (.red_app e17 e5092 e1 (h366 s) ⟨by decide, by decide⟩)

private theorem h368 (s : Reads G) : Core.Red G.1 G.2 e33 e5094 :=
  baseFull (.red_app e18 e5093 e32 (h367 s) ⟨by decide, by decide⟩)

private theorem h373 (s : Reads G) : Core.Red G.1 G.2 e5093 e5097 :=
  baseFull (.red_beta e0 e5091 e1 e5097 (by exact plugCorrect [e1] rfl e5091 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h374 (s : Reads G) : Core.Red G.1 G.2 e5094 e5098 :=
  baseFull (.red_app e5093 e5097 e32 (h373 s) ⟨by decide, by decide⟩)

private theorem h378 (s : Reads G) : Core.Red G.1 G.2 e5098 e5099 :=
  baseFull (.red_beta e20 e14 e32 e5099 (by exact plugCorrect [e32] rfl e14 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h379 (s : Reads G) : Core.Red G.1 G.2 e5094 e5099 :=
  baseFull (.red_trans e5094 e5098 e5099 (h374 s) (h378 s) ⟨by decide, by decide⟩)

private theorem h383 (s : Reads G) : Core.Red G.1 G.2 e32 e31 :=
  baseFull (.red_delta 75 0 0 [] e31 e20 e31 rfl s.plain4 s.elim4 s.v4 s.c4 (by lv) ⟨by decide, by decide⟩)

private theorem h389 (s : Reads G) : Core.Red G.1 G.2 e5099 e30 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 71 0 e32 e31 e30 (.inr (h383 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨72,1,1,0,0,[Level.zero],[e1,e30],s.le.fields,by decide,s.le.parent,IotaWitness.spine 72 [Level.zero] [e1,e30],getOfLookup rfl,⟨rfl,⟨0,s.le.data⟩,rfl,s.le.universes.symm⟩⟩

private theorem h785 (s : Reads G) : Core.Red G.1 G.2 e4968 e5256 :=
  baseFull (.red_app e33 e5094 e4967 (h368 s) ⟨by decide, by decide⟩)

private theorem h787 (s : Reads G) : Core.Red G.1 G.2 e5256 e5258 :=
  baseFull (.red_app e5094 e5099 e4967 (h379 s) ⟨by decide, by decide⟩)

private theorem h789 (s : Reads G) : Core.Red G.1 G.2 e5258 e5243 :=
  baseFull (.red_app e5099 e30 e4967 (h389 s) ⟨by decide, by decide⟩)

private theorem h2540 (s : Reads G) : Core.Check G.1 G.2 e5965 e1 :=
  baseFull (.check_fvar 2 e1 ⟨by decide, by decide⟩)

private theorem h16696 (s : Reads G) : Core.Check G.1 G.2 e1893 e11440 :=
  baseFull (.check_const 79 1 0 [Level.zero] e1889 e11440 rfl s.c96 (by lv) ⟨by decide, by decide⟩)

private theorem h16700 (s : Reads G) : Core.Check G.1 G.2 e1894 e11441 :=
  baseFull (.check_app e1893 e1 e11440 e0 e11439 e0 e11441 (h16696 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e11439 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16702 (s : Reads G) : Core.Check G.1 G.2 e1908 e1896 :=
  baseFull (.check_const 80 0 0 [] e1896 e1896 rfl s.c98 (by lv) ⟨by decide, by decide⟩)

private theorem h16704 (s : Reads G) : Core.Check G.1 G.2 e1909 e29 :=
  baseFull (.check_app e1894 e1908 e11441 e1896 e29 e1896 e29 (h16700 s) (.inl rfl) (h16702 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1908] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16705 (s : Reads G) : Core.Check G.1 G.2 e11432 e28 :=
  baseFull (.check_app e1909 e4964 e29 e1 e28 e1 e28 (h16704 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16706 (s : Reads G) : Core.Check G.1 G.2 e11436 e9 :=
  baseFull (.check_app e11432 e4972 e28 e1 e9 e1 e9 (h16705 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16743 (s : Reads G) : Core.Red G.1 G.2 e11449 e11455 :=
  baseFull (.red_app e4968 e5256 e4972 (h785 s) ⟨by decide, by decide⟩)

private theorem h16747 (s : Reads G) : Core.Red G.1 G.2 e1893 e11457 :=
  baseFull (.red_delta 79 1 0 [Level.zero] e1892 e1889 e11457 rfl s.plain96 s.elim96 s.v96 s.c96 (by lv) ⟨by decide, by decide⟩)

private theorem h16748 (s : Reads G) : Core.Red G.1 G.2 e1894 e11458 :=
  baseFull (.red_app e1893 e11457 e1 (h16747 s) ⟨by decide, by decide⟩)

private theorem h16749 (s : Reads G) : Core.Red G.1 G.2 e1909 e11459 :=
  baseFull (.red_app e1894 e11458 e1908 (h16748 s) ⟨by decide, by decide⟩)

private theorem h16750 (s : Reads G) : Core.Red G.1 G.2 e11432 e11460 :=
  baseFull (.red_app e1909 e11459 e4964 (h16749 s) ⟨by decide, by decide⟩)

private theorem h16751 (s : Reads G) : Core.Red G.1 G.2 e11436 e11461 :=
  baseFull (.red_app e11432 e11460 e4972 (h16750 s) ⟨by decide, by decide⟩)

private theorem h16754 (s : Reads G) : Core.Red G.1 G.2 e11458 e11462 :=
  baseFull (.red_beta e0 e11456 e1 e11462 (by exact plugCorrect [e1] rfl e11456 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16755 (s : Reads G) : Core.Red G.1 G.2 e11459 e11463 :=
  baseFull (.red_app e11458 e11462 e1908 (h16754 s) ⟨by decide, by decide⟩)

private theorem h16759 (s : Reads G) : Core.Red G.1 G.2 e11463 e11464 :=
  baseFull (.red_beta e1896 e1890 e1908 e11464 (by exact plugCorrect [e1908] rfl e1890 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16760 (s : Reads G) : Core.Red G.1 G.2 e11459 e11464 :=
  baseFull (.red_trans e11459 e11463 e11464 (h16755 s) (h16759 s) ⟨by decide, by decide⟩)

private theorem h16761 (s : Reads G) : Core.Red G.1 G.2 e11460 e11465 :=
  baseFull (.red_app e11459 e11464 e4964 (h16760 s) ⟨by decide, by decide⟩)

private theorem h16762 (s : Reads G) : Core.Red G.1 G.2 e11461 e11466 :=
  baseFull (.red_app e11460 e11465 e4972 (h16761 s) ⟨by decide, by decide⟩)

private theorem h16763 (s : Reads G) : Core.Red G.1 G.2 e11455 e11467 :=
  baseFull (.red_app e5256 e5258 e4972 (h787 s) ⟨by decide, by decide⟩)

private theorem h16764 (s : Reads G) : Core.Red G.1 G.2 e11467 e11468 :=
  baseFull (.red_app e5258 e5243 e4972 (h789 s) ⟨by decide, by decide⟩)

private theorem h16766 (s : Reads G) : Core.Red G.1 G.2 e1908 e1907 :=
  baseFull (.red_delta 80 0 0 [] e1907 e1896 e1907 rfl s.plain98 s.elim98 s.v98 s.c98 (by lv) ⟨by decide, by decide⟩)

private theorem h16772 (s : Reads G) : Core.Red G.1 G.2 e11464 e1906 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 76 0 e1908 e1907 e1906 (.inr (h16766 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨77,1,1,0,0,[Level.zero],[e1,e1906],s.lt.fields,by decide,s.lt.parent,IotaWitness.spine 77 [Level.zero] [e1,e1906],getOfLookup rfl,⟨rfl,⟨0,s.lt.data⟩,rfl,s.lt.universes.symm⟩⟩

private theorem h16773 (s : Reads G) : Core.Red G.1 G.2 e11465 e11469 :=
  baseFull (.red_app e11464 e1906 e4964 (h16772 s) ⟨by decide, by decide⟩)

private theorem h16774 (s : Reads G) : Core.Red G.1 G.2 e11466 e11470 :=
  baseFull (.red_app e11465 e11469 e4972 (h16773 s) ⟨by decide, by decide⟩)

private theorem h16776 (s : Reads G) : Core.Red G.1 G.2 e1906 e1905 :=
  baseFull (.red_delta 70 0 0 [] e1905 e29 e1905 rfl s.plain100 s.elim100 s.v100 s.c100 (by lv) ⟨by decide, by decide⟩)

private theorem h16777 (s : Reads G) : Core.Red G.1 G.2 e11469 e11471 :=
  baseFull (.red_app e1906 e1905 e4964 (h16776 s) ⟨by decide, by decide⟩)

private theorem h16778 (s : Reads G) : Core.Red G.1 G.2 e11470 e11472 :=
  baseFull (.red_app e11469 e11471 e4972 (h16777 s) ⟨by decide, by decide⟩)

private theorem h16782 (s : Reads G) : Core.Red G.1 G.2 e11471 e11473 :=
  baseFull (.red_beta e1 e1904 e4964 e11473 (by exact plugCorrect [e4964] rfl e1904 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16783 (s : Reads G) : Core.Red G.1 G.2 e11472 e11474 :=
  baseFull (.red_app e11471 e11473 e4972 (h16782 s) ⟨by decide, by decide⟩)

private theorem h16786 (s : Reads G) : Core.Red G.1 G.2 e11474 e11468 :=
  baseFull (.red_beta e1 e5276 e4972 e11468 (by exact plugCorrect [e4972] rfl e5276 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16787 (s : Reads G) : Core.Red G.1 G.2 e11472 e11468 :=
  baseFull (.red_trans e11472 e11474 e11468 (h16783 s) (h16786 s) ⟨by decide, by decide⟩)

private theorem h16790 (s : Reads G) : Core.DefEq G.1 G.2 e11472 e11468 true :=
  baseFull (.defeq_red e11472 e11468 e11468 true true false (h16787 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4967,e4972]) s.elim6 s.plain6) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16791 (s : Reads G) : Core.DefEq G.1 G.2 e11470 e11468 true :=
  baseFull (.defeq_red e11470 e11472 e11468 true true true (h16778 s) (fun _ => h16790 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16792 (s : Reads G) : Core.DefEq G.1 G.2 e11466 e11468 true :=
  baseFull (.defeq_red e11466 e11470 e11468 true true true (h16774 s) (fun _ => h16791 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16793 (s : Reads G) : Core.DefEq G.1 G.2 e11468 e11466 true :=
  baseFull (.defeq_symm e11468 e11466 true true (h16792 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16794 (s : Reads G) : Core.DefEq G.1 G.2 e11467 e11466 true :=
  baseFull (.defeq_red e11467 e11468 e11466 true true true (h16764 s) (fun _ => h16793 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16795 (s : Reads G) : Core.DefEq G.1 G.2 e11455 e11466 true :=
  baseFull (.defeq_red e11455 e11467 e11466 true true true (h16763 s) (fun _ => h16794 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16796 (s : Reads G) : Core.DefEq G.1 G.2 e11466 e11455 true :=
  baseFull (.defeq_symm e11466 e11455 true true (h16795 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16797 (s : Reads G) : Core.DefEq G.1 G.2 e11461 e11455 true :=
  baseFull (.defeq_red e11461 e11466 e11455 true true true (h16762 s) (fun _ => h16796 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16798 (s : Reads G) : Core.DefEq G.1 G.2 e11436 e11455 true :=
  baseFull (.defeq_red e11436 e11461 e11455 true true true (h16751 s) (fun _ => h16797 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16799 (s : Reads G) : Core.DefEq G.1 G.2 e11455 e11436 true :=
  baseFull (.defeq_symm e11455 e11436 true true (h16798 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16800 (s : Reads G) : Core.DefEq G.1 G.2 e11449 e11436 true :=
  baseFull (.defeq_red e11449 e11455 e11436 true true true (h16743 s) (fun _ => h16799 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h17305 (s : Reads G) : Core.Check G.1 G.2 e11651 e9 :=
  baseFull (.check_app e11432 e5965 e28 e1 e9 e1 e9 (h16705 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20643 (s : Reads G) : Core.Check G.1 G.2 e12559 e28 :=
  baseFull (.check_app e33 e4972 e29 e1 e28 e1 e28 (h55 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20644 (s : Reads G) : Core.Check G.1 G.2 e12629 e9 :=
  baseFull (.check_app e12559 e5965 e28 e1 e9 e1 e9 (h20643 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28386 (s : Reads G) : Core.Check G.1 G.2 e15702 e9 :=
  baseFull (.check_pi e12629 e11651 e11651 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e12632] rfl e11651 0 (by decide)) (h20644 s) (.inl rfl) (h17305 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h28387 (s : Reads G) : Core.Check G.1 G.2 e15703 e9 :=
  baseFull (.check_pi e11436 e15702 e15702 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e15704] rfl e15702 0 (by decide)) (h16706 s) (.inl rfl) (h28386 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h28388 (s : Reads G) : Core.Check G.1 G.2 e15701 e9 :=
  baseFull (.check_pi e1 e15700 e15703 e0 e9 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e5965] rfl e15700 0 (by decide)) (h1 s) (.inl rfl) (h28387 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h28389 (s : Reads G) : Core.Check G.1 G.2 e15698 e9 :=
  baseFull (.check_pi e1 e15697 e15701 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4972] rfl e15697 0 (by decide)) (h1 s) (.inl rfl) (h28388 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h28390 (s : Reads G) : Core.Check G.1 G.2 e2781 e9 :=
  baseFull (.check_pi e1 e2780 e15698 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4964] rfl e2780 0 (by decide)) (h1 s) (.inl rfl) (h28389 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h28404 (s : Reads G) : Core.Check G.1 G.2 e2782 e2695 :=
  baseFull (.check_const 981 0 0 [] e2695 e2695 rfl s.c121 (by lv) ⟨by decide, by decide⟩)

private theorem h28417 (s : Reads G) : Core.Check G.1 G.2 e15705 e15718 :=
  baseFull (.check_app e2782 e4967 e2695 e1 e2694 e1 e15718 (h28404 s) (.inl rfl) (h65 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4967] rfl e2694 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28423 (s : Reads G) : Core.Check G.1 G.2 e15710 e15721 :=
  baseFull (.check_app e15705 e4972 e15718 e1 e15717 e1 e15721 (h28417 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e15717 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28429 (s : Reads G) : Core.Check G.1 G.2 e15713 e15724 :=
  baseFull (.check_app e15710 e5965 e15721 e1 e15720 e1 e15724 (h28423 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e15720 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28435 (s : Reads G) : Core.Check G.1 G.2 e15712 e15721 :=
  baseFull (.check_lam e1 e15711 e15713 e15724 e15720 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5965] rfl e15711 0 (by decide)) (h1 s) (.inl rfl) (h28429 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h28442 (s : Reads G) : Core.Check G.1 G.2 e15709 e15718 :=
  baseFull (.check_lam e1 e15708 e15712 e15721 e15717 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e15708 0 (by decide)) (h1 s) (.inl rfl) (h28435 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h28453 (s : Reads G) : Core.Check G.1 G.2 e2788 e15730 :=
  baseFull (.check_lam e1 e2787 e15709 e15718 e15729 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e2787 0 (by decide)) (h1 s) (.inl rfl) (h28442 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h28463 (s : Reads G) : Core.Red G.1 G.2 e15722 e15732 :=
  baseFull (.red_app e4968 e5256 e5965 (h785 s) ⟨by decide, by decide⟩)

private theorem h28464 (s : Reads G) : Core.Red G.1 G.2 e11651 e15733 :=
  baseFull (.red_app e11432 e11460 e5965 (h16750 s) ⟨by decide, by decide⟩)

private theorem h28465 (s : Reads G) : Core.Red G.1 G.2 e15733 e15734 :=
  baseFull (.red_app e11460 e11465 e5965 (h16761 s) ⟨by decide, by decide⟩)

private theorem h28466 (s : Reads G) : Core.Red G.1 G.2 e15732 e15735 :=
  baseFull (.red_app e5256 e5258 e5965 (h787 s) ⟨by decide, by decide⟩)

private theorem h28467 (s : Reads G) : Core.Red G.1 G.2 e15735 e15736 :=
  baseFull (.red_app e5258 e5243 e5965 (h789 s) ⟨by decide, by decide⟩)

private theorem h28468 (s : Reads G) : Core.Red G.1 G.2 e15734 e15737 :=
  baseFull (.red_app e11465 e11469 e5965 (h16773 s) ⟨by decide, by decide⟩)

private theorem h28469 (s : Reads G) : Core.Red G.1 G.2 e15737 e15738 :=
  baseFull (.red_app e11469 e11471 e5965 (h16777 s) ⟨by decide, by decide⟩)

private theorem h28470 (s : Reads G) : Core.Red G.1 G.2 e15738 e15739 :=
  baseFull (.red_app e11471 e11473 e5965 (h16782 s) ⟨by decide, by decide⟩)

private theorem h28473 (s : Reads G) : Core.Red G.1 G.2 e15739 e15736 :=
  baseFull (.red_beta e1 e5276 e5965 e15736 (by exact plugCorrect [e5965] rfl e5276 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28474 (s : Reads G) : Core.Red G.1 G.2 e15738 e15736 :=
  baseFull (.red_trans e15738 e15739 e15736 (h28470 s) (h28473 s) ⟨by decide, by decide⟩)

private theorem h28477 (s : Reads G) : Core.DefEq G.1 G.2 e15738 e15736 true :=
  baseFull (.defeq_red e15738 e15736 e15736 true true false (h28474 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4967,e5965]) s.elim6 s.plain6) ⟨by decide, by decide,.inr rfl⟩)

private theorem h28478 (s : Reads G) : Core.DefEq G.1 G.2 e15737 e15736 true :=
  baseFull (.defeq_red e15737 e15738 e15736 true true true (h28469 s) (fun _ => h28477 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h28479 (s : Reads G) : Core.DefEq G.1 G.2 e15734 e15736 true :=
  baseFull (.defeq_red e15734 e15737 e15736 true true true (h28468 s) (fun _ => h28478 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h28480 (s : Reads G) : Core.DefEq G.1 G.2 e15736 e15734 true :=
  baseFull (.defeq_symm e15736 e15734 true true (h28479 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h28481 (s : Reads G) : Core.DefEq G.1 G.2 e15735 e15734 true :=
  baseFull (.defeq_red e15735 e15736 e15734 true true true (h28467 s) (fun _ => h28480 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h28482 (s : Reads G) : Core.DefEq G.1 G.2 e15732 e15734 true :=
  baseFull (.defeq_red e15732 e15735 e15734 true true true (h28466 s) (fun _ => h28481 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h28483 (s : Reads G) : Core.DefEq G.1 G.2 e15734 e15732 true :=
  baseFull (.defeq_symm e15734 e15732 true true (h28482 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h28484 (s : Reads G) : Core.DefEq G.1 G.2 e15733 e15732 true :=
  baseFull (.defeq_red e15733 e15734 e15732 true true true (h28465 s) (fun _ => h28483 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h28485 (s : Reads G) : Core.DefEq G.1 G.2 e11651 e15732 true :=
  baseFull (.defeq_red e11651 e15733 e15732 true true true (h28464 s) (fun _ => h28484 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h28486 (s : Reads G) : Core.DefEq G.1 G.2 e15732 e11651 true :=
  baseFull (.defeq_symm e15732 e11651 true true (h28485 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h28487 (s : Reads G) : Core.DefEq G.1 G.2 e15722 e11651 true :=
  baseFull (.defeq_red e15722 e15732 e11651 true true true (h28463 s) (fun _ => h28486 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h28488 (s : Reads G) : Core.DefEq G.1 G.2 e15723 e15702 true :=
  baseFull (.defeq_pi e12629 e12629 e15722 e11651 e15722 e11651 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e12632] rfl e15722 0 (by decide)) (by exact plugCorrect [e12632] rfl e11651 0 (by decide)) (fun _ => h28487 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h28489 (s : Reads G) : Core.DefEq G.1 G.2 e15724 e15703 true :=
  baseFull (.defeq_pi e11449 e11436 e15723 e15702 e15723 e15702 3 true true (fun _ => h16800 s) (by decide) (by decide) (by exact plugCorrect [e15731] rfl e15723 0 (by decide)) (by exact plugCorrect [e15731] rfl e15702 0 (by decide)) (fun _ => h28488 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h28490 (s : Reads G) : Core.DefEq G.1 G.2 e15721 e15701 true :=
  baseFull (.defeq_pi e1 e1 e15720 e15700 e15724 e15703 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e5965] rfl e15720 0 (by decide)) (by exact plugCorrect [e5965] rfl e15700 0 (by decide)) (fun _ => h28489 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h28491 (s : Reads G) : Core.DefEq G.1 G.2 e15718 e15698 true :=
  baseFull (.defeq_pi e1 e1 e15717 e15697 e15721 e15701 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4972] rfl e15717 0 (by decide)) (by exact plugCorrect [e4972] rfl e15697 0 (by decide)) (fun _ => h28490 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h28492 (s : Reads G) : Core.DefEq G.1 G.2 e15730 e2781 true :=
  baseFull (.defeq_pi e1 e1 e15729 e2780 e15718 e15698 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e15729 0 (by decide)) (by exact plugCorrect [e4964] rfl e2780 0 (by decide)) (fun _ => h28491 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e2781
def declValue : Expr := e2788
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "lt_of_lt_of_le"),0,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h28390 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h28453 s,.inr (relax (h28492 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 74 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LE") "le")
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 981 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le_trans")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 75 => (ConLeche.Name.str .anonymous "instLENat")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .thmDecl cv v => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 980).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 980)) := by decide

end VLean.TermAdmission.NatProofNatLt_of_lt_of_le

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofNatLe_trans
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
private abbrev e37 : Expr := (Expr.const 2 [])
private abbrev e40 : Expr := (Expr.app e37 e7)
private abbrev e175 : Expr := (Expr.app e60 e40)
private abbrev e176 : Expr := (Expr.pi e57 e175)
private abbrev e177 : Expr := (Expr.pi e1 e176)
private abbrev e178 : Expr := (Expr.pi e1 e177)
private abbrev e17 : Expr := (Expr.const 74 [Level.zero])
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e32 : Expr := (Expr.const 75 [])
private abbrev e33 : Expr := (Expr.app e18 e32)
private abbrev e109 : Expr := (Expr.app e33 e8)
private abbrev e665 : Expr := (Expr.app e109 e7)
private abbrev e2220 : Expr := (Expr.pi e665 e9)
private abbrev e2221 : Expr := (Expr.pi e665 e2220)
private abbrev e2222 : Expr := (Expr.pi e1 e2221)
private abbrev e46 : Expr := (Expr.app e33 e45)
private abbrev e714 : Expr := (Expr.app e46 e8)
private abbrev e675 : Expr := (Expr.app e46 e7)
private abbrev e120 : Expr := (Expr.app e68 e50)
private abbrev e121 : Expr := (Expr.app e33 e69)
private abbrev e122 : Expr := (Expr.app e121 e5)
private abbrev e147 : Expr := (Expr.bvar 7)
private abbrev e148 : Expr := (Expr.app e33 e147)
private abbrev e97 : Expr := (Expr.bvar 6)
private abbrev e2223 : Expr := (Expr.app e148 e97)
private abbrev e251 : Expr := (Expr.app e97 e8)
private abbrev e2224 : Expr := (Expr.app e251 e5)
private abbrev e2225 : Expr := (Expr.app e2224 e7)
private abbrev e2226 : Expr := (Expr.pi e2223 e2225)
private abbrev e2227 : Expr := (Expr.lam e122 e2226)
private abbrev e2228 : Expr := (Expr.lam e1 e2227)
private abbrev e2229 : Expr := (Expr.app e120 e2228)
private abbrev e2230 : Expr := (Expr.app e2229 e8)
private abbrev e2231 : Expr := (Expr.app e2230 e5)
private abbrev e2232 : Expr := (Expr.pi e2231 e9)
private abbrev e2233 : Expr := (Expr.pi e675 e2232)
private abbrev e2234 : Expr := (Expr.pi e714 e2233)
private abbrev e2235 : Expr := (Expr.pi e1 e2234)
private abbrev e88 : Expr := (Expr.app e33 e50)
private abbrev e2236 : Expr := (Expr.app e88 e45)
private abbrev e2237 : Expr := (Expr.app e88 e7)
private abbrev e98 : Expr := (Expr.app e33 e97)
private abbrev e99 : Expr := (Expr.app e98 e5)
private abbrev e159 : Expr := (Expr.bvar 8)
private abbrev e820 : Expr := (Expr.app e33 e159)
private abbrev e2238 : Expr := (Expr.app e820 e147)
private abbrev e2239 : Expr := (Expr.app e147 e8)
private abbrev e2240 : Expr := (Expr.app e2239 e5)
private abbrev e2241 : Expr := (Expr.app e2240 e7)
private abbrev e2242 : Expr := (Expr.pi e2238 e2241)
private abbrev e2243 : Expr := (Expr.lam e99 e2242)
private abbrev e2244 : Expr := (Expr.lam e1 e2243)
private abbrev e2245 : Expr := (Expr.app e70 e2244)
private abbrev e2246 : Expr := (Expr.app e2245 e8)
private abbrev e2247 : Expr := (Expr.app e2246 e5)
private abbrev e2248 : Expr := (Expr.app e69 e147)
private abbrev e2249 : Expr := (Expr.app e2248 e5)
private abbrev e135 : Expr := (Expr.const 66 [])
private abbrev e2250 : Expr := (Expr.app e135 e147)
private abbrev e2251 : Expr := (Expr.app e2249 e2250)
private abbrev e145 : Expr := (Expr.const 960 [])
private abbrev e2252 : Expr := (Expr.app e145 e147)
private abbrev e821 : Expr := (Expr.app e820 e5)
private abbrev e180 : Expr := (Expr.bvar 10)
private abbrev e830 : Expr := (Expr.app e33 e180)
private abbrev e161 : Expr := (Expr.bvar 9)
private abbrev e2253 : Expr := (Expr.app e830 e161)
private abbrev e1061 : Expr := (Expr.app e161 e8)
private abbrev e2254 : Expr := (Expr.app e1061 e5)
private abbrev e2255 : Expr := (Expr.app e2254 e7)
private abbrev e2256 : Expr := (Expr.pi e2253 e2255)
private abbrev e2257 : Expr := (Expr.lam e821 e2256)
private abbrev e2258 : Expr := (Expr.lam e1 e2257)
private abbrev e2259 : Expr := (Expr.app e2252 e2258)
private abbrev e2260 : Expr := (Expr.app e2251 e2259)
private abbrev e2261 : Expr := (Expr.pi e2223 e2260)
private abbrev e2262 : Expr := (Expr.app e30 e161)
private abbrev e2263 : Expr := (Expr.app e2262 e5)
private abbrev e901 : Expr := (Expr.app e68 e180)
private abbrev e201 : Expr := (Expr.bvar 11)
private abbrev e202 : Expr := (Expr.app e33 e201)
private abbrev e203 : Expr := (Expr.app e202 e5)
private abbrev e856 : Expr := (Expr.bvar 13)
private abbrev e857 : Expr := (Expr.app e33 e856)
private abbrev e854 : Expr := (Expr.bvar 12)
private abbrev e2264 : Expr := (Expr.app e857 e854)
private abbrev e2265 : Expr := (Expr.app e854 e8)
private abbrev e2266 : Expr := (Expr.app e2265 e5)
private abbrev e2267 : Expr := (Expr.app e2266 e7)
private abbrev e2268 : Expr := (Expr.pi e2264 e2267)
private abbrev e2269 : Expr := (Expr.lam e203 e2268)
private abbrev e2270 : Expr := (Expr.lam e1 e2269)
private abbrev e2271 : Expr := (Expr.app e901 e2270)
private abbrev e2272 : Expr := (Expr.app e2271 e7)
private abbrev e2273 : Expr := (Expr.app e2272 e5)
private abbrev e975 : Expr := (Expr.app e33 e854)
private abbrev e2274 : Expr := (Expr.app e975 e201)
private abbrev e2275 : Expr := (Expr.app e201 e45)
private abbrev e2276 : Expr := (Expr.app e2275 e5)
private abbrev e2277 : Expr := (Expr.app e2276 e8)
private abbrev e2278 : Expr := (Expr.pi e2274 e2277)
private abbrev e173 : Expr := (Expr.app e37 e45)
private abbrev e2279 : Expr := (Expr.app e180 e173)
private abbrev e2280 : Expr := (Expr.app e2279 e50)
private abbrev e179 : Expr := (Expr.const 67 [])
private abbrev e2281 : Expr := (Expr.app e179 e854)
private abbrev e2282 : Expr := (Expr.app e2281 e45)
private abbrev e2283 : Expr := (Expr.app e2282 e8)
private abbrev e2284 : Expr := (Expr.app e2280 e2283)
private abbrev e199 : Expr := (Expr.const 961 [])
private abbrev e2285 : Expr := (Expr.app e199 e854)
private abbrev e858 : Expr := (Expr.app e857 e5)
private abbrev e1067 : Expr := (Expr.bvar 15)
private abbrev e1068 : Expr := (Expr.app e33 e1067)
private abbrev e949 : Expr := (Expr.bvar 14)
private abbrev e2286 : Expr := (Expr.app e1068 e949)
private abbrev e2287 : Expr := (Expr.app e949 e8)
private abbrev e2288 : Expr := (Expr.app e2287 e5)
private abbrev e2289 : Expr := (Expr.app e2288 e7)
private abbrev e2290 : Expr := (Expr.pi e2286 e2289)
private abbrev e2291 : Expr := (Expr.lam e858 e2290)
private abbrev e2292 : Expr := (Expr.lam e1 e2291)
private abbrev e2293 : Expr := (Expr.app e2285 e2292)
private abbrev e2294 : Expr := (Expr.app e2293 e45)
private abbrev e2295 : Expr := (Expr.app e2294 e8)
private abbrev e2296 : Expr := (Expr.app e2295 e7)
private abbrev e2297 : Expr := (Expr.app e2296 e5)
private abbrev e2298 : Expr := (Expr.app e2284 e2297)
private abbrev e2299 : Expr := (Expr.pi e2278 e2298)
private abbrev e2300 : Expr := (Expr.pi e2273 e2299)
private abbrev e2301 : Expr := (Expr.pi e2263 e2300)
private abbrev e2302 : Expr := (Expr.pi e1 e2301)
private abbrev e2303 : Expr := (Expr.pi e2238 e2302)
private abbrev e1456 : Expr := (Expr.app e97 e69)
private abbrev e1457 : Expr := (Expr.app e1456 e50)
private abbrev e2304 : Expr := (Expr.app e1457 e45)
private abbrev e2305 : Expr := (Expr.app e2304 e8)
private abbrev e2306 : Expr := (Expr.pi e2303 e2305)
private abbrev e2307 : Expr := (Expr.pi e2261 e2306)
private abbrev e2308 : Expr := (Expr.pi e2247 e2307)
private abbrev e2309 : Expr := (Expr.pi e2237 e2308)
private abbrev e2310 : Expr := (Expr.pi e2236 e2309)
private abbrev e2311 : Expr := (Expr.pi e1 e2310)
private abbrev e2312 : Expr := (Expr.pi e2235 e2311)
private abbrev e2313 : Expr := (Expr.pi e2222 e2312)
private abbrev e2314 : Expr := (Expr.pi e1 e2313)
private abbrev e2315 : Expr := (Expr.pi e1 e2314)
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
private abbrev e86 : Expr := (Expr.const 962 [])
private abbrev e4981 : Expr := (Expr.fvar 2 e4973)
private abbrev e5091 : Expr := (Expr.lam e4977 e14)
private abbrev e5092 : Expr := (Expr.lam e0 e5091)
private abbrev e5093 : Expr := (Expr.app e5092 e1)
private abbrev e5094 : Expr := (Expr.app e5093 e32)
private abbrev e5095 : Expr := (Expr.app e5094 e4964)
private abbrev e5097 : Expr := (Expr.lam e20 e14)
private abbrev e5098 : Expr := (Expr.app e5097 e32)
private abbrev e5099 : Expr := (Expr.proj 71 0 e32)
private abbrev e5100 : Expr := (Expr.app e5099 e4964)
private abbrev e5016 : Expr := (Expr.app e30 e4964)
private abbrev e5965 : Expr := (Expr.fvar 2 e1)
private abbrev e6610 : Expr := (Expr.app e4965 e5965)
private abbrev e6751 : Expr := (Expr.fvar 3 e1)
private abbrev e6771 : Expr := (Expr.app e5095 e6751)
private abbrev e6752 : Expr := (Expr.app e4965 e6751)
private abbrev e6772 : Expr := (Expr.app e5100 e6751)
private abbrev e6769 : Expr := (Expr.app e5016 e6751)
private abbrev e5017 : Expr := (Expr.app e5016 e5)
private abbrev e6832 : Expr := (Expr.app e5016 e40)
private abbrev e6833 : Expr := (Expr.pi e5017 e6832)
private abbrev e6834 : Expr := (Expr.pi e1 e6833)
private abbrev e5156 : Expr := (Expr.app e179 e4964)
private abbrev e6794 : Expr := (Expr.app e37 e6751)
private abbrev e6835 : Expr := (Expr.app e5016 e6794)
private abbrev e6836 : Expr := (Expr.pi e6769 e6835)
private abbrev e6796 : Expr := (Expr.app e5156 e6751)
private abbrev e6837 : Expr := (Expr.app e5095 e6794)
private abbrev e6827 : Expr := (Expr.app e4965 e6794)
private abbrev e6838 : Expr := (Expr.app e5100 e6794)
private abbrev e10732 : Expr := (Expr.fvar 3 e4973)
private abbrev e12559 : Expr := (Expr.app e33 e4972)
private abbrev e12629 : Expr := (Expr.app e12559 e5965)
private abbrev e12630 : Expr := (Expr.pi e12629 e9)
private abbrev e12632 : Expr := (Expr.fvar 3 e12629)
private abbrev e12631 : Expr := (Expr.pi e4973 e12630)
private abbrev e12560 : Expr := (Expr.app e12559 e7)
private abbrev e12561 : Expr := (Expr.pi e12560 e9)
private abbrev e12562 : Expr := (Expr.pi e4973 e12561)
private abbrev e12563 : Expr := (Expr.pi e1 e12562)
private abbrev e12593 : Expr := (Expr.app e30 e4972)
private abbrev e12594 : Expr := (Expr.app e12593 e5)
private abbrev e12684 : Expr := (Expr.pi e12594 e9)
private abbrev e12685 : Expr := (Expr.pi e1 e12684)
private abbrev e12686 : Expr := (Expr.pi e12685 e12685)
private abbrev e12564 : Expr := (Expr.app e68 e4972)
private abbrev e12694 : Expr := (Expr.fvar 5 e4973)
private abbrev e12703 : Expr := (Expr.app e5094 e4972)
private abbrev e12704 : Expr := (Expr.app e12703 e5965)
private abbrev e12705 : Expr := (Expr.app e5099 e4972)
private abbrev e12706 : Expr := (Expr.app e12705 e5965)
private abbrev e12701 : Expr := (Expr.app e12593 e5965)
private abbrev e12702 : Expr := (Expr.pi e12701 e9)
private abbrev e12565 : Expr := (Expr.app e12559 e5)
private abbrev e12699 : Expr := (Expr.pi e12565 e9)
private abbrev e12700 : Expr := (Expr.pi e1 e12699)
private abbrev e12709 : Expr := (Expr.app e12703 e6751)
private abbrev e12674 : Expr := (Expr.app e12559 e6751)
private abbrev e12710 : Expr := (Expr.app e12705 e6751)
private abbrev e12707 : Expr := (Expr.app e12593 e6751)
private abbrev e12680 : Expr := (Expr.fvar 4 e4973)
private abbrev e15214 : Expr := (Expr.pi e12629 e6610)
private abbrev e15215 : Expr := (Expr.pi e4973 e15214)
private abbrev e5980 : Expr := (Expr.app e4965 e8)
private abbrev e15211 : Expr := (Expr.pi e12560 e5980)
private abbrev e15212 : Expr := (Expr.pi e4973 e15211)
private abbrev e15213 : Expr := (Expr.pi e1 e15212)
private abbrev e5941 : Expr := (Expr.app e4965 e7)
private abbrev e15207 : Expr := (Expr.pi e665 e5980)
private abbrev e15208 : Expr := (Expr.pi e5941 e15207)
private abbrev e15209 : Expr := (Expr.pi e1 e15208)
private abbrev e15210 : Expr := (Expr.pi e1 e15209)
private abbrev e2690 : Expr := (Expr.app e88 e8)
private abbrev e2691 : Expr := (Expr.pi e665 e2690)
private abbrev e2692 : Expr := (Expr.pi e665 e2691)
private abbrev e2693 : Expr := (Expr.pi e1 e2692)
private abbrev e2694 : Expr := (Expr.pi e1 e2693)
private abbrev e2695 : Expr := (Expr.pi e1 e2694)
private abbrev e15339 : Expr := (Expr.lam e12629 e6610)
private abbrev e15340 : Expr := (Expr.lam e4973 e15339)
private abbrev e15274 : Expr := (Expr.lam e12560 e5980)
private abbrev e15275 : Expr := (Expr.lam e4973 e15274)
private abbrev e15276 : Expr := (Expr.lam e1 e15275)
private abbrev e12864 : Expr := (Expr.app e12564 e50)
private abbrev e15382 : Expr := (Expr.app e12864 e7)
private abbrev e15383 : Expr := (Expr.app e15382 e5)
private abbrev e15384 : Expr := (Expr.pi e15383 e75)
private abbrev e15385 : Expr := (Expr.pi e12594 e15384)
private abbrev e15386 : Expr := (Expr.pi e1 e15385)
private abbrev e15387 : Expr := (Expr.pi e15386 e80)
private abbrev e15388 : Expr := (Expr.pi e12594 e15387)
private abbrev e15389 : Expr := (Expr.pi e1 e15388)
private abbrev e15390 : Expr := (Expr.pi e12685 e15389)
private abbrev e15277 : Expr := (Expr.app e86 e4972)
private abbrev e15391 : Expr := (Expr.app e15276 e5965)
private abbrev e15398 : Expr := (Expr.app e15391 e12680)
private abbrev e15399 : Expr := (Expr.app e15398 e12632)
private abbrev e15392 : Expr := (Expr.app e15391 e5)
private abbrev e15396 : Expr := (Expr.app e15392 e12632)
private abbrev e15397 : Expr := (Expr.pi e4973 e15396)
private abbrev e15393 : Expr := (Expr.app e15392 e7)
private abbrev e15394 : Expr := (Expr.pi e4973 e15393)
private abbrev e15395 : Expr := (Expr.lam e12629 e15394)
private abbrev e15341 : Expr := (Expr.app e15276 e8)
private abbrev e15342 : Expr := (Expr.app e15341 e5)
private abbrev e15343 : Expr := (Expr.app e15342 e7)
private abbrev e15344 : Expr := (Expr.pi e4973 e15343)
private abbrev e15345 : Expr := (Expr.lam e12565 e15344)
private abbrev e15346 : Expr := (Expr.lam e1 e15345)
private abbrev e15350 : Expr := (Expr.app e12564 e15346)
private abbrev e15351 : Expr := (Expr.app e15350 e7)
private abbrev e15352 : Expr := (Expr.app e15351 e5)
private abbrev e15400 : Expr := (Expr.app e15346 e8)
private abbrev e15401 : Expr := (Expr.app e15400 e7)
private abbrev e15402 : Expr := (Expr.pi e15352 e15401)
private abbrev e15403 : Expr := (Expr.pi e12594 e15402)
private abbrev e15404 : Expr := (Expr.pi e1 e15403)
private abbrev e15405 : Expr := (Expr.pi e15404 e15401)
private abbrev e15406 : Expr := (Expr.pi e12594 e15405)
private abbrev e15407 : Expr := (Expr.pi e1 e15406)
private abbrev e15347 : Expr := (Expr.app e15277 e15346)
private abbrev e15408 : Expr := (Expr.app e15346 e5965)
private abbrev e15409 : Expr := (Expr.app e15408 e7)
private abbrev e15410 : Expr := (Expr.pi e15404 e15409)
private abbrev e15411 : Expr := (Expr.pi e12701 e15410)
private abbrev e15348 : Expr := (Expr.app e15347 e5965)
private abbrev e15334 : Expr := (Expr.fvar 4 e12629)
private abbrev e15412 : Expr := (Expr.app e15408 e15334)
private abbrev e15413 : Expr := (Expr.pi e15404 e15412)
private abbrev e15349 : Expr := (Expr.app e15348 e15334)
private abbrev e15414 : Expr := (Expr.app e15350 e5965)
private abbrev e15425 : Expr := (Expr.app e15414 e12632)
private abbrev e2724 : Expr := (Expr.const 982 [])
private abbrev e12498 : Expr := (Expr.pi e5941 e2220)
private abbrev e12499 : Expr := (Expr.pi e1 e12498)
private abbrev e12500 : Expr := (Expr.app e4965 e97)
private abbrev e12501 : Expr := (Expr.pi e12500 e2225)
private abbrev e12502 : Expr := (Expr.lam e122 e12501)
private abbrev e12503 : Expr := (Expr.lam e1 e12502)
private abbrev e12504 : Expr := (Expr.app e120 e12503)
private abbrev e12505 : Expr := (Expr.app e12504 e8)
private abbrev e12506 : Expr := (Expr.app e12505 e5)
private abbrev e12507 : Expr := (Expr.pi e12506 e9)
private abbrev e12508 : Expr := (Expr.pi e675 e12507)
private abbrev e12509 : Expr := (Expr.pi e5980 e12508)
private abbrev e12510 : Expr := (Expr.pi e1 e12509)
private abbrev e12511 : Expr := (Expr.app e4965 e45)
private abbrev e12512 : Expr := (Expr.app e4965 e147)
private abbrev e12513 : Expr := (Expr.pi e12512 e2241)
private abbrev e12514 : Expr := (Expr.lam e99 e12513)
private abbrev e12515 : Expr := (Expr.lam e1 e12514)
private abbrev e12516 : Expr := (Expr.app e70 e12515)
private abbrev e12517 : Expr := (Expr.app e12516 e8)
private abbrev e12518 : Expr := (Expr.app e12517 e5)
private abbrev e12519 : Expr := (Expr.app e4965 e161)
private abbrev e12520 : Expr := (Expr.pi e12519 e2255)
private abbrev e12521 : Expr := (Expr.lam e821 e12520)
private abbrev e12522 : Expr := (Expr.lam e1 e12521)
private abbrev e12523 : Expr := (Expr.app e2252 e12522)
private abbrev e12524 : Expr := (Expr.app e2251 e12523)
private abbrev e12525 : Expr := (Expr.pi e12500 e12524)
private abbrev e12526 : Expr := (Expr.app e4965 e854)
private abbrev e12527 : Expr := (Expr.pi e12526 e2267)
private abbrev e12528 : Expr := (Expr.lam e203 e12527)
private abbrev e12529 : Expr := (Expr.lam e1 e12528)
private abbrev e12530 : Expr := (Expr.app e901 e12529)
private abbrev e12531 : Expr := (Expr.app e12530 e7)
private abbrev e12532 : Expr := (Expr.app e12531 e5)
private abbrev e12533 : Expr := (Expr.app e4965 e201)
private abbrev e12534 : Expr := (Expr.pi e12533 e2277)
private abbrev e12535 : Expr := (Expr.app e4965 e949)
private abbrev e12536 : Expr := (Expr.pi e12535 e2289)
private abbrev e12537 : Expr := (Expr.lam e858 e12536)
private abbrev e12538 : Expr := (Expr.lam e1 e12537)
private abbrev e12539 : Expr := (Expr.app e2285 e12538)
private abbrev e12540 : Expr := (Expr.app e12539 e45)
private abbrev e12541 : Expr := (Expr.app e12540 e8)
private abbrev e12542 : Expr := (Expr.app e12541 e7)
private abbrev e12543 : Expr := (Expr.app e12542 e5)
private abbrev e12544 : Expr := (Expr.app e2284 e12543)
private abbrev e12545 : Expr := (Expr.pi e12534 e12544)
private abbrev e12546 : Expr := (Expr.pi e12532 e12545)
private abbrev e12547 : Expr := (Expr.pi e2263 e12546)
private abbrev e12548 : Expr := (Expr.pi e1 e12547)
private abbrev e12549 : Expr := (Expr.pi e12512 e12548)
private abbrev e12550 : Expr := (Expr.pi e12549 e2305)
private abbrev e12551 : Expr := (Expr.pi e12525 e12550)
private abbrev e12552 : Expr := (Expr.pi e12518 e12551)
private abbrev e12553 : Expr := (Expr.pi e2237 e12552)
private abbrev e12554 : Expr := (Expr.pi e12511 e12553)
private abbrev e12555 : Expr := (Expr.pi e1 e12554)
private abbrev e12556 : Expr := (Expr.pi e12510 e12555)
private abbrev e12557 : Expr := (Expr.pi e12499 e12556)
private abbrev e12558 : Expr := (Expr.pi e1 e12557)
private abbrev e15233 : Expr := (Expr.app e2724 e4964)
private abbrev e12566 : Expr := (Expr.pi e4973 e2225)
private abbrev e12567 : Expr := (Expr.lam e12565 e12566)
private abbrev e12568 : Expr := (Expr.lam e1 e12567)
private abbrev e12569 : Expr := (Expr.app e12564 e12568)
private abbrev e12570 : Expr := (Expr.app e12569 e8)
private abbrev e12571 : Expr := (Expr.app e12570 e5)
private abbrev e12572 : Expr := (Expr.pi e12571 e9)
private abbrev e12573 : Expr := (Expr.pi e12560 e12572)
private abbrev e12574 : Expr := (Expr.pi e4973 e12573)
private abbrev e12575 : Expr := (Expr.pi e1 e12574)
private abbrev e12576 : Expr := (Expr.pi e4973 e2241)
private abbrev e12577 : Expr := (Expr.lam e12565 e12576)
private abbrev e12578 : Expr := (Expr.lam e1 e12577)
private abbrev e12579 : Expr := (Expr.app e12564 e12578)
private abbrev e12580 : Expr := (Expr.app e12579 e8)
private abbrev e12581 : Expr := (Expr.app e12580 e5)
private abbrev e12582 : Expr := (Expr.app e69 e4972)
private abbrev e12583 : Expr := (Expr.app e12582 e5)
private abbrev e12584 : Expr := (Expr.app e135 e4972)
private abbrev e12585 : Expr := (Expr.app e12583 e12584)
private abbrev e12586 : Expr := (Expr.app e145 e4972)
private abbrev e12587 : Expr := (Expr.pi e4973 e2255)
private abbrev e12588 : Expr := (Expr.lam e12565 e12587)
private abbrev e12589 : Expr := (Expr.lam e1 e12588)
private abbrev e12590 : Expr := (Expr.app e12586 e12589)
private abbrev e12591 : Expr := (Expr.app e12585 e12590)
private abbrev e12592 : Expr := (Expr.pi e4973 e12591)
private abbrev e12595 : Expr := (Expr.pi e4973 e2267)
private abbrev e12596 : Expr := (Expr.lam e12565 e12595)
private abbrev e12597 : Expr := (Expr.lam e1 e12596)
private abbrev e12598 : Expr := (Expr.app e12564 e12597)
private abbrev e12599 : Expr := (Expr.app e12598 e7)
private abbrev e12600 : Expr := (Expr.app e12599 e5)
private abbrev e12601 : Expr := (Expr.pi e4973 e2277)
private abbrev e12602 : Expr := (Expr.app e179 e4972)
private abbrev e12603 : Expr := (Expr.app e12602 e45)
private abbrev e12604 : Expr := (Expr.app e12603 e8)
private abbrev e12605 : Expr := (Expr.app e2280 e12604)
private abbrev e12606 : Expr := (Expr.app e199 e4972)
private abbrev e12607 : Expr := (Expr.pi e4973 e2289)
private abbrev e12608 : Expr := (Expr.lam e12565 e12607)
private abbrev e12609 : Expr := (Expr.lam e1 e12608)
private abbrev e12610 : Expr := (Expr.app e12606 e12609)
private abbrev e12611 : Expr := (Expr.app e12610 e45)
private abbrev e12612 : Expr := (Expr.app e12611 e8)
private abbrev e12613 : Expr := (Expr.app e12612 e7)
private abbrev e12614 : Expr := (Expr.app e12613 e5)
private abbrev e12615 : Expr := (Expr.app e12605 e12614)
private abbrev e12616 : Expr := (Expr.pi e12601 e12615)
private abbrev e12617 : Expr := (Expr.pi e12600 e12616)
private abbrev e12618 : Expr := (Expr.pi e12594 e12617)
private abbrev e12619 : Expr := (Expr.pi e1 e12618)
private abbrev e12620 : Expr := (Expr.pi e4973 e12619)
private abbrev e12621 : Expr := (Expr.pi e12620 e2305)
private abbrev e12622 : Expr := (Expr.pi e12592 e12621)
private abbrev e12623 : Expr := (Expr.pi e12581 e12622)
private abbrev e12624 : Expr := (Expr.pi e12560 e12623)
private abbrev e12625 : Expr := (Expr.pi e4973 e12624)
private abbrev e12626 : Expr := (Expr.pi e1 e12625)
private abbrev e12627 : Expr := (Expr.pi e12575 e12626)
private abbrev e12628 : Expr := (Expr.pi e12563 e12627)
private abbrev e15290 : Expr := (Expr.app e15233 e4972)
private abbrev e15354 : Expr := (Expr.app e15350 e8)
private abbrev e15355 : Expr := (Expr.app e15354 e5)
private abbrev e15442 : Expr := (Expr.pi e15355 e9)
private abbrev e15443 : Expr := (Expr.pi e12560 e15442)
private abbrev e15444 : Expr := (Expr.pi e4973 e15443)
private abbrev e15445 : Expr := (Expr.pi e1 e15444)
private abbrev e15446 : Expr := (Expr.app e12586 e15346)
private abbrev e15447 : Expr := (Expr.app e12585 e15446)
private abbrev e15448 : Expr := (Expr.pi e4973 e15447)
private abbrev e15366 : Expr := (Expr.app e15276 e45)
private abbrev e15367 : Expr := (Expr.app e15366 e5)
private abbrev e15368 : Expr := (Expr.app e15367 e8)
private abbrev e15369 : Expr := (Expr.pi e4973 e15368)
private abbrev e15449 : Expr := (Expr.app e12606 e15346)
private abbrev e15450 : Expr := (Expr.app e15449 e45)
private abbrev e15451 : Expr := (Expr.app e15450 e8)
private abbrev e15452 : Expr := (Expr.app e15451 e7)
private abbrev e15453 : Expr := (Expr.app e15452 e5)
private abbrev e15454 : Expr := (Expr.app e12605 e15453)
private abbrev e15455 : Expr := (Expr.pi e15369 e15454)
private abbrev e15456 : Expr := (Expr.pi e15352 e15455)
private abbrev e15457 : Expr := (Expr.pi e12594 e15456)
private abbrev e15458 : Expr := (Expr.pi e1 e15457)
private abbrev e15459 : Expr := (Expr.pi e4973 e15458)
private abbrev e15460 : Expr := (Expr.pi e15459 e2305)
private abbrev e15461 : Expr := (Expr.pi e15448 e15460)
private abbrev e15462 : Expr := (Expr.pi e15355 e15461)
private abbrev e15463 : Expr := (Expr.pi e12560 e15462)
private abbrev e15464 : Expr := (Expr.pi e4973 e15463)
private abbrev e15465 : Expr := (Expr.pi e1 e15464)
private abbrev e15466 : Expr := (Expr.pi e15445 e15465)
private abbrev e15353 : Expr := (Expr.app e15290 e15276)
private abbrev e15471 : Expr := (Expr.pi e15425 e9)
private abbrev e15470 : Expr := (Expr.lam e15425 e6610)
private abbrev e15432 : Expr := (Expr.fvar 4 e15425)
private abbrev e15415 : Expr := (Expr.app e15414 e5)
private abbrev e15472 : Expr := (Expr.pi e15415 e9)
private abbrev e15473 : Expr := (Expr.pi e12629 e15472)
private abbrev e15467 : Expr := (Expr.lam e15415 e6610)
private abbrev e15468 : Expr := (Expr.lam e12629 e15467)
private abbrev e15474 : Expr := (Expr.pi e4973 e15473)
private abbrev e15469 : Expr := (Expr.lam e4973 e15468)
private abbrev e15356 : Expr := (Expr.lam e15355 e12511)
private abbrev e15357 : Expr := (Expr.lam e12560 e15356)
private abbrev e15358 : Expr := (Expr.lam e4973 e15357)
private abbrev e15359 : Expr := (Expr.lam e1 e15358)
private abbrev e15475 : Expr := (Expr.app e15359 e4972)
private abbrev e15476 : Expr := (Expr.app e15475 e5)
private abbrev e15477 : Expr := (Expr.app e15476 e12584)
private abbrev e15478 : Expr := (Expr.app e15477 e15446)
private abbrev e15479 : Expr := (Expr.pi e4973 e15478)
private abbrev e15480 : Expr := (Expr.app e15359 e173)
private abbrev e15481 : Expr := (Expr.app e15480 e50)
private abbrev e15482 : Expr := (Expr.app e15481 e12604)
private abbrev e15483 : Expr := (Expr.app e15482 e15453)
private abbrev e15484 : Expr := (Expr.pi e15369 e15483)
private abbrev e15485 : Expr := (Expr.pi e15352 e15484)
private abbrev e15486 : Expr := (Expr.pi e12594 e15485)
private abbrev e15487 : Expr := (Expr.pi e1 e15486)
private abbrev e15488 : Expr := (Expr.pi e4973 e15487)
private abbrev e15489 : Expr := (Expr.app e15359 e69)
private abbrev e15490 : Expr := (Expr.app e15489 e50)
private abbrev e15491 : Expr := (Expr.app e15490 e45)
private abbrev e15492 : Expr := (Expr.app e15491 e8)
private abbrev e15493 : Expr := (Expr.pi e15488 e15492)
private abbrev e15494 : Expr := (Expr.pi e15479 e15493)
private abbrev e15495 : Expr := (Expr.pi e15355 e15494)
private abbrev e15496 : Expr := (Expr.pi e12560 e15495)
private abbrev e15497 : Expr := (Expr.pi e4973 e15496)
private abbrev e15498 : Expr := (Expr.pi e1 e15497)
private abbrev e15360 : Expr := (Expr.app e15353 e15359)
private abbrev e15499 : Expr := (Expr.app e15359 e5965)
private abbrev e15500 : Expr := (Expr.app e15499 e50)
private abbrev e15501 : Expr := (Expr.app e15500 e45)
private abbrev e15502 : Expr := (Expr.app e15501 e8)
private abbrev e15503 : Expr := (Expr.pi e15488 e15502)
private abbrev e15504 : Expr := (Expr.pi e15479 e15503)
private abbrev e15505 : Expr := (Expr.pi e15415 e15504)
private abbrev e15506 : Expr := (Expr.pi e12629 e15505)
private abbrev e15507 : Expr := (Expr.pi e4973 e15506)
private abbrev e15416 : Expr := (Expr.app e15360 e5965)
private abbrev e15508 : Expr := (Expr.app e15499 e12694)
private abbrev e15509 : Expr := (Expr.app e15508 e45)
private abbrev e15510 : Expr := (Expr.app e15509 e8)
private abbrev e15511 : Expr := (Expr.pi e15488 e15510)
private abbrev e15512 : Expr := (Expr.pi e15479 e15511)
private abbrev e15513 : Expr := (Expr.pi e15415 e15512)
private abbrev e15514 : Expr := (Expr.pi e12629 e15513)
private abbrev e15437 : Expr := (Expr.app e15416 e12694)
private abbrev e15515 : Expr := (Expr.app e15508 e12632)
private abbrev e15516 : Expr := (Expr.app e15515 e8)
private abbrev e15517 : Expr := (Expr.pi e15488 e15516)
private abbrev e15518 : Expr := (Expr.pi e15479 e15517)
private abbrev e15519 : Expr := (Expr.pi e15425 e15518)
private abbrev e15438 : Expr := (Expr.app e15437 e12632)
private abbrev e15520 : Expr := (Expr.app e15515 e15432)
private abbrev e15521 : Expr := (Expr.pi e15488 e15520)
private abbrev e15522 : Expr := (Expr.pi e15479 e15521)
private abbrev e15439 : Expr := (Expr.app e15438 e15432)
private abbrev e15523 : Expr := (Expr.pi e4973 e4973)
private abbrev e15303 : Expr := (Expr.lam e4973 e5)
private abbrev e12774 : Expr := (Expr.app e12559 e4972)
private abbrev e15527 : Expr := (Expr.app e15350 e4972)
private abbrev e15528 : Expr := (Expr.app e15527 e5)
private abbrev e15529 : Expr := (Expr.lam e15528 e4973)
private abbrev e15530 : Expr := (Expr.lam e12774 e15529)
private abbrev e15531 : Expr := (Expr.lam e4973 e15530)
private abbrev e15532 : Expr := (Expr.app e15531 e4981)
private abbrev e15524 : Expr := (Expr.app e15475 e4981)
private abbrev e15533 : Expr := (Expr.app e15530 e12584)
private abbrev e15525 : Expr := (Expr.app e15524 e12584)
private abbrev e15534 : Expr := (Expr.app e15527 e12584)
private abbrev e15535 : Expr := (Expr.lam e15534 e4973)
private abbrev e15536 : Expr := (Expr.app e15535 e15446)
private abbrev e15526 : Expr := (Expr.app e15525 e15446)
private abbrev e15440 : Expr := (Expr.app e15439 e15303)
private abbrev e12708 : Expr := (Expr.pi e12707 e9)
private abbrev e15543 : Expr := (Expr.app e15350 e6751)
private abbrev e15553 : Expr := (Expr.fvar 4 e12707)
private abbrev e15554 : Expr := (Expr.app e15543 e15553)
private abbrev e12697 : Expr := (Expr.pi e12674 e9)
private abbrev e12698 : Expr := (Expr.pi e4973 e12697)
private abbrev e15545 : Expr := (Expr.app e15276 e6751)
private abbrev e15560 : Expr := (Expr.app e15545 e12694)
private abbrev e15561 : Expr := (Expr.app e15560 e15553)
private abbrev e15546 : Expr := (Expr.app e15545 e5)
private abbrev e15555 : Expr := (Expr.app e15546 e15553)
private abbrev e15556 : Expr := (Expr.pi e4973 e15555)
private abbrev e15562 : Expr := (Expr.fvar 5 e15556)
private abbrev e15565 : Expr := (Expr.app e15545 e4981)
private abbrev e15566 : Expr := (Expr.app e15565 e15553)
private abbrev e15563 : Expr := (Expr.app e15562 e4981)
private abbrev e15567 : Expr := (Expr.lam e12674 e6752)
private abbrev e15568 : Expr := (Expr.lam e4973 e15567)
private abbrev e15569 : Expr := (Expr.app e15568 e4981)
private abbrev e15570 : Expr := (Expr.app e15567 e15553)
private abbrev e15564 : Expr := (Expr.app e6796 e15563)
private abbrev e15571 : Expr := (Expr.pi e15556 e6835)
private abbrev e15537 : Expr := (Expr.app e5 e4981)
private abbrev e15549 : Expr := (Expr.app e6796 e15537)
private abbrev e15557 : Expr := (Expr.lam e15556 e15549)
private abbrev e15572 : Expr := (Expr.pi e15554 e15571)
private abbrev e15558 : Expr := (Expr.lam e15554 e15557)
private abbrev e15559 : Expr := (Expr.fvar 5 e15554)
private abbrev e15544 : Expr := (Expr.app e15543 e5)
private abbrev e15547 : Expr := (Expr.app e15546 e8)
private abbrev e15548 : Expr := (Expr.pi e4973 e15547)
private abbrev e15573 : Expr := (Expr.pi e15548 e6835)
private abbrev e15574 : Expr := (Expr.pi e15544 e15573)
private abbrev e15575 : Expr := (Expr.pi e12707 e15574)
private abbrev e15550 : Expr := (Expr.lam e15548 e15549)
private abbrev e15551 : Expr := (Expr.lam e15544 e15550)
private abbrev e15552 : Expr := (Expr.lam e12707 e15551)
private abbrev e15576 : Expr := (Expr.app e5016 e173)
private abbrev e15577 : Expr := (Expr.pi e15369 e15576)
private abbrev e15578 : Expr := (Expr.pi e15352 e15577)
private abbrev e15579 : Expr := (Expr.pi e12594 e15578)
private abbrev e15580 : Expr := (Expr.pi e1 e15579)
private abbrev e5157 : Expr := (Expr.app e5156 e45)
private abbrev e15538 : Expr := (Expr.app e5157 e15537)
private abbrev e15539 : Expr := (Expr.lam e15369 e15538)
private abbrev e15540 : Expr := (Expr.lam e15352 e15539)
private abbrev e15541 : Expr := (Expr.lam e12594 e15540)
private abbrev e15542 : Expr := (Expr.lam e1 e15541)
private abbrev e15581 : Expr := (Expr.pi e4973 e15580)
private abbrev e2755 : Expr := (Expr.app e5 e50)
private abbrev e15256 : Expr := (Expr.app e5157 e2755)
private abbrev e15370 : Expr := (Expr.lam e15369 e15256)
private abbrev e15371 : Expr := (Expr.lam e15352 e15370)
private abbrev e15372 : Expr := (Expr.lam e12594 e15371)
private abbrev e15373 : Expr := (Expr.lam e1 e15372)
private abbrev e15374 : Expr := (Expr.lam e4973 e15373)
private abbrev e15617 : Expr := (Expr.app e12559 e6794)
private abbrev e15618 : Expr := (Expr.app e15350 e6794)
private abbrev e15619 : Expr := (Expr.app e15618 e5)
private abbrev e15620 : Expr := (Expr.lam e15619 e6827)
private abbrev e15621 : Expr := (Expr.lam e15617 e15620)
private abbrev e15622 : Expr := (Expr.lam e4973 e15621)
private abbrev e15589 : Expr := (Expr.app e15359 e6794)
private abbrev e15623 : Expr := (Expr.app e15622 e4981)
private abbrev e15590 : Expr := (Expr.app e15589 e4981)
private abbrev e15591 : Expr := (Expr.app e12602 e6751)
private abbrev e15602 : Expr := (Expr.app e15591 e15553)
private abbrev e15624 : Expr := (Expr.app e15621 e15602)
private abbrev e15603 : Expr := (Expr.app e15590 e15602)
private abbrev e15625 : Expr := (Expr.app e15618 e15602)
private abbrev e15626 : Expr := (Expr.lam e15625 e6827)
private abbrev e15594 : Expr := (Expr.app e15449 e6751)
private abbrev e15604 : Expr := (Expr.app e15594 e15553)
private abbrev e15610 : Expr := (Expr.app e15604 e15559)
private abbrev e15614 : Expr := (Expr.fvar 6 e15556)
private abbrev e15615 : Expr := (Expr.app e15610 e15614)
private abbrev e15627 : Expr := (Expr.app e15626 e15615)
private abbrev e15616 : Expr := (Expr.app e15603 e15615)
private abbrev e15611 : Expr := (Expr.app e15610 e5)
private abbrev e15612 : Expr := (Expr.app e15603 e15611)
private abbrev e15613 : Expr := (Expr.pi e15556 e15612)
private abbrev e15605 : Expr := (Expr.app e15604 e7)
private abbrev e15606 : Expr := (Expr.app e15605 e5)
private abbrev e15607 : Expr := (Expr.app e15603 e15606)
private abbrev e15608 : Expr := (Expr.pi e15556 e15607)
private abbrev e15609 : Expr := (Expr.pi e15554 e15608)
private abbrev e15592 : Expr := (Expr.app e15591 e8)
private abbrev e15593 : Expr := (Expr.app e15590 e15592)
private abbrev e15595 : Expr := (Expr.app e15594 e8)
private abbrev e15596 : Expr := (Expr.app e15595 e7)
private abbrev e15597 : Expr := (Expr.app e15596 e5)
private abbrev e15598 : Expr := (Expr.app e15593 e15597)
private abbrev e15599 : Expr := (Expr.pi e15548 e15598)
private abbrev e15600 : Expr := (Expr.pi e15544 e15599)
private abbrev e15601 : Expr := (Expr.pi e12707 e15600)
private abbrev e15582 : Expr := (Expr.app e15480 e4981)
private abbrev e15583 : Expr := (Expr.app e15582 e12604)
private abbrev e15584 : Expr := (Expr.app e15583 e15453)
private abbrev e15585 : Expr := (Expr.pi e15369 e15584)
private abbrev e15586 : Expr := (Expr.pi e15352 e15585)
private abbrev e15587 : Expr := (Expr.pi e12594 e15586)
private abbrev e15588 : Expr := (Expr.pi e1 e15587)
private abbrev e15441 : Expr := (Expr.app e15440 e15374)
private abbrev e15628 : Expr := (Expr.app e15499 e5)
private abbrev e15629 : Expr := (Expr.app e15628 e12632)
private abbrev e15630 : Expr := (Expr.app e15629 e15432)
private abbrev e15631 : Expr := (Expr.pi e4973 e15630)
private abbrev e15417 : Expr := (Expr.app e15416 e5)
private abbrev e15426 : Expr := (Expr.app e15417 e12632)
private abbrev e15433 : Expr := (Expr.app e15426 e15432)
private abbrev e15434 : Expr := (Expr.app e15433 e15303)
private abbrev e15435 : Expr := (Expr.app e15434 e15374)
private abbrev e15436 : Expr := (Expr.lam e4973 e15435)
private abbrev e15632 : Expr := (Expr.app e15629 e7)
private abbrev e15633 : Expr := (Expr.pi e4973 e15632)
private abbrev e15634 : Expr := (Expr.pi e15425 e15633)
private abbrev e15427 : Expr := (Expr.app e15426 e7)
private abbrev e15428 : Expr := (Expr.app e15427 e15303)
private abbrev e15429 : Expr := (Expr.app e15428 e15374)
private abbrev e15430 : Expr := (Expr.lam e4973 e15429)
private abbrev e15431 : Expr := (Expr.lam e15425 e15430)
private abbrev e15635 : Expr := (Expr.app e15628 e8)
private abbrev e15636 : Expr := (Expr.app e15635 e7)
private abbrev e15637 : Expr := (Expr.pi e4973 e15636)
private abbrev e15638 : Expr := (Expr.pi e15415 e15637)
private abbrev e15639 : Expr := (Expr.pi e12629 e15638)
private abbrev e15418 : Expr := (Expr.app e15417 e8)
private abbrev e15419 : Expr := (Expr.app e15418 e7)
private abbrev e15420 : Expr := (Expr.app e15419 e15303)
private abbrev e15421 : Expr := (Expr.app e15420 e15374)
private abbrev e15422 : Expr := (Expr.lam e4973 e15421)
private abbrev e15423 : Expr := (Expr.lam e15415 e15422)
private abbrev e15424 : Expr := (Expr.lam e12629 e15423)
private abbrev e15640 : Expr := (Expr.app e15359 e45)
private abbrev e15641 : Expr := (Expr.app e15640 e5)
private abbrev e15642 : Expr := (Expr.app e15641 e8)
private abbrev e15643 : Expr := (Expr.app e15642 e7)
private abbrev e15644 : Expr := (Expr.pi e4973 e15643)
private abbrev e15645 : Expr := (Expr.pi e15352 e15644)
private abbrev e15646 : Expr := (Expr.pi e12565 e15645)
private abbrev e15647 : Expr := (Expr.pi e1 e15646)
private abbrev e15361 : Expr := (Expr.app e15360 e45)
private abbrev e15362 : Expr := (Expr.app e15361 e5)
private abbrev e15363 : Expr := (Expr.app e15362 e8)
private abbrev e15364 : Expr := (Expr.app e15363 e7)
private abbrev e15365 : Expr := (Expr.app e15364 e15303)
private abbrev e15375 : Expr := (Expr.app e15365 e15374)
private abbrev e15376 : Expr := (Expr.lam e4973 e15375)
private abbrev e15377 : Expr := (Expr.lam e15352 e15376)
private abbrev e15378 : Expr := (Expr.lam e12565 e15377)
private abbrev e15379 : Expr := (Expr.lam e1 e15378)
private abbrev e15652 : Expr := (Expr.app e15395 e12632)
private abbrev e15650 : Expr := (Expr.app e15408 e12632)
private abbrev e15655 : Expr := (Expr.app e15340 e12694)
private abbrev e15653 : Expr := (Expr.app e15391 e12694)
private abbrev e15656 : Expr := (Expr.app e15339 e12632)
private abbrev e15654 : Expr := (Expr.app e15653 e12632)
private abbrev e15657 : Expr := (Expr.app e15469 e12694)
private abbrev e15658 : Expr := (Expr.app e15468 e12632)
private abbrev e15659 : Expr := (Expr.app e15470 e15432)
private abbrev e15651 : Expr := (Expr.pi e15425 e15650)
private abbrev e15648 : Expr := (Expr.pi e15415 e15409)
private abbrev e15649 : Expr := (Expr.pi e12701 e15648)
private abbrev e15380 : Expr := (Expr.app e15349 e15379)
private abbrev e15660 : Expr := (Expr.app e15395 e15334)
private abbrev e15661 : Expr := (Expr.app e15392 e15334)
private abbrev e15662 : Expr := (Expr.pi e4973 e15661)
private abbrev e15663 : Expr := (Expr.app e15391 e10732)
private abbrev e15664 : Expr := (Expr.app e15663 e15334)
private abbrev e15381 : Expr := (Expr.app e15380 e10732)
private abbrev e2706 : Expr := (Expr.app e79 e5)
private abbrev e2707 : Expr := (Expr.app e2706 e7)
private abbrev e15278 : Expr := (Expr.pi e4973 e2707)
private abbrev e15279 : Expr := (Expr.lam e12565 e15278)
private abbrev e15280 : Expr := (Expr.lam e1 e15279)
private abbrev e15281 : Expr := (Expr.app e15277 e15280)
private abbrev e15324 : Expr := (Expr.app e15281 e5965)
private abbrev e15335 : Expr := (Expr.app e15324 e15334)
private abbrev e2716 : Expr := (Expr.app e74 e5)
private abbrev e2717 : Expr := (Expr.app e2716 e7)
private abbrev e15284 : Expr := (Expr.pi e4973 e2717)
private abbrev e15285 : Expr := (Expr.lam e12565 e15284)
private abbrev e15286 : Expr := (Expr.lam e1 e15285)
private abbrev e15287 : Expr := (Expr.app e12564 e15286)
private abbrev e15288 : Expr := (Expr.app e15287 e7)
private abbrev e15289 : Expr := (Expr.app e15288 e5)
private abbrev e15291 : Expr := (Expr.app e15290 e50)
private abbrev e2318 : Expr := (Expr.app e180 e8)
private abbrev e2319 : Expr := (Expr.app e2318 e5)
private abbrev e2320 : Expr := (Expr.app e2319 e7)
private abbrev e13125 : Expr := (Expr.pi e4973 e2320)
private abbrev e13126 : Expr := (Expr.lam e12565 e13125)
private abbrev e13127 : Expr := (Expr.lam e1 e13126)
private abbrev e13399 : Expr := (Expr.app e12564 e13127)
private abbrev e15292 : Expr := (Expr.app e13399 e8)
private abbrev e15293 : Expr := (Expr.app e15292 e5)
private abbrev e15294 : Expr := (Expr.lam e15293 e12511)
private abbrev e15295 : Expr := (Expr.lam e12560 e15294)
private abbrev e15296 : Expr := (Expr.lam e4973 e15295)
private abbrev e15297 : Expr := (Expr.lam e1 e15296)
private abbrev e15298 : Expr := (Expr.app e15291 e15297)
private abbrev e15299 : Expr := (Expr.app e15298 e45)
private abbrev e15300 : Expr := (Expr.app e15299 e5)
private abbrev e15301 : Expr := (Expr.app e15300 e8)
private abbrev e15302 : Expr := (Expr.app e15301 e7)
private abbrev e15304 : Expr := (Expr.app e15302 e15303)
private abbrev e15305 : Expr := (Expr.app e13399 e7)
private abbrev e15306 : Expr := (Expr.app e15305 e5)
private abbrev e2750 : Expr := (Expr.app e161 e45)
private abbrev e2751 : Expr := (Expr.app e2750 e5)
private abbrev e2752 : Expr := (Expr.app e2751 e8)
private abbrev e15307 : Expr := (Expr.pi e4973 e2752)
private abbrev e15308 : Expr := (Expr.lam e15307 e15256)
private abbrev e15309 : Expr := (Expr.lam e15306 e15308)
private abbrev e15310 : Expr := (Expr.lam e12594 e15309)
private abbrev e15311 : Expr := (Expr.lam e1 e15310)
private abbrev e15312 : Expr := (Expr.lam e4973 e15311)
private abbrev e15313 : Expr := (Expr.app e15304 e15312)
private abbrev e15314 : Expr := (Expr.lam e4973 e15313)
private abbrev e15315 : Expr := (Expr.lam e15289 e15314)
private abbrev e15316 : Expr := (Expr.lam e12565 e15315)
private abbrev e15317 : Expr := (Expr.lam e1 e15316)
private abbrev e15336 : Expr := (Expr.app e15335 e15317)
private abbrev e15337 : Expr := (Expr.app e15336 e10732)
private abbrev e15338 : Expr := (Expr.letE e12563 e15276 e15337)
private abbrev e15665 : Expr := (Expr.app e15663 e5)
private abbrev e15666 : Expr := (Expr.pi e12629 e15665)
private abbrev e15325 : Expr := (Expr.app e15324 e7)
private abbrev e15326 : Expr := (Expr.app e15325 e15317)
private abbrev e15331 : Expr := (Expr.app e15326 e10732)
private abbrev e15332 : Expr := (Expr.letE e12563 e15276 e15331)
private abbrev e15333 : Expr := (Expr.lam e12629 e15332)
private abbrev e15667 : Expr := (Expr.app e15391 e7)
private abbrev e15668 : Expr := (Expr.app e15667 e5)
private abbrev e15669 : Expr := (Expr.pi e12629 e15668)
private abbrev e15670 : Expr := (Expr.pi e4973 e15669)
private abbrev e15327 : Expr := (Expr.app e15326 e8)
private abbrev e15328 : Expr := (Expr.letE e12563 e15276 e15327)
private abbrev e15329 : Expr := (Expr.lam e12629 e15328)
private abbrev e15330 : Expr := (Expr.lam e4973 e15329)
private abbrev e15671 : Expr := (Expr.app e15341 e7)
private abbrev e15672 : Expr := (Expr.app e15671 e5)
private abbrev e15673 : Expr := (Expr.pi e12560 e15672)
private abbrev e15674 : Expr := (Expr.pi e4973 e15673)
private abbrev e15675 : Expr := (Expr.pi e1 e15674)
private abbrev e15282 : Expr := (Expr.app e15281 e45)
private abbrev e15283 : Expr := (Expr.app e15282 e7)
private abbrev e15318 : Expr := (Expr.app e15283 e15317)
private abbrev e15319 : Expr := (Expr.app e15318 e8)
private abbrev e15320 : Expr := (Expr.letE e12563 e15276 e15319)
private abbrev e15321 : Expr := (Expr.lam e12560 e15320)
private abbrev e15322 : Expr := (Expr.lam e4973 e15321)
private abbrev e15323 : Expr := (Expr.lam e1 e15322)
private abbrev e7141 : Expr := (Expr.app e4965 e50)
private abbrev e2697 : Expr := (Expr.app e121 e7)
private abbrev e15218 : Expr := (Expr.lam e2697 e5980)
private abbrev e15219 : Expr := (Expr.lam e7141 e15218)
private abbrev e15220 : Expr := (Expr.lam e1 e15219)
private abbrev e15676 : Expr := (Expr.app e15220 e8)
private abbrev e15677 : Expr := (Expr.app e15676 e7)
private abbrev e15678 : Expr := (Expr.app e15677 e5)
private abbrev e15679 : Expr := (Expr.pi e665 e15678)
private abbrev e15680 : Expr := (Expr.pi e5941 e15679)
private abbrev e15681 : Expr := (Expr.pi e1 e15680)
private abbrev e15682 : Expr := (Expr.pi e1 e15681)
private abbrev e2698 : Expr := (Expr.pi e2697 e9)
private abbrev e15216 : Expr := (Expr.pi e7141 e2698)
private abbrev e15217 : Expr := (Expr.pi e1 e15216)
private abbrev e2705 : Expr := (Expr.app e86 e50)
private abbrev e15221 : Expr := (Expr.pi e12500 e2707)
private abbrev e15222 : Expr := (Expr.lam e122 e15221)
private abbrev e15223 : Expr := (Expr.lam e1 e15222)
private abbrev e15224 : Expr := (Expr.app e2705 e15223)
private abbrev e15225 : Expr := (Expr.app e15224 e45)
private abbrev e15226 : Expr := (Expr.app e15225 e7)
private abbrev e2714 : Expr := (Expr.app e68 e97)
private abbrev e149 : Expr := (Expr.app e148 e5)
private abbrev e6884 : Expr := (Expr.app e4965 e159)
private abbrev e15227 : Expr := (Expr.pi e6884 e2717)
private abbrev e15228 : Expr := (Expr.lam e149 e15227)
private abbrev e15229 : Expr := (Expr.lam e1 e15228)
private abbrev e15230 : Expr := (Expr.app e2714 e15229)
private abbrev e15231 : Expr := (Expr.app e15230 e7)
private abbrev e15232 : Expr := (Expr.app e15231 e5)
private abbrev e15234 : Expr := (Expr.app e15233 e159)
private abbrev e15235 : Expr := (Expr.app e15234 e50)
private abbrev e2728 : Expr := (Expr.app e830 e7)
private abbrev e974 : Expr := (Expr.app e68 e201)
private abbrev e976 : Expr := (Expr.app e975 e5)
private abbrev e12926 : Expr := (Expr.app e4965 e856)
private abbrev e15236 : Expr := (Expr.pi e12926 e2320)
private abbrev e15237 : Expr := (Expr.lam e976 e15236)
private abbrev e15238 : Expr := (Expr.lam e1 e15237)
private abbrev e15239 : Expr := (Expr.app e974 e15238)
private abbrev e15240 : Expr := (Expr.app e15239 e8)
private abbrev e15241 : Expr := (Expr.app e15240 e5)
private abbrev e15242 : Expr := (Expr.lam e15241 e12511)
private abbrev e15243 : Expr := (Expr.lam e2728 e15242)
private abbrev e15244 : Expr := (Expr.lam e12519 e15243)
private abbrev e15245 : Expr := (Expr.lam e1 e15244)
private abbrev e15246 : Expr := (Expr.app e15235 e15245)
private abbrev e15247 : Expr := (Expr.app e15246 e45)
private abbrev e15248 : Expr := (Expr.app e15247 e5)
private abbrev e15249 : Expr := (Expr.app e15248 e8)
private abbrev e15250 : Expr := (Expr.app e15249 e7)
private abbrev e15251 : Expr := (Expr.lam e6884 e5)
private abbrev e15252 : Expr := (Expr.app e15250 e15251)
private abbrev e938 : Expr := (Expr.app e30 e180)
private abbrev e2747 : Expr := (Expr.app e938 e5)
private abbrev e15253 : Expr := (Expr.app e15239 e7)
private abbrev e15254 : Expr := (Expr.app e15253 e5)
private abbrev e15255 : Expr := (Expr.pi e12526 e2752)
private abbrev e15257 : Expr := (Expr.lam e15255 e15256)
private abbrev e15258 : Expr := (Expr.lam e15254 e15257)
private abbrev e15259 : Expr := (Expr.lam e2747 e15258)
private abbrev e15260 : Expr := (Expr.lam e1 e15259)
private abbrev e15261 : Expr := (Expr.lam e6884 e15260)
private abbrev e15262 : Expr := (Expr.app e15252 e15261)
private abbrev e15263 : Expr := (Expr.lam e12512 e15262)
private abbrev e15264 : Expr := (Expr.lam e15232 e15263)
private abbrev e15265 : Expr := (Expr.lam e122 e15264)
private abbrev e15266 : Expr := (Expr.lam e1 e15265)
private abbrev e15267 : Expr := (Expr.app e15226 e15266)
private abbrev e15268 : Expr := (Expr.app e15267 e8)
private abbrev e15269 : Expr := (Expr.letE e15217 e15220 e15268)
private abbrev e15270 : Expr := (Expr.lam e665 e15269)
private abbrev e15271 : Expr := (Expr.lam e5941 e15270)
private abbrev e15272 : Expr := (Expr.lam e1 e15271)
private abbrev e15273 : Expr := (Expr.lam e1 e15272)
private abbrev e2696 : Expr := (Expr.app e121 e50)
private abbrev e2701 : Expr := (Expr.app e148 e8)
private abbrev e2702 : Expr := (Expr.lam e2697 e2701)
private abbrev e2703 : Expr := (Expr.lam e2696 e2702)
private abbrev e2704 : Expr := (Expr.lam e1 e2703)
private abbrev e15683 : Expr := (Expr.app e2704 e8)
private abbrev e15684 : Expr := (Expr.app e15683 e7)
private abbrev e15685 : Expr := (Expr.app e15684 e5)
private abbrev e15686 : Expr := (Expr.pi e665 e15685)
private abbrev e15687 : Expr := (Expr.pi e665 e15686)
private abbrev e15688 : Expr := (Expr.pi e1 e15687)
private abbrev e15689 : Expr := (Expr.pi e1 e15688)
private abbrev e15690 : Expr := (Expr.pi e1 e15689)
private abbrev e2699 : Expr := (Expr.pi e2696 e2698)
private abbrev e2700 : Expr := (Expr.pi e1 e2699)
private abbrev e2708 : Expr := (Expr.pi e2223 e2707)
private abbrev e2709 : Expr := (Expr.lam e122 e2708)
private abbrev e2710 : Expr := (Expr.lam e1 e2709)
private abbrev e2711 : Expr := (Expr.app e2705 e2710)
private abbrev e2712 : Expr := (Expr.app e2711 e45)
private abbrev e2713 : Expr := (Expr.app e2712 e7)
private abbrev e162 : Expr := (Expr.app e33 e161)
private abbrev e2715 : Expr := (Expr.app e162 e159)
private abbrev e2718 : Expr := (Expr.pi e2715 e2717)
private abbrev e2719 : Expr := (Expr.lam e149 e2718)
private abbrev e2720 : Expr := (Expr.lam e1 e2719)
private abbrev e2721 : Expr := (Expr.app e2714 e2720)
private abbrev e2722 : Expr := (Expr.app e2721 e7)
private abbrev e2723 : Expr := (Expr.app e2722 e5)
private abbrev e2725 : Expr := (Expr.app e2724 e161)
private abbrev e2726 : Expr := (Expr.app e2725 e159)
private abbrev e2727 : Expr := (Expr.app e2726 e50)
private abbrev e950 : Expr := (Expr.app e33 e949)
private abbrev e2366 : Expr := (Expr.app e950 e856)
private abbrev e2729 : Expr := (Expr.pi e2366 e2320)
private abbrev e2730 : Expr := (Expr.lam e976 e2729)
private abbrev e2731 : Expr := (Expr.lam e1 e2730)
private abbrev e2732 : Expr := (Expr.app e974 e2731)
private abbrev e2733 : Expr := (Expr.app e2732 e8)
private abbrev e2734 : Expr := (Expr.app e2733 e5)
private abbrev e2735 : Expr := (Expr.app e857 e45)
private abbrev e2736 : Expr := (Expr.lam e2734 e2735)
private abbrev e2737 : Expr := (Expr.lam e2728 e2736)
private abbrev e2738 : Expr := (Expr.lam e2253 e2737)
private abbrev e2739 : Expr := (Expr.lam e1 e2738)
private abbrev e2740 : Expr := (Expr.app e2727 e2739)
private abbrev e2741 : Expr := (Expr.app e2740 e45)
private abbrev e2742 : Expr := (Expr.app e2741 e5)
private abbrev e2743 : Expr := (Expr.app e2742 e8)
private abbrev e2744 : Expr := (Expr.app e2743 e7)
private abbrev e2745 : Expr := (Expr.lam e2715 e5)
private abbrev e2746 : Expr := (Expr.app e2744 e2745)
private abbrev e2748 : Expr := (Expr.app e2732 e7)
private abbrev e2749 : Expr := (Expr.app e2748 e5)
private abbrev e2753 : Expr := (Expr.pi e2264 e2752)
private abbrev e1135 : Expr := (Expr.app e179 e949)
private abbrev e2754 : Expr := (Expr.app e1135 e45)
private abbrev e2756 : Expr := (Expr.app e2754 e2755)
private abbrev e2757 : Expr := (Expr.lam e2753 e2756)
private abbrev e2758 : Expr := (Expr.lam e2749 e2757)
private abbrev e2759 : Expr := (Expr.lam e2747 e2758)
private abbrev e2760 : Expr := (Expr.lam e1 e2759)
private abbrev e2761 : Expr := (Expr.lam e2715 e2760)
private abbrev e2762 : Expr := (Expr.app e2746 e2761)
private abbrev e2763 : Expr := (Expr.lam e2238 e2762)
private abbrev e2764 : Expr := (Expr.lam e2723 e2763)
private abbrev e2765 : Expr := (Expr.lam e122 e2764)
private abbrev e2766 : Expr := (Expr.lam e1 e2765)
private abbrev e2767 : Expr := (Expr.app e2713 e2766)
private abbrev e2768 : Expr := (Expr.app e2767 e8)
private abbrev e2769 : Expr := (Expr.letE e2700 e2704 e2768)
private abbrev e2770 : Expr := (Expr.lam e665 e2769)
private abbrev e2771 : Expr := (Expr.lam e665 e2770)
private abbrev e2772 : Expr := (Expr.lam e1 e2771)
private abbrev e2773 : Expr := (Expr.lam e1 e2772)
private abbrev e2774 : Expr := (Expr.lam e1 e2773)
private abbrev e15691 : Expr := (Expr.app e15340 e10732)
private abbrev e15692 : Expr := (Expr.app e15339 e15334)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 74 1 e13 0
  c4 : G.1.constType 75 0 e20 0
  c6 : G.1.constType 65 0 e29 0
  c8 : G.1.constType 962 0 e85 0
  c9 : G.1.constType 959 0 e67 0
  c14 : G.1.constType 67 0 e178 0
  c120 : G.1.constType 982 0 e2315 0
  v2 : G.1.constValue 74 e16 0
  v4 : G.1.constValue 75 e31 0
  plain2 : G.1.natOpClass 74 = 0
  elim2 : G.1.eliminator 74 = false
  plain4 : G.1.natOpClass 75 = 0
  elim4 : G.1.eliminator 75 = false
  plain6 : G.1.natOpClass 65 = 0
  elim6 : G.1.eliminator 65 = false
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

private theorem h319 (s : Reads G) : Core.Check G.1 G.2 e86 e85 :=
  baseFull (.check_const 962 0 0 [] e85 e85 rfl s.c8 (by lv) ⟨by decide, by decide⟩)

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

private theorem h383 (s : Reads G) : Core.Red G.1 G.2 e32 e31 :=
  baseFull (.red_delta 75 0 0 [] e31 e20 e31 rfl s.plain4 s.elim4 s.v4 s.c4 (by lv) ⟨by decide, by decide⟩)

private theorem h389 (s : Reads G) : Core.Red G.1 G.2 e5099 e30 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 71 0 e32 e31 e30 (.inr (h383 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨72,1,1,0,0,[Level.zero],[e1,e30],s.le.fields,by decide,s.le.parent,IotaWitness.spine 72 [Level.zero] [e1,e30],getOfLookup rfl,⟨rfl,⟨0,s.le.data⟩,rfl,s.le.universes.symm⟩⟩

private theorem h390 (s : Reads G) : Core.Red G.1 G.2 e5100 e5016 :=
  baseFull (.red_app e5099 e30 e4964 (h389 s) ⟨by decide, by decide⟩)

private theorem h468 (s : Reads G) : Core.Check G.1 G.2 e68 e67 :=
  baseFull (.check_const 959 0 0 [] e67 e67 rfl s.c9 (by lv) ⟨by decide, by decide⟩)

private theorem h818 (s : Reads G) : Core.Check G.1 G.2 e30 e29 :=
  baseFull (.check_const 65 0 0 [] e29 e29 rfl s.c6 (by lv) ⟨by decide, by decide⟩)

private theorem h842 (s : Reads G) : Core.Check G.1 G.2 e179 e178 :=
  baseFull (.check_const 67 0 0 [] e178 e178 rfl s.c14 (by lv) ⟨by decide, by decide⟩)

private theorem h2540 (s : Reads G) : Core.Check G.1 G.2 e5965 e1 :=
  baseFull (.check_fvar 2 e1 ⟨by decide, by decide⟩)

private theorem h4528 (s : Reads G) : Core.Check G.1 G.2 e6610 e9 :=
  baseFull (.check_app e4965 e5965 e28 e1 e9 e1 e9 (h58 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4636 (s : Reads G) : Core.Check G.1 G.2 e6751 e1 :=
  baseFull (.check_fvar 3 e1 ⟨by decide, by decide⟩)

private theorem h4659 (s : Reads G) : Core.Red G.1 G.2 e6752 e6771 :=
  baseFull (.red_app e4965 e5095 e6751 (h369 s) ⟨by decide, by decide⟩)

private theorem h4660 (s : Reads G) : Core.Red G.1 G.2 e6771 e6772 :=
  baseFull (.red_app e5095 e5100 e6751 (h380 s) ⟨by decide, by decide⟩)

private theorem h4661 (s : Reads G) : Core.Red G.1 G.2 e6772 e6769 :=
  baseFull (.red_app e5100 e5016 e6751 (h390 s) ⟨by decide, by decide⟩)

private theorem h4664 (s : Reads G) : Core.DefEq G.1 G.2 e6772 e6769 true :=
  baseFull (.defeq_red e6772 e6769 e6769 true true false (h4661 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4964,e6751]) s.elim6 s.plain6) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4665 (s : Reads G) : Core.DefEq G.1 G.2 e6771 e6769 true :=
  baseFull (.defeq_red e6771 e6772 e6769 true true true (h4660 s) (fun _ => h4664 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4666 (s : Reads G) : Core.DefEq G.1 G.2 e6752 e6769 true :=
  baseFull (.defeq_red e6752 e6771 e6769 true true true (h4659 s) (fun _ => h4665 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4816 (s : Reads G) : Core.Check G.1 G.2 e5156 e6834 :=
  baseFull (.check_app e179 e4964 e178 e1 e177 e1 e6834 (h842 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e177 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4822 (s : Reads G) : Core.Check G.1 G.2 e6796 e6836 :=
  baseFull (.check_app e5156 e6751 e6834 e1 e6833 e1 e6836 (h4816 s) (.inl rfl) (h4636 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6751] rfl e6833 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4825 (s : Reads G) : Core.Red G.1 G.2 e6827 e6837 :=
  baseFull (.red_app e4965 e5095 e6794 (h369 s) ⟨by decide, by decide⟩)

private theorem h4826 (s : Reads G) : Core.Red G.1 G.2 e6837 e6838 :=
  baseFull (.red_app e5095 e5100 e6794 (h380 s) ⟨by decide, by decide⟩)

private theorem h4827 (s : Reads G) : Core.Red G.1 G.2 e6838 e6835 :=
  baseFull (.red_app e5100 e5016 e6794 (h390 s) ⟨by decide, by decide⟩)

private theorem h4830 (s : Reads G) : Core.DefEq G.1 G.2 e6838 e6835 true :=
  baseFull (.defeq_red e6838 e6835 e6835 true true false (h4827 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4964,e6794]) s.elim6 s.plain6) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4831 (s : Reads G) : Core.DefEq G.1 G.2 e6837 e6835 true :=
  baseFull (.defeq_red e6837 e6838 e6835 true true true (h4826 s) (fun _ => h4830 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4832 (s : Reads G) : Core.DefEq G.1 G.2 e6827 e6835 true :=
  baseFull (.defeq_red e6827 e6837 e6835 true true true (h4825 s) (fun _ => h4831 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14866 (s : Reads G) : Core.Check G.1 G.2 e10732 e4973 :=
  baseFull (.check_fvar 3 e4973 ⟨by decide, by decide⟩)

private theorem h20643 (s : Reads G) : Core.Check G.1 G.2 e12559 e28 :=
  baseFull (.check_app e33 e4972 e29 e1 e28 e1 e28 (h55 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20644 (s : Reads G) : Core.Check G.1 G.2 e12629 e9 :=
  baseFull (.check_app e12559 e5965 e28 e1 e9 e1 e9 (h20643 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20646 (s : Reads G) : Core.Check G.1 G.2 e12630 e0 :=
  baseFull (.check_pi e12629 e9 e9 e9 e0 3 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e12632] rfl e9 0 (by decide)) (h20644 s) (.inl rfl) (h222 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h20647 (s : Reads G) : Core.Check G.1 G.2 e12631 e0 :=
  baseFull (.check_pi e4973 e12630 e12630 e9 e0 3 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e10732] rfl e12630 0 (by decide)) (h61 s) (.inl rfl) (h20646 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h20648 (s : Reads G) : Core.Check G.1 G.2 e12563 e0 :=
  baseFull (.check_pi e1 e12562 e12631 e0 e0 2 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5965] rfl e12562 0 (by decide)) (h1 s) (.inl rfl) (h20647 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h20809 (s : Reads G) : Core.Check G.1 G.2 e12564 e12686 :=
  baseFull (.check_app e68 e4972 e67 e1 e66 e1 e12686 (h468 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e66 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20834 (s : Reads G) : Core.Check G.1 G.2 e12694 e4973 :=
  baseFull (.check_fvar 5 e4973 ⟨by decide, by decide⟩)

private theorem h20853 (s : Reads G) : Core.Red G.1 G.2 e12559 e12703 :=
  baseFull (.red_app e33 e5094 e4972 (h368 s) ⟨by decide, by decide⟩)

private theorem h20854 (s : Reads G) : Core.Red G.1 G.2 e12629 e12704 :=
  baseFull (.red_app e12559 e12703 e5965 (h20853 s) ⟨by decide, by decide⟩)

private theorem h20855 (s : Reads G) : Core.Red G.1 G.2 e12703 e12705 :=
  baseFull (.red_app e5094 e5099 e4972 (h379 s) ⟨by decide, by decide⟩)

private theorem h20856 (s : Reads G) : Core.Red G.1 G.2 e12704 e12706 :=
  baseFull (.red_app e12703 e12705 e5965 (h20855 s) ⟨by decide, by decide⟩)

private theorem h20857 (s : Reads G) : Core.Red G.1 G.2 e12705 e12593 :=
  baseFull (.red_app e5099 e30 e4972 (h389 s) ⟨by decide, by decide⟩)

private theorem h20858 (s : Reads G) : Core.Red G.1 G.2 e12706 e12701 :=
  baseFull (.red_app e12705 e12593 e5965 (h20857 s) ⟨by decide, by decide⟩)

private theorem h20862 (s : Reads G) : Core.DefEq G.1 G.2 e12706 e12701 true :=
  baseFull (.defeq_red e12706 e12701 e12701 true true false (h20858 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4972,e5965]) s.elim6 s.plain6) ⟨by decide, by decide,.inr rfl⟩)

private theorem h20863 (s : Reads G) : Core.DefEq G.1 G.2 e12704 e12701 true :=
  baseFull (.defeq_red e12704 e12706 e12701 true true true (h20856 s) (fun _ => h20862 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h20864 (s : Reads G) : Core.DefEq G.1 G.2 e12629 e12701 true :=
  baseFull (.defeq_red e12629 e12704 e12701 true true true (h20854 s) (fun _ => h20863 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h20865 (s : Reads G) : Core.DefEq G.1 G.2 e12630 e12702 true :=
  baseFull (.defeq_pi e12629 e12701 e9 e9 e9 e9 3 true true (fun _ => h20864 s) (by decide) (by decide) (by exact plugCorrect [e12632] rfl e9 0 (by decide)) (by exact plugCorrect [e12632] rfl e9 0 (by decide)) (fun h => (h rfl).elim) ⟨by decide,by decide,.inr rfl⟩)

private theorem h20866 (s : Reads G) : Core.DefEq G.1 G.2 e12700 e12685 true :=
  baseFull (.defeq_pi e1 e1 e12699 e12684 e12630 e12702 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e5965] rfl e12699 0 (by decide)) (by exact plugCorrect [e5965] rfl e12684 0 (by decide)) (fun _ => h20865 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h20873 (s : Reads G) : Core.Red G.1 G.2 e12674 e12709 :=
  baseFull (.red_app e12559 e12703 e6751 (h20853 s) ⟨by decide, by decide⟩)

private theorem h20874 (s : Reads G) : Core.Red G.1 G.2 e12709 e12710 :=
  baseFull (.red_app e12703 e12705 e6751 (h20855 s) ⟨by decide, by decide⟩)

private theorem h20875 (s : Reads G) : Core.Red G.1 G.2 e12710 e12707 :=
  baseFull (.red_app e12705 e12593 e6751 (h20857 s) ⟨by decide, by decide⟩)

private theorem h20878 (s : Reads G) : Core.DefEq G.1 G.2 e12710 e12707 true :=
  baseFull (.defeq_red e12710 e12707 e12707 true true false (h20875 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4972,e6751]) s.elim6 s.plain6) ⟨by decide, by decide,.inr rfl⟩)

private theorem h20879 (s : Reads G) : Core.DefEq G.1 G.2 e12709 e12707 true :=
  baseFull (.defeq_red e12709 e12710 e12707 true true true (h20874 s) (fun _ => h20878 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h20880 (s : Reads G) : Core.DefEq G.1 G.2 e12674 e12707 true :=
  baseFull (.defeq_red e12674 e12709 e12707 true true true (h20873 s) (fun _ => h20879 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21036 (s : Reads G) : Core.Check G.1 G.2 e12680 e4973 :=
  baseFull (.check_fvar 4 e4973 ⟨by decide, by decide⟩)

private theorem h21130 (s : Reads G) : Core.Check G.1 G.2 e12593 e28 :=
  baseFull (.check_app e30 e4972 e29 e1 e28 e1 e28 (h818 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h27177 (s : Reads G) : Core.Check G.1 G.2 e15214 e9 :=
  baseFull (.check_pi e12629 e6610 e6610 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e12632] rfl e6610 0 (by decide)) (h20644 s) (.inl rfl) (h4528 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h27178 (s : Reads G) : Core.Check G.1 G.2 e15215 e9 :=
  baseFull (.check_pi e4973 e15214 e15214 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e10732] rfl e15214 0 (by decide)) (h61 s) (.inl rfl) (h27177 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h27179 (s : Reads G) : Core.Check G.1 G.2 e15213 e9 :=
  baseFull (.check_pi e1 e15212 e15215 e0 e9 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e5965] rfl e15212 0 (by decide)) (h1 s) (.inl rfl) (h27178 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h27180 (s : Reads G) : Core.Check G.1 G.2 e15210 e9 :=
  baseFull (.check_pi e1 e15209 e15213 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4972] rfl e15209 0 (by decide)) (h1 s) (.inl rfl) (h27179 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h27181 (s : Reads G) : Core.Check G.1 G.2 e2695 e9 :=
  baseFull (.check_pi e1 e2694 e15210 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4964] rfl e2694 0 (by decide)) (h1 s) (.inl rfl) (h27180 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h27381 (s : Reads G) : Core.Check G.1 G.2 e15339 e12630 :=
  baseFull (.check_lam e12629 e6610 e6610 e9 e9 e9 3 Level.zero (by decide) (by exact plugCorrect [e12632] rfl e6610 0 (by decide)) (h20644 s) (.inl rfl) (h4528 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h27383 (s : Reads G) : Core.Check G.1 G.2 e15340 e12631 :=
  baseFull (.check_lam e4973 e15339 e15339 e12630 e12630 e9 3 Level.zero (by decide) (by exact plugCorrect [e10732] rfl e15339 0 (by decide)) (h61 s) (.inl rfl) (h27381 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h27390 (s : Reads G) : Core.Check G.1 G.2 e15276 e12563 :=
  baseFull (.check_lam e1 e15275 e15340 e12631 e12562 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5965] rfl e15275 0 (by decide)) (h1 s) (.inl rfl) (h27383 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h27513 (s : Reads G) : Core.Check G.1 G.2 e15277 e15390 :=
  baseFull (.check_app e86 e4972 e85 e1 e84 e1 e15390 (h319 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e84 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h27531 (s : Reads G) : Core.Check G.1 G.2 e15391 e12631 :=
  baseFull (.check_app e15276 e5965 e12563 e1 e12562 e1 e12631 (h27390 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e12562 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h27533 (s : Reads G) : Core.Check G.1 G.2 e15398 e12630 :=
  baseFull (.check_app e15391 e12680 e12631 e4973 e12630 e4973 e12630 (h27531 s) (.inl rfl) (h21036 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12680] rfl e12630 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h27534 (s : Reads G) : Core.Check G.1 G.2 e12632 e12629 :=
  baseFull (.check_fvar 3 e12629 ⟨by decide, by decide⟩)

private theorem h27535 (s : Reads G) : Core.Check G.1 G.2 e15399 e9 :=
  baseFull (.check_app e15398 e12632 e12630 e12629 e9 e12629 e9 (h27533 s) (.inl rfl) (h27534 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12632] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h27536 (s : Reads G) : Core.Check G.1 G.2 e15397 e9 :=
  baseFull (.check_pi e4973 e15396 e15399 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e12680] rfl e15396 0 (by decide)) (h61 s) (.inl rfl) (h27535 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h27537 (s : Reads G) : Core.Check G.1 G.2 e15395 e12630 :=
  baseFull (.check_lam e12629 e15394 e15397 e9 e9 e9 3 Level.zero (by decide) (by exact plugCorrect [e12632] rfl e15394 0 (by decide)) (h20644 s) (.inl rfl) (h27536 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h27541 (s : Reads G) : Core.Check G.1 G.2 e15346 e12700 :=
  baseFull (.check_lam e1 e15345 e15395 e12630 e12699 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5965] rfl e15345 0 (by decide)) (h1 s) (.inl rfl) (h27537 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h27570 (s : Reads G) : Core.Check G.1 G.2 e15347 e15407 :=
  baseFull (.check_app e15277 e15346 e15390 e12685 e15389 e12700 e15407 (h27513 s) (.inl rfl) (h27541 s) (fun _ => h20866 s) (by exact plugCorrect [e15346] rfl e15389 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h27577 (s : Reads G) : Core.Check G.1 G.2 e15348 e15411 :=
  baseFull (.check_app e15347 e5965 e15407 e1 e15406 e1 e15411 (h27570 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e15406 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h27578 (s : Reads G) : Core.Check G.1 G.2 e15334 e12629 :=
  baseFull (.check_fvar 4 e12629 ⟨by decide, by decide⟩)

private theorem h27583 (s : Reads G) : Core.Check G.1 G.2 e15349 e15413 :=
  baseFull (.check_app e15348 e15334 e15411 e12701 e15410 e12629 e15413 (h27577 s) (.inl rfl) (h27578 s) (fun _ => h20864 s) (by exact plugCorrect [e15334] rfl e15410 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h27617 (s : Reads G) : Core.Check G.1 G.2 e15350 e12685 :=
  baseFull (.check_app e12564 e15346 e12686 e12685 e12685 e12700 e12685 (h20809 s) (.inl rfl) (h27541 s) (fun _ => h20866 s) (by exact plugCorrect [e15346] rfl e12685 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h27618 (s : Reads G) : Core.Check G.1 G.2 e15414 e12702 :=
  baseFull (.check_app e15350 e5965 e12685 e1 e12684 e1 e12702 (h27617 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e12684 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h27619 (s : Reads G) : Core.Check G.1 G.2 e15425 e9 :=
  baseFull (.check_app e15414 e12632 e12702 e12701 e9 e12629 e9 (h27618 s) (.inl rfl) (h27534 s) (fun _ => h20864 s) (by exact plugCorrect [e12632] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h27641 (s : Reads G) : Core.Check G.1 G.2 e2724 e2315 :=
  baseFull (.check_const 982 0 0 [] e2315 e2315 rfl s.c120 (by lv) ⟨by decide, by decide⟩)

private theorem h27642 (s : Reads G) : Core.Check G.1 G.2 e15233 e12558 :=
  baseFull (.check_app e2724 e4964 e2315 e1 e2314 e1 e12558 (h27641 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e2314 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h27643 (s : Reads G) : Core.Check G.1 G.2 e15290 e12628 :=
  baseFull (.check_app e15233 e4972 e12558 e1 e12557 e1 e12628 (h27642 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e12557 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h27758 (s : Reads G) : Core.Check G.1 G.2 e15353 e15466 :=
  baseFull (.check_app e15290 e15276 e12628 e12563 e12627 e12563 e15466 (h27643 s) (.inl rfl) (h27390 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15276] rfl e12627 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h27772 (s : Reads G) : Core.Check G.1 G.2 e15470 e15471 :=
  baseFull (.check_lam e15425 e6610 e6610 e9 e9 e9 4 Level.zero (by decide) (by exact plugCorrect [e15432] rfl e6610 0 (by decide)) (h27619 s) (.inl rfl) (h4528 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h27778 (s : Reads G) : Core.Check G.1 G.2 e15468 e15473 :=
  baseFull (.check_lam e12629 e15467 e15470 e15471 e15472 e9 3 Level.zero (by decide) (by exact plugCorrect [e12632] rfl e15467 0 (by decide)) (h20644 s) (.inl rfl) (h27772 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h27780 (s : Reads G) : Core.Check G.1 G.2 e15469 e15474 :=
  baseFull (.check_lam e4973 e15468 e15468 e15473 e15473 e9 3 Level.zero (by decide) (by exact plugCorrect [e10732] rfl e15468 0 (by decide)) (h61 s) (.inl rfl) (h27778 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h27789 (s : Reads G) : Core.Check G.1 G.2 e15359 e15445 :=
  baseFull (.check_lam e1 e15358 e15469 e15474 e15444 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5965] rfl e15358 0 (by decide)) (h1 s) (.inl rfl) (h27780 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h27840 (s : Reads G) : Core.Check G.1 G.2 e15360 e15498 :=
  baseFull (.check_app e15353 e15359 e15466 e15445 e15465 e15445 e15498 (h27758 s) (.inl rfl) (h27789 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15359] rfl e15465 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h27856 (s : Reads G) : Core.Check G.1 G.2 e15416 e15507 :=
  baseFull (.check_app e15360 e5965 e15498 e1 e15497 e1 e15507 (h27840 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e15497 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h27869 (s : Reads G) : Core.Check G.1 G.2 e15437 e15514 :=
  baseFull (.check_app e15416 e12694 e15507 e4973 e15506 e4973 e15514 (h27856 s) (.inl rfl) (h20834 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12694] rfl e15506 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h27880 (s : Reads G) : Core.Check G.1 G.2 e15438 e15519 :=
  baseFull (.check_app e15437 e12632 e15514 e12629 e15513 e12629 e15519 (h27869 s) (.inl rfl) (h27534 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12632] rfl e15513 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h27881 (s : Reads G) : Core.Check G.1 G.2 e15432 e15425 :=
  baseFull (.check_fvar 4 e15425 ⟨by decide, by decide⟩)

private theorem h27889 (s : Reads G) : Core.Check G.1 G.2 e15439 e15522 :=
  baseFull (.check_app e15438 e15432 e15519 e15425 e15518 e15425 e15522 (h27880 s) (.inl rfl) (h27881 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15432] rfl e15518 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h27891 (s : Reads G) : Core.Check G.1 G.2 e15303 e15523 :=
  baseFull (.check_lam e4973 e5 e4981 e4973 e4973 e9 2 Level.zero (by decide) (by exact plugCorrect [e4981] rfl e5 0 (by decide)) (h61 s) (.inl rfl) (h356 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h27905 (s : Reads G) : Core.Red G.1 G.2 e15475 e15531 :=
  baseFull (.red_beta e1 e15358 e4972 e15531 (by exact plugCorrect [e4972] rfl e15358 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h27906 (s : Reads G) : Core.Red G.1 G.2 e15524 e15532 :=
  baseFull (.red_app e15475 e15531 e4981 (h27905 s) ⟨by decide, by decide⟩)

private theorem h27908 (s : Reads G) : Core.Red G.1 G.2 e15532 e15530 :=
  baseFull (.red_beta e4973 e15530 e4981 e15530 (by exact plugCorrect [e4981] rfl e15530 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h27909 (s : Reads G) : Core.Red G.1 G.2 e15524 e15530 :=
  baseFull (.red_trans e15524 e15532 e15530 (h27906 s) (h27908 s) ⟨by decide, by decide⟩)

private theorem h27910 (s : Reads G) : Core.Red G.1 G.2 e15525 e15533 :=
  baseFull (.red_app e15524 e15530 e12584 (h27909 s) ⟨by decide, by decide⟩)

private theorem h27915 (s : Reads G) : Core.Red G.1 G.2 e15533 e15535 :=
  baseFull (.red_beta e12774 e15529 e12584 e15535 (by exact plugCorrect [e12584] rfl e15529 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h27916 (s : Reads G) : Core.Red G.1 G.2 e15525 e15535 :=
  baseFull (.red_trans e15525 e15533 e15535 (h27910 s) (h27915 s) ⟨by decide, by decide⟩)

private theorem h27917 (s : Reads G) : Core.Red G.1 G.2 e15526 e15536 :=
  baseFull (.red_app e15525 e15535 e15446 (h27916 s) ⟨by decide, by decide⟩)

private theorem h27919 (s : Reads G) : Core.Red G.1 G.2 e15536 e4973 :=
  baseFull (.red_beta e15534 e4973 e15446 e4973 (by exact plugCorrect [e15446] rfl e4973 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h27920 (s : Reads G) : Core.Red G.1 G.2 e15526 e4973 :=
  baseFull (.red_trans e15526 e15536 e4973 (h27917 s) (h27919 s) ⟨by decide, by decide⟩)

private theorem h27924 (s : Reads G) : Core.DefEq G.1 G.2 e15526 e4973 true :=
  baseFull (.defeq_red e15526 e4973 e4973 true true false (h27920 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 74 [Level.zero] [e1,e32,e4964,e4972]) s.elim2 s.plain2) ⟨by decide, by decide,.inr rfl⟩)

private theorem h27925 (s : Reads G) : Core.DefEq G.1 G.2 e4973 e15526 true :=
  baseFull (.defeq_symm e4973 e15526 true true (h27924 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h27926 (s : Reads G) : Core.DefEq G.1 G.2 e15523 e15479 true :=
  baseFull (.defeq_pi e4973 e4973 e4973 e15478 e4973 e15526 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4981] rfl e4973 0 (by decide)) (by exact plugCorrect [e4981] rfl e15478 0 (by decide)) (fun _ => h27925 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h27928 (s : Reads G) : Core.Check G.1 G.2 e15440 e15521 :=
  baseFull (.check_app e15439 e15303 e15522 e15479 e15521 e15523 e15521 (h27889 s) (.inl rfl) (h27891 s) (fun _ => h27926 s) (by exact plugCorrect [e15303] rfl e15521 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h27956 (s : Reads G) : Core.Check G.1 G.2 e12707 e9 :=
  baseFull (.check_app e12593 e6751 e28 e1 e9 e1 e9 (h21130 s) (.inl rfl) (h4636 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6751] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h27969 (s : Reads G) : Core.Check G.1 G.2 e15543 e12708 :=
  baseFull (.check_app e15350 e6751 e12685 e1 e12684 e1 e12708 (h27617 s) (.inl rfl) (h4636 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6751] rfl e12684 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h27970 (s : Reads G) : Core.Check G.1 G.2 e15553 e12707 :=
  baseFull (.check_fvar 4 e12707 ⟨by decide, by decide⟩)

private theorem h27972 (s : Reads G) : Core.Check G.1 G.2 e15554 e9 :=
  baseFull (.check_app e15543 e15553 e12708 e12707 e9 e12707 e9 (h27969 s) (.inl rfl) (h27970 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15553] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h27978 (s : Reads G) : Core.Check G.1 G.2 e15545 e12698 :=
  baseFull (.check_app e15276 e6751 e12563 e1 e12562 e1 e12698 (h27390 s) (.inl rfl) (h4636 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6751] rfl e12562 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h27979 (s : Reads G) : Core.Check G.1 G.2 e15560 e12697 :=
  baseFull (.check_app e15545 e12694 e12698 e4973 e12697 e4973 e12697 (h27978 s) (.inl rfl) (h20834 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12694] rfl e12697 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h27980 (s : Reads G) : Core.DefEq G.1 G.2 e12707 e12674 true :=
  baseFull (.defeq_symm e12707 e12674 true true (h20880 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h27981 (s : Reads G) : Core.Check G.1 G.2 e15561 e9 :=
  baseFull (.check_app e15560 e15553 e12697 e12674 e9 e12707 e9 (h27979 s) (.inl rfl) (h27970 s) (fun _ => h27980 s) (by exact plugCorrect [e15553] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h27982 (s : Reads G) : Core.Check G.1 G.2 e15556 e9 :=
  baseFull (.check_pi e4973 e15555 e15561 e9 e9 5 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e12694] rfl e15555 0 (by decide)) (h61 s) (.inl rfl) (h27981 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h27989 (s : Reads G) : Core.Check G.1 G.2 e15562 e15556 :=
  baseFull (.check_fvar 5 e15556 ⟨by decide, by decide⟩)

private theorem h27994 (s : Reads G) : Core.Check G.1 G.2 e15563 e15566 :=
  baseFull (.check_app e15562 e4981 e15556 e4973 e15555 e4973 e15566 (h27989 s) (.inl rfl) (h356 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4981] rfl e15555 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h27997 (s : Reads G) : Core.Red G.1 G.2 e15545 e15568 :=
  baseFull (.red_beta e1 e15275 e6751 e15568 (by exact plugCorrect [e6751] rfl e15275 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h27998 (s : Reads G) : Core.Red G.1 G.2 e15565 e15569 :=
  baseFull (.red_app e15545 e15568 e4981 (h27997 s) ⟨by decide, by decide⟩)

private theorem h28000 (s : Reads G) : Core.Red G.1 G.2 e15569 e15567 :=
  baseFull (.red_beta e4973 e15567 e4981 e15567 (by exact plugCorrect [e4981] rfl e15567 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28001 (s : Reads G) : Core.Red G.1 G.2 e15565 e15567 :=
  baseFull (.red_trans e15565 e15569 e15567 (h27998 s) (h28000 s) ⟨by decide, by decide⟩)

private theorem h28002 (s : Reads G) : Core.Red G.1 G.2 e15566 e15570 :=
  baseFull (.red_app e15565 e15567 e15553 (h28001 s) ⟨by decide, by decide⟩)

private theorem h28004 (s : Reads G) : Core.Red G.1 G.2 e15570 e6752 :=
  baseFull (.red_beta e12674 e6752 e15553 e6752 (by exact plugCorrect [e15553] rfl e6752 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28005 (s : Reads G) : Core.Red G.1 G.2 e15566 e6752 :=
  baseFull (.red_trans e15566 e15570 e6752 (h28002 s) (h28004 s) ⟨by decide, by decide⟩)

private theorem h28006 (s : Reads G) : Core.DefEq G.1 G.2 e15566 e6769 true :=
  baseFull (.defeq_red e15566 e6752 e6769 true true true (h28005 s) (fun _ => h4666 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h28008 (s : Reads G) : Core.Check G.1 G.2 e15564 e6835 :=
  baseFull (.check_app e6796 e15563 e6836 e6769 e6835 e15566 e6835 (h4822 s) (.inl rfl) (h27994 s) (fun _ => h28006 s) (by exact plugCorrect [e15563] rfl e6835 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28010 (s : Reads G) : Core.Check G.1 G.2 e15557 e15571 :=
  baseFull (.check_lam e15556 e15549 e15564 e6835 e6835 e9 5 Level.zero (by decide) (by exact plugCorrect [e15562] rfl e15549 0 (by decide)) (h27982 s) (.inl rfl) (h28008 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h28012 (s : Reads G) : Core.Check G.1 G.2 e15558 e15572 :=
  baseFull (.check_lam e15554 e15557 e15557 e15571 e15571 e9 5 Level.zero (by decide) (by exact plugCorrect [e15559] rfl e15557 0 (by decide)) (h27972 s) (.inl rfl) (h28010 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h28024 (s : Reads G) : Core.Check G.1 G.2 e15552 e15575 :=
  baseFull (.check_lam e12707 e15551 e15558 e15572 e15574 e9 4 Level.zero (by decide) (by exact plugCorrect [e15553] rfl e15551 0 (by decide)) (h27956 s) (.inl rfl) (h28012 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h28046 (s : Reads G) : Core.Check G.1 G.2 e15542 e15580 :=
  baseFull (.check_lam e1 e15541 e15552 e15575 e15579 e0 3 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6751] rfl e15541 0 (by decide)) (h1 s) (.inl rfl) (h28024 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h28048 (s : Reads G) : Core.Check G.1 G.2 e15374 e15581 :=
  baseFull (.check_lam e4973 e15373 e15542 e15580 e15580 e9 2 Level.zero (by decide) (by exact plugCorrect [e4981] rfl e15373 0 (by decide)) (h61 s) (.inl rfl) (h28046 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h28128 (s : Reads G) : Core.Red G.1 G.2 e15589 e15622 :=
  baseFull (.red_beta e1 e15358 e6794 e15622 (by exact plugCorrect [e6794] rfl e15358 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28129 (s : Reads G) : Core.Red G.1 G.2 e15590 e15623 :=
  baseFull (.red_app e15589 e15622 e4981 (h28128 s) ⟨by decide, by decide⟩)

private theorem h28131 (s : Reads G) : Core.Red G.1 G.2 e15623 e15621 :=
  baseFull (.red_beta e4973 e15621 e4981 e15621 (by exact plugCorrect [e4981] rfl e15621 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28132 (s : Reads G) : Core.Red G.1 G.2 e15590 e15621 :=
  baseFull (.red_trans e15590 e15623 e15621 (h28129 s) (h28131 s) ⟨by decide, by decide⟩)

private theorem h28133 (s : Reads G) : Core.Red G.1 G.2 e15603 e15624 :=
  baseFull (.red_app e15590 e15621 e15602 (h28132 s) ⟨by decide, by decide⟩)

private theorem h28140 (s : Reads G) : Core.Red G.1 G.2 e15624 e15626 :=
  baseFull (.red_beta e15617 e15620 e15602 e15626 (by exact plugCorrect [e15602] rfl e15620 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28141 (s : Reads G) : Core.Red G.1 G.2 e15603 e15626 :=
  baseFull (.red_trans e15603 e15624 e15626 (h28133 s) (h28140 s) ⟨by decide, by decide⟩)

private theorem h28142 (s : Reads G) : Core.Red G.1 G.2 e15616 e15627 :=
  baseFull (.red_app e15603 e15626 e15615 (h28141 s) ⟨by decide, by decide⟩)

private theorem h28144 (s : Reads G) : Core.Red G.1 G.2 e15627 e6827 :=
  baseFull (.red_beta e15625 e6827 e15615 e6827 (by exact plugCorrect [e15615] rfl e6827 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28145 (s : Reads G) : Core.Red G.1 G.2 e15616 e6827 :=
  baseFull (.red_trans e15616 e15627 e6827 (h28142 s) (h28144 s) ⟨by decide, by decide⟩)

private theorem h28146 (s : Reads G) : Core.DefEq G.1 G.2 e15616 e6835 true :=
  baseFull (.defeq_red e15616 e6827 e6835 true true true (h28145 s) (fun _ => h4832 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h28147 (s : Reads G) : Core.DefEq G.1 G.2 e6835 e15616 true :=
  baseFull (.defeq_symm e6835 e15616 true true (h28146 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h28148 (s : Reads G) : Core.DefEq G.1 G.2 e15571 e15613 true :=
  baseFull (.defeq_pi e15556 e15556 e6835 e15612 e6835 e15616 6 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e15614] rfl e6835 0 (by decide)) (by exact plugCorrect [e15614] rfl e15612 0 (by decide)) (fun _ => h28147 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h28149 (s : Reads G) : Core.DefEq G.1 G.2 e15572 e15609 true :=
  baseFull (.defeq_pi e15554 e15554 e15571 e15608 e15571 e15613 5 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e15559] rfl e15571 0 (by decide)) (by exact plugCorrect [e15559] rfl e15608 0 (by decide)) (fun _ => h28148 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h28150 (s : Reads G) : Core.DefEq G.1 G.2 e15575 e15601 true :=
  baseFull (.defeq_pi e12707 e12707 e15574 e15600 e15572 e15609 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e15553] rfl e15574 0 (by decide)) (by exact plugCorrect [e15553] rfl e15600 0 (by decide)) (fun _ => h28149 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h28151 (s : Reads G) : Core.DefEq G.1 G.2 e15580 e15588 true :=
  baseFull (.defeq_pi e1 e1 e15579 e15587 e15575 e15601 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6751] rfl e15579 0 (by decide)) (by exact plugCorrect [e6751] rfl e15587 0 (by decide)) (fun _ => h28150 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h28152 (s : Reads G) : Core.DefEq G.1 G.2 e15581 e15488 true :=
  baseFull (.defeq_pi e4973 e4973 e15580 e15487 e15580 e15588 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4981] rfl e15580 0 (by decide)) (by exact plugCorrect [e4981] rfl e15487 0 (by decide)) (fun _ => h28151 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h28154 (s : Reads G) : Core.Check G.1 G.2 e15441 e15520 :=
  baseFull (.check_app e15440 e15374 e15521 e15488 e15520 e15581 e15520 (h27928 s) (.inl rfl) (h28048 s) (fun _ => h28152 s) (by exact plugCorrect [e15374] rfl e15520 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28162 (s : Reads G) : Core.Check G.1 G.2 e15436 e15631 :=
  baseFull (.check_lam e4973 e15435 e15441 e15520 e15630 e9 5 Level.zero (by decide) (by exact plugCorrect [e12694] rfl e15435 0 (by decide)) (h61 s) (.inl rfl) (h28154 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h28168 (s : Reads G) : Core.Check G.1 G.2 e15431 e15634 :=
  baseFull (.check_lam e15425 e15430 e15436 e15631 e15633 e9 4 Level.zero (by decide) (by exact plugCorrect [e15432] rfl e15430 0 (by decide)) (h27619 s) (.inl rfl) (h28162 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h28177 (s : Reads G) : Core.Check G.1 G.2 e15424 e15639 :=
  baseFull (.check_lam e12629 e15423 e15431 e15634 e15638 e9 3 Level.zero (by decide) (by exact plugCorrect [e12632] rfl e15423 0 (by decide)) (h20644 s) (.inl rfl) (h28168 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h28193 (s : Reads G) : Core.Check G.1 G.2 e15379 e15647 :=
  baseFull (.check_lam e1 e15378 e15424 e15639 e15646 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5965] rfl e15378 0 (by decide)) (h1 s) (.inl rfl) (h28177 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h28216 (s : Reads G) : Core.Red G.1 G.2 e15408 e15395 :=
  baseFull (.red_beta e1 e15345 e5965 e15395 (by exact plugCorrect [e5965] rfl e15345 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28217 (s : Reads G) : Core.Red G.1 G.2 e15650 e15652 :=
  baseFull (.red_app e15408 e15395 e12632 (h28216 s) ⟨by decide, by decide⟩)

private theorem h28218 (s : Reads G) : Core.Red G.1 G.2 e15652 e15397 :=
  baseFull (.red_beta e12629 e15394 e12632 e15397 (by exact plugCorrect [e12632] rfl e15394 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28219 (s : Reads G) : Core.Red G.1 G.2 e15650 e15397 :=
  baseFull (.red_trans e15650 e15652 e15397 (h28217 s) (h28218 s) ⟨by decide, by decide⟩)

private theorem h28227 (s : Reads G) : Core.Red G.1 G.2 e15391 e15340 :=
  baseFull (.red_beta e1 e15275 e5965 e15340 (by exact plugCorrect [e5965] rfl e15275 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28228 (s : Reads G) : Core.Red G.1 G.2 e15653 e15655 :=
  baseFull (.red_app e15391 e15340 e12694 (h28227 s) ⟨by decide, by decide⟩)

private theorem h28230 (s : Reads G) : Core.Red G.1 G.2 e15655 e15339 :=
  baseFull (.red_beta e4973 e15339 e12694 e15339 (by exact plugCorrect [e12694] rfl e15339 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28231 (s : Reads G) : Core.Red G.1 G.2 e15653 e15339 :=
  baseFull (.red_trans e15653 e15655 e15339 (h28228 s) (h28230 s) ⟨by decide, by decide⟩)

private theorem h28232 (s : Reads G) : Core.Red G.1 G.2 e15654 e15656 :=
  baseFull (.red_app e15653 e15339 e12632 (h28231 s) ⟨by decide, by decide⟩)

private theorem h28233 (s : Reads G) : Core.Red G.1 G.2 e15656 e6610 :=
  baseFull (.red_beta e12629 e6610 e12632 e6610 (by exact plugCorrect [e12632] rfl e6610 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28234 (s : Reads G) : Core.Red G.1 G.2 e15654 e6610 :=
  baseFull (.red_trans e15654 e15656 e6610 (h28232 s) (h28233 s) ⟨by decide, by decide⟩)

private theorem h28235 (s : Reads G) : Core.Red G.1 G.2 e15499 e15469 :=
  baseFull (.red_beta e1 e15358 e5965 e15469 (by exact plugCorrect [e5965] rfl e15358 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28236 (s : Reads G) : Core.Red G.1 G.2 e15508 e15657 :=
  baseFull (.red_app e15499 e15469 e12694 (h28235 s) ⟨by decide, by decide⟩)

private theorem h28238 (s : Reads G) : Core.Red G.1 G.2 e15657 e15468 :=
  baseFull (.red_beta e4973 e15468 e12694 e15468 (by exact plugCorrect [e12694] rfl e15468 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28239 (s : Reads G) : Core.Red G.1 G.2 e15508 e15468 :=
  baseFull (.red_trans e15508 e15657 e15468 (h28236 s) (h28238 s) ⟨by decide, by decide⟩)

private theorem h28240 (s : Reads G) : Core.Red G.1 G.2 e15515 e15658 :=
  baseFull (.red_app e15508 e15468 e12632 (h28239 s) ⟨by decide, by decide⟩)

private theorem h28241 (s : Reads G) : Core.Red G.1 G.2 e15658 e15470 :=
  baseFull (.red_beta e12629 e15467 e12632 e15470 (by exact plugCorrect [e12632] rfl e15467 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28242 (s : Reads G) : Core.Red G.1 G.2 e15515 e15470 :=
  baseFull (.red_trans e15515 e15658 e15470 (h28240 s) (h28241 s) ⟨by decide, by decide⟩)

private theorem h28243 (s : Reads G) : Core.Red G.1 G.2 e15520 e15659 :=
  baseFull (.red_app e15515 e15470 e15432 (h28242 s) ⟨by decide, by decide⟩)

private theorem h28244 (s : Reads G) : Core.Red G.1 G.2 e15659 e6610 :=
  baseFull (.red_beta e15425 e6610 e15432 e6610 (by exact plugCorrect [e15432] rfl e6610 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28245 (s : Reads G) : Core.Red G.1 G.2 e15520 e6610 :=
  baseFull (.red_trans e15520 e15659 e6610 (h28243 s) (h28244 s) ⟨by decide, by decide⟩)

private theorem h28248 (s : Reads G) : Core.DefEq G.1 G.2 e15520 e6610 true :=
  baseFull (.defeq_red e15520 e6610 e6610 true true false (h28245 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 74 [Level.zero] [e1,e32,e4964,e5965]) s.elim2 s.plain2) ⟨by decide, by decide,.inr rfl⟩)

private theorem h28249 (s : Reads G) : Core.DefEq G.1 G.2 e6610 e15520 true :=
  baseFull (.defeq_symm e6610 e15520 true true (h28248 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h28250 (s : Reads G) : Core.DefEq G.1 G.2 e15654 e15520 true :=
  baseFull (.defeq_red e15654 e6610 e15520 true true true (h28234 s) (fun _ => h28249 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h28251 (s : Reads G) : Core.DefEq G.1 G.2 e15397 e15631 true :=
  baseFull (.defeq_pi e4973 e4973 e15396 e15630 e15654 e15520 5 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e12694] rfl e15396 0 (by decide)) (by exact plugCorrect [e12694] rfl e15630 0 (by decide)) (fun _ => h28250 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h28252 (s : Reads G) : Core.DefEq G.1 G.2 e15650 e15631 true :=
  baseFull (.defeq_red e15650 e15397 e15631 true true true (h28219 s) (fun _ => h28251 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h28253 (s : Reads G) : Core.DefEq G.1 G.2 e15631 e15650 true :=
  baseFull (.defeq_symm e15631 e15650 true true (h28252 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h28254 (s : Reads G) : Core.DefEq G.1 G.2 e15634 e15651 true :=
  baseFull (.defeq_pi e15425 e15425 e15633 e15650 e15631 e15650 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e15432] rfl e15633 0 (by decide)) (by exact plugCorrect [e15432] rfl e15650 0 (by decide)) (fun _ => h28253 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h28255 (s : Reads G) : Core.DefEq G.1 G.2 e15639 e15649 true :=
  baseFull (.defeq_pi e12629 e12701 e15638 e15648 e15634 e15651 3 true true (fun _ => h20864 s) (by decide) (by decide) (by exact plugCorrect [e12632] rfl e15638 0 (by decide)) (by exact plugCorrect [e12632] rfl e15648 0 (by decide)) (fun _ => h28254 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h28256 (s : Reads G) : Core.DefEq G.1 G.2 e15647 e15404 true :=
  baseFull (.defeq_pi e1 e1 e15646 e15403 e15639 e15649 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e5965] rfl e15646 0 (by decide)) (by exact plugCorrect [e5965] rfl e15403 0 (by decide)) (fun _ => h28255 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h28258 (s : Reads G) : Core.Check G.1 G.2 e15380 e15412 :=
  baseFull (.check_app e15349 e15379 e15413 e15404 e15412 e15647 e15412 (h27583 s) (.inl rfl) (h28193 s) (fun _ => h28256 s) (by exact plugCorrect [e15379] rfl e15412 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28259 (s : Reads G) : Core.Red G.1 G.2 e15412 e15660 :=
  baseFull (.red_app e15408 e15395 e15334 (h28216 s) ⟨by decide, by decide⟩)

private theorem h28264 (s : Reads G) : Core.Red G.1 G.2 e15660 e15662 :=
  baseFull (.red_beta e12629 e15394 e15334 e15662 (by exact plugCorrect [e15334] rfl e15394 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28265 (s : Reads G) : Core.Red G.1 G.2 e15412 e15662 :=
  baseFull (.red_trans e15412 e15660 e15662 (h28259 s) (h28264 s) ⟨by decide, by decide⟩)

private theorem h28270 (s : Reads G) : Core.Check G.1 G.2 e15381 e15664 :=
  baseFull (.check_app e15380 e10732 e15412 e4973 e15661 e4973 e15664 (h28258 s) (.inr (h28265 s)) (h14866 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10732] rfl e15661 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28271 (s : Reads G) : Core.Check G.1 G.2 e15338 e15664 :=
  baseFull (.check_let e12563 e15276 e15337 e15381 e15664 e0 e12563 (Level.succ Level.zero) (by exact plugCorrect [e15276] rfl e15337 0 (by decide)) (h20648 s) (.inl rfl) (h27390 s) (fun h => (h rfl).elim) (h28270 s) ⟨by decide, by decide⟩)

private theorem h28275 (s : Reads G) : Core.Check G.1 G.2 e15333 e15666 :=
  baseFull (.check_lam e12629 e15332 e15338 e15664 e15665 e9 4 Level.zero (by decide) (by exact plugCorrect [e15334] rfl e15332 0 (by decide)) (h20644 s) (.inl rfl) (h28271 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h28283 (s : Reads G) : Core.Check G.1 G.2 e15330 e15670 :=
  baseFull (.check_lam e4973 e15329 e15333 e15666 e15669 e9 3 Level.zero (by decide) (by exact plugCorrect [e10732] rfl e15329 0 (by decide)) (h61 s) (.inl rfl) (h28275 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h28290 (s : Reads G) : Core.Check G.1 G.2 e15323 e15675 :=
  baseFull (.check_lam e1 e15322 e15330 e15670 e15674 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5965] rfl e15322 0 (by decide)) (h1 s) (.inl rfl) (h28283 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h28308 (s : Reads G) : Core.Check G.1 G.2 e15273 e15682 :=
  baseFull (.check_lam e1 e15272 e15323 e15675 e15681 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e15272 0 (by decide)) (h1 s) (.inl rfl) (h28290 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h28326 (s : Reads G) : Core.Check G.1 G.2 e2774 e15690 :=
  baseFull (.check_lam e1 e2773 e15273 e15682 e15689 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e2773 0 (by decide)) (h1 s) (.inl rfl) (h28308 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h28354 (s : Reads G) : Core.Red G.1 G.2 e15663 e15691 :=
  baseFull (.red_app e15391 e15340 e10732 (h28227 s) ⟨by decide, by decide⟩)

private theorem h28355 (s : Reads G) : Core.Red G.1 G.2 e15691 e15339 :=
  baseFull (.red_beta e4973 e15339 e10732 e15339 (by exact plugCorrect [e10732] rfl e15339 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28356 (s : Reads G) : Core.Red G.1 G.2 e15663 e15339 :=
  baseFull (.red_trans e15663 e15691 e15339 (h28354 s) (h28355 s) ⟨by decide, by decide⟩)

private theorem h28357 (s : Reads G) : Core.Red G.1 G.2 e15664 e15692 :=
  baseFull (.red_app e15663 e15339 e15334 (h28356 s) ⟨by decide, by decide⟩)

private theorem h28358 (s : Reads G) : Core.Red G.1 G.2 e15692 e6610 :=
  baseFull (.red_beta e12629 e6610 e15334 e6610 (by exact plugCorrect [e15334] rfl e6610 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28359 (s : Reads G) : Core.Red G.1 G.2 e15664 e6610 :=
  baseFull (.red_trans e15664 e15692 e6610 (h28357 s) (h28358 s) ⟨by decide, by decide⟩)

private theorem h28360 (s : Reads G) : Core.DefEq G.1 G.2 e15664 e6610 true :=
  baseFull (.defeq_red e15664 e6610 e6610 true true false (h28359 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 74 [Level.zero] [e1,e32,e4964,e5965]) s.elim2 s.plain2) ⟨by decide, by decide,.inr rfl⟩)

private theorem h28361 (s : Reads G) : Core.DefEq G.1 G.2 e15666 e15214 true :=
  baseFull (.defeq_pi e12629 e12629 e15665 e6610 e15664 e6610 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e15334] rfl e15665 0 (by decide)) (by exact plugCorrect [e15334] rfl e6610 0 (by decide)) (fun _ => h28360 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h28362 (s : Reads G) : Core.DefEq G.1 G.2 e15670 e15215 true :=
  baseFull (.defeq_pi e4973 e4973 e15669 e15214 e15666 e15214 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e10732] rfl e15669 0 (by decide)) (by exact plugCorrect [e10732] rfl e15214 0 (by decide)) (fun _ => h28361 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h28363 (s : Reads G) : Core.DefEq G.1 G.2 e15675 e15213 true :=
  baseFull (.defeq_pi e1 e1 e15674 e15212 e15670 e15215 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e5965] rfl e15674 0 (by decide)) (by exact plugCorrect [e5965] rfl e15212 0 (by decide)) (fun _ => h28362 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h28364 (s : Reads G) : Core.DefEq G.1 G.2 e15682 e15210 true :=
  baseFull (.defeq_pi e1 e1 e15681 e15209 e15675 e15213 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4972] rfl e15681 0 (by decide)) (by exact plugCorrect [e4972] rfl e15209 0 (by decide)) (fun _ => h28363 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h28365 (s : Reads G) : Core.DefEq G.1 G.2 e15690 e2695 true :=
  baseFull (.defeq_pi e1 e1 e15689 e2694 e15682 e15210 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e15689 0 (by decide)) (by exact plugCorrect [e4964] rfl e2694 0 (by decide)) (fun _ => h28364 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e2695
def declValue : Expr := e2774
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le_trans"),0,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h27181 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h28326 s,.inr (relax (h28365 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 74 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LE") "le")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 65 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le")
  | 959 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le") "below")
  | 962 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le") "brecOn")
  | 67 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le") "step")
  | 982 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "le_trans") "match_1_10")
  | 75 => (ConLeche.Name.str .anonymous "instLENat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .thmDecl cv v => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 981).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 981)) := by decide

end VLean.TermAdmission.NatProofNatLe_trans

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofNatSub_lt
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
private abbrev e257 : Expr := (Expr.pi e256 e256)
private abbrev e2 : Expr := (Expr.sort (Level.succ (Level.param 0)))
private abbrev e527 : Expr := (Expr.const 28 [(Level.param 0)])
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e528 : Expr := (Expr.app e527 e7)
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e529 : Expr := (Expr.app e528 e5)
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e530 : Expr := (Expr.pi e529 e8)
private abbrev e531 : Expr := (Expr.pi e1 e530)
private abbrev e532 : Expr := (Expr.pi e2 e531)
private abbrev e541 : Expr := (Expr.const 28 [Level.zero])
private abbrev e542 : Expr := (Expr.app e541 e1)
private abbrev e543 : Expr := (Expr.app e542 e5)
private abbrev e544 : Expr := (Expr.pi e1 e543)
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e21 : Expr := (Expr.pi e7 e9)
private abbrev e22 : Expr := (Expr.pi e5 e21)
private abbrev e575 : Expr := (Expr.pi e256 e22)
private abbrev e764 : Expr := (Expr.const 155 [])
private abbrev e765 : Expr := (Expr.app e764 e8)
private abbrev e766 : Expr := (Expr.pi e765 e8)
private abbrev e767 : Expr := (Expr.pi e7 e766)
private abbrev e768 : Expr := (Expr.pi e256 e767)
private abbrev e769 : Expr := (Expr.pi e9 e768)
private abbrev e999 : Expr := (Expr.const 170 [(Level.param 0)])
private abbrev e1000 : Expr := (Expr.app e999 e8)
private abbrev e1001 : Expr := (Expr.app e1000 e7)
private abbrev e1002 : Expr := (Expr.app e1001 e5)
private abbrev e45 : Expr := (Expr.bvar 3)
private abbrev e1003 : Expr := (Expr.app e999 e45)
private abbrev e1004 : Expr := (Expr.app e1003 e7)
private abbrev e1005 : Expr := (Expr.app e1004 e8)
private abbrev e1006 : Expr := (Expr.pi e1002 e1005)
private abbrev e1007 : Expr := (Expr.pi e7 e1006)
private abbrev e1008 : Expr := (Expr.pi e5 e1007)
private abbrev e1009 : Expr := (Expr.pi e256 e1008)
private abbrev e355 : Expr := (Expr.sort (Level.param 1))
private abbrev e888 : Expr := (Expr.const 170 [(Level.param 1)])
private abbrev e1375 : Expr := (Expr.app e888 e8)
private abbrev e1376 : Expr := (Expr.app e1375 e7)
private abbrev e1377 : Expr := (Expr.app e1376 e5)
private abbrev e1378 : Expr := (Expr.pi e1377 e256)
private abbrev e1379 : Expr := (Expr.pi e7 e1378)
private abbrev e777 : Expr := (Expr.app e5 e7)
private abbrev e1383 : Expr := (Expr.const 171 [(Level.param 1)])
private abbrev e1838 : Expr := (Expr.app e1383 e8)
private abbrev e1839 : Expr := (Expr.app e1838 e7)
private abbrev e1840 : Expr := (Expr.app e777 e1839)
private abbrev e50 : Expr := (Expr.bvar 4)
private abbrev e889 : Expr := (Expr.app e888 e50)
private abbrev e890 : Expr := (Expr.app e889 e45)
private abbrev e891 : Expr := (Expr.app e890 e5)
private abbrev e360 : Expr := (Expr.app e45 e7)
private abbrev e1841 : Expr := (Expr.app e360 e5)
private abbrev e1842 : Expr := (Expr.pi e891 e1841)
private abbrev e1843 : Expr := (Expr.pi e45 e1842)
private abbrev e1844 : Expr := (Expr.pi e1840 e1843)
private abbrev e1845 : Expr := (Expr.pi e1379 e1844)
private abbrev e1846 : Expr := (Expr.pi e5 e1845)
private abbrev e1847 : Expr := (Expr.pi e355 e1846)
private abbrev e1886 : Expr := (Expr.const 76 [(Level.param 0)])
private abbrev e1887 : Expr := (Expr.app e1886 e5)
private abbrev e10 : Expr := (Expr.pi e8 e9)
private abbrev e11 : Expr := (Expr.pi e7 e10)
private abbrev e1888 : Expr := (Expr.pi e1887 e11)
private abbrev e1889 : Expr := (Expr.pi e2 e1888)
private abbrev e1895 : Expr := (Expr.const 76 [Level.zero])
private abbrev e1896 : Expr := (Expr.app e1895 e1)
private abbrev e255 : Expr := (Expr.sort (Level.succ (Level.param 1)))
private abbrev e259 : Expr := (Expr.const 81 [(Level.succ (Level.succ (Level.param 2)))])
private abbrev e260 : Expr := (Expr.sort (Level.succ (Level.param 2)))
private abbrev e261 : Expr := (Expr.app e259 e260)
private abbrev e2079 : Expr := (Expr.const 107 [(Level.param 0),(Level.param 1),(Level.param 2)])
private abbrev e2109 : Expr := (Expr.app e2079 e8)
private abbrev e2110 : Expr := (Expr.app e2109 e7)
private abbrev e2111 : Expr := (Expr.app e2110 e5)
private abbrev e270 : Expr := (Expr.pi e45 e45)
private abbrev e271 : Expr := (Expr.pi e45 e270)
private abbrev e2112 : Expr := (Expr.pi e2111 e271)
private abbrev e2113 : Expr := (Expr.pi e261 e2112)
private abbrev e2114 : Expr := (Expr.pi e255 e2113)
private abbrev e2115 : Expr := (Expr.pi e2 e2114)
private abbrev e2121 : Expr := (Expr.const 102 [(Level.param 0)])
private abbrev e2138 : Expr := (Expr.app e2121 e5)
private abbrev e2144 : Expr := (Expr.const 107 [(Level.param 0),(Level.param 0),(Level.param 0)])
private abbrev e2145 : Expr := (Expr.app e2144 e7)
private abbrev e2146 : Expr := (Expr.app e2145 e7)
private abbrev e2147 : Expr := (Expr.app e2146 e7)
private abbrev e2148 : Expr := (Expr.pi e2138 e2147)
private abbrev e2149 : Expr := (Expr.pi e2 e2148)
private abbrev e2164 : Expr := (Expr.const 102 [Level.zero])
private abbrev e2165 : Expr := (Expr.app e2164 e1)
private abbrev e1893 : Expr := (Expr.const 79 [Level.zero])
private abbrev e1894 : Expr := (Expr.app e1893 e1)
private abbrev e1908 : Expr := (Expr.const 80 [])
private abbrev e1909 : Expr := (Expr.app e1894 e1908)
private abbrev e537 : Expr := (Expr.const 31 [Level.zero])
private abbrev e538 : Expr := (Expr.app e537 e1)
private abbrev e683 : Expr := (Expr.natLit 0)
private abbrev e684 : Expr := (Expr.app e538 e683)
private abbrev e555 : Expr := (Expr.const 32 [])
private abbrev e685 : Expr := (Expr.app e555 e683)
private abbrev e686 : Expr := (Expr.app e684 e685)
private abbrev e2836 : Expr := (Expr.app e1909 e686)
private abbrev e2843 : Expr := (Expr.app e2836 e7)
private abbrev e2880 : Expr := (Expr.pi e2843 e9)
private abbrev e2881 : Expr := (Expr.pi e2843 e2880)
private abbrev e2882 : Expr := (Expr.pi e1 e2881)
private abbrev e2883 : Expr := (Expr.pi e1 e2882)
private abbrev e2884 : Expr := (Expr.app e2836 e686)
private abbrev e147 : Expr := (Expr.bvar 7)
private abbrev e2885 : Expr := (Expr.app e147 e686)
private abbrev e2886 : Expr := (Expr.app e2885 e8)
private abbrev e2887 : Expr := (Expr.app e2886 e7)
private abbrev e2888 : Expr := (Expr.app e2887 e5)
private abbrev e2889 : Expr := (Expr.pi e2843 e2888)
private abbrev e2890 : Expr := (Expr.pi e2884 e2889)
private abbrev e2891 : Expr := (Expr.pi e1 e2890)
private abbrev e37 : Expr := (Expr.const 2 [])
private abbrev e445 : Expr := (Expr.app e37 e5)
private abbrev e2892 : Expr := (Expr.app e2836 e445)
private abbrev e159 : Expr := (Expr.bvar 8)
private abbrev e38 : Expr := (Expr.app e37 e8)
private abbrev e1371 : Expr := (Expr.app e159 e38)
private abbrev e2893 : Expr := (Expr.app e1371 e686)
private abbrev e2894 : Expr := (Expr.app e2893 e7)
private abbrev e2895 : Expr := (Expr.app e2894 e5)
private abbrev e2896 : Expr := (Expr.pi e2884 e2895)
private abbrev e2897 : Expr := (Expr.pi e2892 e2896)
private abbrev e2898 : Expr := (Expr.pi e1 e2897)
private abbrev e40 : Expr := (Expr.app e37 e7)
private abbrev e2899 : Expr := (Expr.app e2836 e40)
private abbrev e180 : Expr := (Expr.bvar 10)
private abbrev e173 : Expr := (Expr.app e37 e45)
private abbrev e2279 : Expr := (Expr.app e180 e173)
private abbrev e2900 : Expr := (Expr.app e2279 e38)
private abbrev e2901 : Expr := (Expr.app e2900 e7)
private abbrev e2902 : Expr := (Expr.app e2901 e5)
private abbrev e2903 : Expr := (Expr.pi e2899 e2902)
private abbrev e2904 : Expr := (Expr.pi e2899 e2903)
private abbrev e2905 : Expr := (Expr.pi e1 e2904)
private abbrev e2906 : Expr := (Expr.pi e1 e2905)
private abbrev e97 : Expr := (Expr.bvar 6)
private abbrev e2907 : Expr := (Expr.app e147 e97)
private abbrev e69 : Expr := (Expr.bvar 5)
private abbrev e2908 : Expr := (Expr.app e2907 e69)
private abbrev e2909 : Expr := (Expr.app e2908 e50)
private abbrev e2910 : Expr := (Expr.app e2909 e45)
private abbrev e2911 : Expr := (Expr.pi e2906 e2910)
private abbrev e2912 : Expr := (Expr.pi e2898 e2911)
private abbrev e2913 : Expr := (Expr.pi e2891 e2912)
private abbrev e2914 : Expr := (Expr.pi e2843 e2913)
private abbrev e2915 : Expr := (Expr.pi e2843 e2914)
private abbrev e2916 : Expr := (Expr.pi e1 e2915)
private abbrev e2917 : Expr := (Expr.pi e1 e2916)
private abbrev e2918 : Expr := (Expr.pi e2883 e2917)
private abbrev e3358 : Expr := (Expr.app e1909 e5)
private abbrev e3359 : Expr := (Expr.app e3358 e5)
private abbrev e3360 : Expr := (Expr.app e764 e3359)
private abbrev e3361 : Expr := (Expr.pi e1 e3360)
private abbrev e17 : Expr := (Expr.const 74 [Level.zero])
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e32 : Expr := (Expr.const 75 [])
private abbrev e33 : Expr := (Expr.app e18 e32)
private abbrev e34 : Expr := (Expr.app e33 e7)
private abbrev e35 : Expr := (Expr.app e34 e5)
private abbrev e1981 : Expr := (Expr.app e1909 e8)
private abbrev e3365 : Expr := (Expr.app e1981 e40)
private abbrev e3366 : Expr := (Expr.pi e35 e3365)
private abbrev e3367 : Expr := (Expr.pi e1 e3366)
private abbrev e3368 : Expr := (Expr.pi e1 e3367)
private abbrev e3399 : Expr := (Expr.const 110 [Level.zero,Level.zero,Level.zero])
private abbrev e3400 : Expr := (Expr.app e3399 e1)
private abbrev e3401 : Expr := (Expr.app e3400 e1)
private abbrev e3402 : Expr := (Expr.app e3401 e1)
private abbrev e3403 : Expr := (Expr.const 111 [Level.zero])
private abbrev e3404 : Expr := (Expr.app e3403 e1)
private abbrev e3405 : Expr := (Expr.const 106 [])
private abbrev e3406 : Expr := (Expr.app e3404 e3405)
private abbrev e3407 : Expr := (Expr.app e3402 e3406)
private abbrev e3408 : Expr := (Expr.app e3407 e7)
private abbrev e3409 : Expr := (Expr.app e3408 e5)
private abbrev e3410 : Expr := (Expr.app e33 e3409)
private abbrev e3411 : Expr := (Expr.app e3410 e7)
private abbrev e3412 : Expr := (Expr.pi e1 e3411)
private abbrev e3413 : Expr := (Expr.pi e1 e3412)
private abbrev e576 : Expr := (Expr.const 170 [(Level.succ Level.zero)])
private abbrev e839 : Expr := (Expr.app e576 e1)
private abbrev e3442 : Expr := (Expr.app e3407 e40)
private abbrev e3443 : Expr := (Expr.app e3442 e445)
private abbrev e3444 : Expr := (Expr.app e839 e3443)
private abbrev e3445 : Expr := (Expr.app e3444 e3409)
private abbrev e3446 : Expr := (Expr.pi e1 e3445)
private abbrev e3447 : Expr := (Expr.pi e1 e3446)
private abbrev e258 : Expr := (Expr.lam e256 e5)
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e4972 : Expr := (Expr.fvar 1 e1)
private abbrev e4967 : Expr := (Expr.app e37 e4964)
private abbrev e4974 : Expr := (Expr.app e37 e4972)
private abbrev e5303 : Expr := (Expr.sort (Level.succ (Level.succ Level.zero)))
private abbrev e5304 : Expr := (Expr.lam e5303 e5)
private abbrev e5280 : Expr := (Expr.const 81 [(Level.succ (Level.succ Level.zero))])
private abbrev e5305 : Expr := (Expr.app e5304 e0)
private abbrev e5281 : Expr := (Expr.app e5280 e0)
private abbrev e5315 : Expr := (Expr.app e541 e7)
private abbrev e5316 : Expr := (Expr.app e5315 e5)
private abbrev e5317 : Expr := (Expr.pi e5316 e8)
private abbrev e5318 : Expr := (Expr.pi e1 e5317)
private abbrev e5319 : Expr := (Expr.pi e0 e5318)
private abbrev e5320 : Expr := (Expr.pi e543 e1)
private abbrev e5321 : Expr := (Expr.pi e1 e5320)
private abbrev e5950 : Expr := (Expr.pi e0 e22)
private abbrev e5965 : Expr := (Expr.fvar 2 e1)
private abbrev e6030 : Expr := (Expr.app e542 e683)
private abbrev e6031 : Expr := (Expr.pi e6030 e1)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e8013 : Expr := (Expr.app e576 e8)
private abbrev e8014 : Expr := (Expr.app e8013 e7)
private abbrev e8015 : Expr := (Expr.app e8014 e5)
private abbrev e8016 : Expr := (Expr.app e576 e45)
private abbrev e8017 : Expr := (Expr.app e8016 e7)
private abbrev e8018 : Expr := (Expr.app e8017 e8)
private abbrev e8019 : Expr := (Expr.pi e8015 e8018)
private abbrev e8020 : Expr := (Expr.pi e7 e8019)
private abbrev e8021 : Expr := (Expr.pi e5 e8020)
private abbrev e8022 : Expr := (Expr.pi e0 e8021)
private abbrev e1051 : Expr := (Expr.const 964 [(Level.succ Level.zero)])
private abbrev e2974 : Expr := (Expr.app e839 e7)
private abbrev e2975 : Expr := (Expr.app e2974 e5)
private abbrev e8023 : Expr := (Expr.app e2974 e8)
private abbrev e8024 : Expr := (Expr.pi e2975 e8023)
private abbrev e8025 : Expr := (Expr.pi e1 e8024)
private abbrev e8026 : Expr := (Expr.pi e1 e8025)
private abbrev e1052 : Expr := (Expr.app e1051 e1)
private abbrev e10736 : Expr := (Expr.pi e9 e767)
private abbrev e10737 : Expr := (Expr.pi e9 e10736)
private abbrev e1696 : Expr := (Expr.const 978 [Level.zero])
private abbrev e9475 : Expr := (Expr.pi e8015 e9)
private abbrev e9476 : Expr := (Expr.pi e7 e9475)
private abbrev e1249 : Expr := (Expr.const 171 [(Level.succ Level.zero)])
private abbrev e11222 : Expr := (Expr.app e1249 e8)
private abbrev e11223 : Expr := (Expr.app e11222 e7)
private abbrev e11224 : Expr := (Expr.app e777 e11223)
private abbrev e7717 : Expr := (Expr.app e576 e50)
private abbrev e7718 : Expr := (Expr.app e7717 e45)
private abbrev e7719 : Expr := (Expr.app e7718 e5)
private abbrev e11225 : Expr := (Expr.pi e7719 e1841)
private abbrev e11226 : Expr := (Expr.pi e45 e11225)
private abbrev e11227 : Expr := (Expr.pi e11224 e11226)
private abbrev e11228 : Expr := (Expr.pi e9476 e11227)
private abbrev e11229 : Expr := (Expr.pi e5 e11228)
private abbrev e11230 : Expr := (Expr.pi e0 e11229)
private abbrev e1848 : Expr := (Expr.const 172 [Level.zero,(Level.succ Level.zero)])
private abbrev e11438 : Expr := (Expr.app e1895 e5)
private abbrev e11439 : Expr := (Expr.pi e11438 e11)
private abbrev e11440 : Expr := (Expr.pi e0 e11439)
private abbrev e11441 : Expr := (Expr.pi e1896 e29)
private abbrev e15980 : Expr := (Expr.app e2836 e4972)
private abbrev e16006 : Expr := (Expr.fvar 3 e15980)
private abbrev e16117 : Expr := (Expr.app e2836 e4964)
private abbrev e16202 : Expr := (Expr.app e2836 e4974)
private abbrev e18998 : Expr := (Expr.const 107 [Level.zero,Level.zero,Level.zero])
private abbrev e18999 : Expr := (Expr.app e18998 e8)
private abbrev e19000 : Expr := (Expr.app e18999 e7)
private abbrev e19001 : Expr := (Expr.app e19000 e5)
private abbrev e19002 : Expr := (Expr.pi e19001 e271)
private abbrev e19003 : Expr := (Expr.pi e5281 e19002)
private abbrev e19004 : Expr := (Expr.pi e0 e19003)
private abbrev e19005 : Expr := (Expr.pi e0 e19004)
private abbrev e19006 : Expr := (Expr.app e18998 e1)
private abbrev e19007 : Expr := (Expr.app e19006 e7)
private abbrev e19008 : Expr := (Expr.app e19007 e5)
private abbrev e5293 : Expr := (Expr.pi e1 e270)
private abbrev e19009 : Expr := (Expr.pi e19008 e5293)
private abbrev e19010 : Expr := (Expr.pi e5281 e19009)
private abbrev e19011 : Expr := (Expr.pi e0 e19010)
private abbrev e19012 : Expr := (Expr.app e19006 e1)
private abbrev e19013 : Expr := (Expr.app e19012 e5)
private abbrev e5299 : Expr := (Expr.pi e1 e45)
private abbrev e5300 : Expr := (Expr.pi e1 e5299)
private abbrev e19014 : Expr := (Expr.pi e19013 e5300)
private abbrev e19015 : Expr := (Expr.pi e5281 e19014)
private abbrev e19016 : Expr := (Expr.app e19012 e1)
private abbrev e334 : Expr := (Expr.pi e1 e36)
private abbrev e19017 : Expr := (Expr.pi e19016 e334)
private abbrev e19018 : Expr := (Expr.app e2164 e5)
private abbrev e19019 : Expr := (Expr.app e18998 e7)
private abbrev e19020 : Expr := (Expr.app e19019 e7)
private abbrev e19021 : Expr := (Expr.app e19020 e7)
private abbrev e19022 : Expr := (Expr.pi e19018 e19021)
private abbrev e19023 : Expr := (Expr.pi e0 e19022)
private abbrev e19024 : Expr := (Expr.pi e2165 e19016)
private abbrev e18990 : Expr := (Expr.app e3407 e4964)
private abbrev e18995 : Expr := (Expr.app e18990 e4972)
private abbrev e19496 : Expr := (Expr.app e3407 e4967)
private abbrev e19501 : Expr := (Expr.app e19496 e4974)
private abbrev e20166 : Expr := (Expr.app e1909 e18995)
private abbrev e20167 : Expr := (Expr.app e20166 e4964)
private abbrev e20168 : Expr := (Expr.pi e15980 e20167)
private abbrev e16123 : Expr := (Expr.fvar 2 e15980)
private abbrev e20169 : Expr := (Expr.pi e16117 e20168)
private abbrev e16122 : Expr := (Expr.fvar 2 e16117)
private abbrev e20160 : Expr := (Expr.app e18990 e8)
private abbrev e20161 : Expr := (Expr.app e1909 e20160)
private abbrev e20162 : Expr := (Expr.app e20161 e4964)
private abbrev e20163 : Expr := (Expr.pi e2843 e20162)
private abbrev e20164 : Expr := (Expr.pi e16117 e20163)
private abbrev e20165 : Expr := (Expr.pi e1 e20164)
private abbrev e3425 : Expr := (Expr.app e3407 e45)
private abbrev e3486 : Expr := (Expr.app e3425 e8)
private abbrev e3487 : Expr := (Expr.app e1909 e3486)
private abbrev e3488 : Expr := (Expr.app e3487 e45)
private abbrev e3489 : Expr := (Expr.pi e2843 e3488)
private abbrev e3490 : Expr := (Expr.pi e2843 e3489)
private abbrev e3491 : Expr := (Expr.pi e1 e3490)
private abbrev e3492 : Expr := (Expr.pi e1 e3491)
private abbrev e3493 : Expr := (Expr.const 998 [])
private abbrev e16120 : Expr := (Expr.pi e15980 e9)
private abbrev e20201 : Expr := (Expr.lam e15980 e20167)
private abbrev e16121 : Expr := (Expr.pi e16117 e16120)
private abbrev e20202 : Expr := (Expr.lam e16117 e20201)
private abbrev e16118 : Expr := (Expr.pi e16117 e2880)
private abbrev e16119 : Expr := (Expr.pi e1 e16118)
private abbrev e20198 : Expr := (Expr.lam e2843 e20162)
private abbrev e20199 : Expr := (Expr.lam e16117 e20198)
private abbrev e20200 : Expr := (Expr.lam e1 e20199)
private abbrev e3494 : Expr := (Expr.lam e2843 e3488)
private abbrev e3495 : Expr := (Expr.lam e2843 e3494)
private abbrev e3496 : Expr := (Expr.lam e1 e3495)
private abbrev e3497 : Expr := (Expr.lam e1 e3496)
private abbrev e20203 : Expr := (Expr.app e3497 e686)
private abbrev e20204 : Expr := (Expr.app e20203 e8)
private abbrev e20205 : Expr := (Expr.app e20204 e7)
private abbrev e20206 : Expr := (Expr.app e20205 e5)
private abbrev e20207 : Expr := (Expr.pi e2843 e20206)
private abbrev e20208 : Expr := (Expr.pi e2884 e20207)
private abbrev e20209 : Expr := (Expr.pi e1 e20208)
private abbrev e20210 : Expr := (Expr.app e3497 e38)
private abbrev e20211 : Expr := (Expr.app e20210 e686)
private abbrev e20212 : Expr := (Expr.app e20211 e7)
private abbrev e20213 : Expr := (Expr.app e20212 e5)
private abbrev e20214 : Expr := (Expr.pi e2884 e20213)
private abbrev e20215 : Expr := (Expr.pi e2892 e20214)
private abbrev e20216 : Expr := (Expr.pi e1 e20215)
private abbrev e20217 : Expr := (Expr.app e3497 e173)
private abbrev e20218 : Expr := (Expr.app e20217 e38)
private abbrev e20219 : Expr := (Expr.app e20218 e7)
private abbrev e20220 : Expr := (Expr.app e20219 e5)
private abbrev e20221 : Expr := (Expr.pi e2899 e20220)
private abbrev e20222 : Expr := (Expr.pi e2899 e20221)
private abbrev e20223 : Expr := (Expr.pi e1 e20222)
private abbrev e20224 : Expr := (Expr.pi e1 e20223)
private abbrev e20225 : Expr := (Expr.app e3497 e97)
private abbrev e20226 : Expr := (Expr.app e20225 e69)
private abbrev e20227 : Expr := (Expr.app e20226 e50)
private abbrev e20228 : Expr := (Expr.app e20227 e45)
private abbrev e20229 : Expr := (Expr.pi e20224 e20228)
private abbrev e20230 : Expr := (Expr.pi e20216 e20229)
private abbrev e20231 : Expr := (Expr.pi e20209 e20230)
private abbrev e20232 : Expr := (Expr.pi e2843 e20231)
private abbrev e20233 : Expr := (Expr.pi e2843 e20232)
private abbrev e20234 : Expr := (Expr.pi e1 e20233)
private abbrev e20235 : Expr := (Expr.pi e1 e20234)
private abbrev e3498 : Expr := (Expr.app e3493 e3497)
private abbrev e20236 : Expr := (Expr.app e3497 e4964)
private abbrev e20237 : Expr := (Expr.app e20236 e69)
private abbrev e20238 : Expr := (Expr.app e20237 e50)
private abbrev e20239 : Expr := (Expr.app e20238 e45)
private abbrev e20240 : Expr := (Expr.pi e20224 e20239)
private abbrev e20241 : Expr := (Expr.pi e20216 e20240)
private abbrev e20242 : Expr := (Expr.pi e20209 e20241)
private abbrev e20243 : Expr := (Expr.pi e2843 e20242)
private abbrev e20244 : Expr := (Expr.pi e16117 e20243)
private abbrev e20245 : Expr := (Expr.pi e1 e20244)
private abbrev e20170 : Expr := (Expr.app e3498 e4964)
private abbrev e20246 : Expr := (Expr.app e20236 e4972)
private abbrev e20247 : Expr := (Expr.app e20246 e50)
private abbrev e20248 : Expr := (Expr.app e20247 e45)
private abbrev e20249 : Expr := (Expr.pi e20224 e20248)
private abbrev e20250 : Expr := (Expr.pi e20216 e20249)
private abbrev e20251 : Expr := (Expr.pi e20209 e20250)
private abbrev e20252 : Expr := (Expr.pi e15980 e20251)
private abbrev e20253 : Expr := (Expr.pi e16117 e20252)
private abbrev e20180 : Expr := (Expr.app e20170 e4972)
private abbrev e20254 : Expr := (Expr.app e20246 e16122)
private abbrev e20255 : Expr := (Expr.app e20254 e45)
private abbrev e20256 : Expr := (Expr.pi e20224 e20255)
private abbrev e20257 : Expr := (Expr.pi e20216 e20256)
private abbrev e20258 : Expr := (Expr.pi e20209 e20257)
private abbrev e20259 : Expr := (Expr.pi e15980 e20258)
private abbrev e20188 : Expr := (Expr.app e20180 e16122)
private abbrev e20260 : Expr := (Expr.app e20254 e16006)
private abbrev e20261 : Expr := (Expr.pi e20224 e20260)
private abbrev e20262 : Expr := (Expr.pi e20216 e20261)
private abbrev e20263 : Expr := (Expr.pi e20209 e20262)
private abbrev e20194 : Expr := (Expr.app e20188 e16006)
private abbrev e20276 : Expr := (Expr.app e764 e2884)
private abbrev e20277 : Expr := (Expr.pi e20276 e8)
private abbrev e20278 : Expr := (Expr.pi e2884 e20277)
private abbrev e20279 : Expr := (Expr.pi e9 e20278)
private abbrev e3503 : Expr := (Expr.app e1696 e2884)
private abbrev e3504 : Expr := (Expr.app e3407 e686)
private abbrev e20264 : Expr := (Expr.app e3504 e4964)
private abbrev e20265 : Expr := (Expr.app e1909 e20264)
private abbrev e20266 : Expr := (Expr.app e20265 e686)
private abbrev e20280 : Expr := (Expr.pi e20276 e20266)
private abbrev e20281 : Expr := (Expr.pi e2884 e20280)
private abbrev e20267 : Expr := (Expr.app e3503 e20266)
private abbrev e20272 : Expr := (Expr.fvar 1 e2884)
private abbrev e20273 : Expr := (Expr.app e20267 e20272)
private abbrev e3510 : Expr := (Expr.const 984 [])
private abbrev e3511 : Expr := (Expr.app e3510 e686)
private abbrev e20274 : Expr := (Expr.app e20273 e3511)
private abbrev e20282 : Expr := (Expr.pi e16117 e20266)
private abbrev e20275 : Expr := (Expr.lam e16117 e20274)
private abbrev e20283 : Expr := (Expr.pi e2884 e20282)
private abbrev e20268 : Expr := (Expr.app e20267 e7)
private abbrev e20269 : Expr := (Expr.app e20268 e3511)
private abbrev e20270 : Expr := (Expr.lam e16117 e20269)
private abbrev e20271 : Expr := (Expr.lam e2884 e20270)
private abbrev e3505 : Expr := (Expr.app e3504 e8)
private abbrev e3506 : Expr := (Expr.app e1909 e3505)
private abbrev e3507 : Expr := (Expr.app e3506 e686)
private abbrev e20284 : Expr := (Expr.pi e2843 e3507)
private abbrev e20285 : Expr := (Expr.pi e2884 e20284)
private abbrev e20286 : Expr := (Expr.pi e1 e20285)
private abbrev e3508 : Expr := (Expr.app e3503 e3507)
private abbrev e3509 : Expr := (Expr.app e3508 e7)
private abbrev e3512 : Expr := (Expr.app e3509 e3511)
private abbrev e3513 : Expr := (Expr.lam e2843 e3512)
private abbrev e3514 : Expr := (Expr.lam e2884 e3513)
private abbrev e3515 : Expr := (Expr.lam e1 e3514)
private abbrev e20296 : Expr := (Expr.lam e2843 e3507)
private abbrev e20297 : Expr := (Expr.lam e2884 e20296)
private abbrev e20298 : Expr := (Expr.lam e1 e20297)
private abbrev e20299 : Expr := (Expr.app e20298 e4964)
private abbrev e20287 : Expr := (Expr.app e20203 e4964)
private abbrev e20300 : Expr := (Expr.lam e16117 e20266)
private abbrev e20301 : Expr := (Expr.lam e2884 e20300)
private abbrev e20302 : Expr := (Expr.app e20301 e20272)
private abbrev e20292 : Expr := (Expr.app e20287 e20272)
private abbrev e20303 : Expr := (Expr.app e20300 e16122)
private abbrev e20295 : Expr := (Expr.app e20292 e16122)
private abbrev e20293 : Expr := (Expr.app e20292 e5)
private abbrev e20294 : Expr := (Expr.pi e16117 e20293)
private abbrev e20288 : Expr := (Expr.app e20287 e7)
private abbrev e20289 : Expr := (Expr.app e20288 e5)
private abbrev e20290 : Expr := (Expr.pi e16117 e20289)
private abbrev e20291 : Expr := (Expr.pi e2884 e20290)
private abbrev e20195 : Expr := (Expr.app e20194 e3515)
private abbrev e20304 : Expr := (Expr.app e2836 e4967)
private abbrev e20305 : Expr := (Expr.app e19496 e686)
private abbrev e20306 : Expr := (Expr.app e1909 e20305)
private abbrev e20307 : Expr := (Expr.app e20306 e4967)
private abbrev e20316 : Expr := (Expr.pi e20276 e20307)
private abbrev e20317 : Expr := (Expr.pi e2884 e20316)
private abbrev e20308 : Expr := (Expr.app e3503 e20307)
private abbrev e20314 : Expr := (Expr.app e20308 e20272)
private abbrev e20315 : Expr := (Expr.app e20314 e3511)
private abbrev e20318 : Expr := (Expr.pi e2884 e20307)
private abbrev e20309 : Expr := (Expr.app e20308 e5)
private abbrev e20310 : Expr := (Expr.app e20309 e3511)
private abbrev e20311 : Expr := (Expr.lam e2884 e20310)
private abbrev e20319 : Expr := (Expr.pi e20304 e20318)
private abbrev e20312 : Expr := (Expr.lam e20304 e20311)
private abbrev e20313 : Expr := (Expr.fvar 1 e20304)
private abbrev e3448 : Expr := (Expr.app e3407 e38)
private abbrev e3517 : Expr := (Expr.app e3448 e686)
private abbrev e3518 : Expr := (Expr.app e1909 e3517)
private abbrev e3519 : Expr := (Expr.app e3518 e38)
private abbrev e20320 : Expr := (Expr.pi e2884 e3519)
private abbrev e20321 : Expr := (Expr.pi e2892 e20320)
private abbrev e20322 : Expr := (Expr.pi e1 e20321)
private abbrev e3520 : Expr := (Expr.app e3503 e3519)
private abbrev e3521 : Expr := (Expr.app e3520 e5)
private abbrev e3522 : Expr := (Expr.app e3521 e3511)
private abbrev e3523 : Expr := (Expr.lam e2884 e3522)
private abbrev e3524 : Expr := (Expr.lam e2892 e3523)
private abbrev e3525 : Expr := (Expr.lam e1 e3524)
private abbrev e20333 : Expr := (Expr.app e19496 e8)
private abbrev e20334 : Expr := (Expr.app e1909 e20333)
private abbrev e20335 : Expr := (Expr.app e20334 e4967)
private abbrev e20336 : Expr := (Expr.lam e2843 e20335)
private abbrev e20337 : Expr := (Expr.lam e20304 e20336)
private abbrev e20338 : Expr := (Expr.lam e1 e20337)
private abbrev e20323 : Expr := (Expr.app e3497 e4967)
private abbrev e20339 : Expr := (Expr.app e20338 e686)
private abbrev e20324 : Expr := (Expr.app e20323 e686)
private abbrev e20340 : Expr := (Expr.lam e2884 e20307)
private abbrev e20341 : Expr := (Expr.lam e20304 e20340)
private abbrev e20342 : Expr := (Expr.app e20341 e20313)
private abbrev e20329 : Expr := (Expr.app e20324 e20313)
private abbrev e16193 : Expr := (Expr.fvar 2 e2884)
private abbrev e20343 : Expr := (Expr.app e20340 e16193)
private abbrev e20332 : Expr := (Expr.app e20329 e16193)
private abbrev e20330 : Expr := (Expr.app e20329 e5)
private abbrev e20331 : Expr := (Expr.pi e2884 e20330)
private abbrev e20325 : Expr := (Expr.app e20324 e7)
private abbrev e20326 : Expr := (Expr.app e20325 e5)
private abbrev e20327 : Expr := (Expr.pi e2884 e20326)
private abbrev e20328 : Expr := (Expr.pi e20304 e20327)
private abbrev e20196 : Expr := (Expr.app e20195 e3525)
private abbrev e20393 : Expr := (Expr.pi e2975 e9)
private abbrev e20394 : Expr := (Expr.pi e1 e20393)
private abbrev e1250 : Expr := (Expr.app e1249 e1)
private abbrev e3009 : Expr := (Expr.app e1250 e7)
private abbrev e20395 : Expr := (Expr.app e777 e3009)
private abbrev e4636 : Expr := (Expr.app e839 e45)
private abbrev e7726 : Expr := (Expr.app e4636 e5)
private abbrev e20396 : Expr := (Expr.pi e7726 e1841)
private abbrev e20397 : Expr := (Expr.pi e1 e20396)
private abbrev e20398 : Expr := (Expr.pi e20395 e20397)
private abbrev e20399 : Expr := (Expr.pi e20394 e20398)
private abbrev e20400 : Expr := (Expr.pi e1 e20399)
private abbrev e3527 : Expr := (Expr.app e1848 e1)
private abbrev e20372 : Expr := (Expr.app e839 e18995)
private abbrev e20373 : Expr := (Expr.app e20372 e5)
private abbrev e20401 : Expr := (Expr.pi e20373 e9)
private abbrev e20402 : Expr := (Expr.pi e1 e20401)
private abbrev e20403 : Expr := (Expr.app e5 e18995)
private abbrev e20404 : Expr := (Expr.app e1250 e18995)
private abbrev e20405 : Expr := (Expr.app e20403 e20404)
private abbrev e20406 : Expr := (Expr.pi e20373 e1841)
private abbrev e20407 : Expr := (Expr.pi e1 e20406)
private abbrev e20408 : Expr := (Expr.pi e20405 e20407)
private abbrev e20409 : Expr := (Expr.pi e20402 e20408)
private abbrev e20371 : Expr := (Expr.app e3527 e18995)
private abbrev e20410 : Expr := (Expr.app e20372 e5965)
private abbrev e20411 : Expr := (Expr.app e1909 e5965)
private abbrev e20412 : Expr := (Expr.app e20411 e4967)
private abbrev e20415 : Expr := (Expr.pi e20410 e9)
private abbrev e20413 : Expr := (Expr.lam e20410 e20412)
private abbrev e20414 : Expr := (Expr.fvar 3 e20410)
private abbrev e1910 : Expr := (Expr.app e1909 e7)
private abbrev e20348 : Expr := (Expr.app e1910 e4967)
private abbrev e20374 : Expr := (Expr.lam e20373 e20348)
private abbrev e20375 : Expr := (Expr.lam e1 e20374)
private abbrev e20416 : Expr := (Expr.app e20375 e18995)
private abbrev e20417 : Expr := (Expr.app e20416 e20404)
private abbrev e20418 : Expr := (Expr.app e20375 e7)
private abbrev e20419 : Expr := (Expr.app e20418 e5)
private abbrev e20420 : Expr := (Expr.pi e20373 e20419)
private abbrev e20421 : Expr := (Expr.pi e1 e20420)
private abbrev e20422 : Expr := (Expr.pi e20417 e20421)
private abbrev e20376 : Expr := (Expr.app e20371 e20375)
private abbrev e20377 : Expr := (Expr.app e20166 e4967)
private abbrev e3538 : Expr := (Expr.const 994 [])
private abbrev e18996 : Expr := (Expr.app e33 e18995)
private abbrev e20423 : Expr := (Expr.app e18996 e5)
private abbrev e20424 : Expr := (Expr.app e20166 e40)
private abbrev e20425 : Expr := (Expr.pi e20423 e20424)
private abbrev e20426 : Expr := (Expr.pi e1 e20425)
private abbrev e20378 : Expr := (Expr.app e3538 e18995)
private abbrev e18997 : Expr := (Expr.app e18996 e4964)
private abbrev e20427 : Expr := (Expr.pi e18997 e20377)
private abbrev e20379 : Expr := (Expr.app e20378 e4964)
private abbrev e3541 : Expr := (Expr.const 995 [])
private abbrev e18991 : Expr := (Expr.app e18990 e5)
private abbrev e18992 : Expr := (Expr.app e33 e18991)
private abbrev e18993 : Expr := (Expr.app e18992 e4964)
private abbrev e18994 : Expr := (Expr.pi e1 e18993)
private abbrev e20355 : Expr := (Expr.app e3541 e4964)
private abbrev e20380 : Expr := (Expr.app e20355 e4972)
private abbrev e20381 : Expr := (Expr.app e20379 e20380)
private abbrev e20382 : Expr := (Expr.letE e20377 e20381 e5)
private abbrev e20428 : Expr := (Expr.app e20372 e18995)
private abbrev e20429 : Expr := (Expr.lam e20428 e20377)
private abbrev e20430 : Expr := (Expr.app e20429 e20404)
private abbrev e20383 : Expr := (Expr.app e20376 e20382)
private abbrev e20431 : Expr := (Expr.app e20372 e19501)
private abbrev e20432 : Expr := (Expr.app e20375 e19501)
private abbrev e20433 : Expr := (Expr.app e20432 e5)
private abbrev e20434 : Expr := (Expr.pi e20431 e20433)
private abbrev e20384 : Expr := (Expr.app e20383 e19501)
private abbrev e19502 : Expr := (Expr.app e839 e19501)
private abbrev e20435 : Expr := (Expr.app e19502 e5)
private abbrev e20436 : Expr := (Expr.app e2974 e19501)
private abbrev e20437 : Expr := (Expr.pi e20435 e20436)
private abbrev e20438 : Expr := (Expr.pi e1 e20437)
private abbrev e20385 : Expr := (Expr.app e1052 e19501)
private abbrev e19503 : Expr := (Expr.app e19502 e18995)
private abbrev e20439 : Expr := (Expr.pi e19503 e20431)
private abbrev e20386 : Expr := (Expr.app e20385 e18995)
private abbrev e3552 : Expr := (Expr.const 997 [])
private abbrev e19497 : Expr := (Expr.app e19496 e445)
private abbrev e19498 : Expr := (Expr.app e839 e19497)
private abbrev e19499 : Expr := (Expr.app e19498 e18991)
private abbrev e19500 : Expr := (Expr.pi e1 e19499)
private abbrev e20364 : Expr := (Expr.app e3552 e4964)
private abbrev e20387 : Expr := (Expr.app e20364 e4972)
private abbrev e20388 : Expr := (Expr.app e20386 e20387)
private abbrev e20440 : Expr := (Expr.app e20432 e20388)
private abbrev e20389 : Expr := (Expr.app e20384 e20388)
private abbrev e20441 : Expr := (Expr.pi e16202 e20440)
private abbrev e20390 : Expr := (Expr.lam e16202 e20389)
private abbrev e16209 : Expr := (Expr.fvar 2 e16202)
private abbrev e20442 : Expr := (Expr.pi e20304 e20441)
private abbrev e20391 : Expr := (Expr.lam e20304 e20390)
private abbrev e20392 : Expr := (Expr.fvar 2 e20304)
private abbrev e20345 : Expr := (Expr.app e18990 e45)
private abbrev e20346 : Expr := (Expr.app e839 e20345)
private abbrev e20347 : Expr := (Expr.app e20346 e5)
private abbrev e20349 : Expr := (Expr.lam e20347 e20348)
private abbrev e20350 : Expr := (Expr.lam e1 e20349)
private abbrev e20360 : Expr := (Expr.app e19496 e38)
private abbrev e20443 : Expr := (Expr.app e20350 e20360)
private abbrev e20362 : Expr := (Expr.app e1052 e20360)
private abbrev e20363 : Expr := (Expr.app e20362 e20160)
private abbrev e20365 : Expr := (Expr.app e20364 e8)
private abbrev e20366 : Expr := (Expr.app e20363 e20365)
private abbrev e20444 : Expr := (Expr.app e20443 e20366)
private abbrev e20445 : Expr := (Expr.pi e2899 e20444)
private abbrev e20446 : Expr := (Expr.pi e20304 e20445)
private abbrev e20447 : Expr := (Expr.pi e1 e20446)
private abbrev e20344 : Expr := (Expr.app e3527 e20160)
private abbrev e20351 : Expr := (Expr.app e20344 e20350)
private abbrev e20352 : Expr := (Expr.app e20161 e4967)
private abbrev e20353 : Expr := (Expr.app e3538 e20160)
private abbrev e20354 : Expr := (Expr.app e20353 e4964)
private abbrev e20356 : Expr := (Expr.app e20355 e8)
private abbrev e20357 : Expr := (Expr.app e20354 e20356)
private abbrev e20358 : Expr := (Expr.letE e20352 e20357 e5)
private abbrev e20359 : Expr := (Expr.app e20351 e20358)
private abbrev e20361 : Expr := (Expr.app e20359 e20360)
private abbrev e20367 : Expr := (Expr.app e20361 e20366)
private abbrev e20368 : Expr := (Expr.lam e2899 e20367)
private abbrev e20369 : Expr := (Expr.lam e20304 e20368)
private abbrev e20370 : Expr := (Expr.lam e1 e20369)
private abbrev e3529 : Expr := (Expr.app e3407 e50)
private abbrev e3530 : Expr := (Expr.app e3529 e45)
private abbrev e3531 : Expr := (Expr.app e839 e3530)
private abbrev e3532 : Expr := (Expr.app e3531 e5)
private abbrev e1125 : Expr := (Expr.app e37 e69)
private abbrev e3533 : Expr := (Expr.app e1910 e1125)
private abbrev e3534 : Expr := (Expr.lam e3532 e3533)
private abbrev e3535 : Expr := (Expr.lam e1 e3534)
private abbrev e3547 : Expr := (Expr.app e3407 e173)
private abbrev e3548 : Expr := (Expr.app e3547 e38)
private abbrev e20448 : Expr := (Expr.app e3535 e3548)
private abbrev e3550 : Expr := (Expr.app e1052 e3548)
private abbrev e3551 : Expr := (Expr.app e3550 e3486)
private abbrev e3553 : Expr := (Expr.app e3552 e45)
private abbrev e3554 : Expr := (Expr.app e3553 e8)
private abbrev e3555 : Expr := (Expr.app e3551 e3554)
private abbrev e20449 : Expr := (Expr.app e20448 e3555)
private abbrev e20450 : Expr := (Expr.pi e2899 e20449)
private abbrev e20451 : Expr := (Expr.pi e2899 e20450)
private abbrev e20452 : Expr := (Expr.pi e1 e20451)
private abbrev e20453 : Expr := (Expr.pi e1 e20452)
private abbrev e3528 : Expr := (Expr.app e3527 e3486)
private abbrev e3536 : Expr := (Expr.app e3528 e3535)
private abbrev e3537 : Expr := (Expr.app e3487 e173)
private abbrev e3539 : Expr := (Expr.app e3538 e3486)
private abbrev e3540 : Expr := (Expr.app e3539 e45)
private abbrev e3542 : Expr := (Expr.app e3541 e45)
private abbrev e3543 : Expr := (Expr.app e3542 e8)
private abbrev e3544 : Expr := (Expr.app e3540 e3543)
private abbrev e3545 : Expr := (Expr.letE e3537 e3544 e5)
private abbrev e3546 : Expr := (Expr.app e3536 e3545)
private abbrev e3549 : Expr := (Expr.app e3546 e3548)
private abbrev e3556 : Expr := (Expr.app e3549 e3555)
private abbrev e3557 : Expr := (Expr.lam e2899 e3556)
private abbrev e3558 : Expr := (Expr.lam e2899 e3557)
private abbrev e3559 : Expr := (Expr.lam e1 e3558)
private abbrev e3560 : Expr := (Expr.lam e1 e3559)
private abbrev e20469 : Expr := (Expr.app e1909 e19501)
private abbrev e20470 : Expr := (Expr.app e20469 e4967)
private abbrev e20471 : Expr := (Expr.lam e20431 e20470)
private abbrev e20472 : Expr := (Expr.app e20471 e20388)
private abbrev e20473 : Expr := (Expr.app e20338 e4974)
private abbrev e20460 : Expr := (Expr.app e20323 e4974)
private abbrev e20474 : Expr := (Expr.lam e16202 e20470)
private abbrev e20475 : Expr := (Expr.lam e20304 e20474)
private abbrev e20476 : Expr := (Expr.app e20475 e20392)
private abbrev e20465 : Expr := (Expr.app e20460 e20392)
private abbrev e16232 : Expr := (Expr.fvar 3 e16202)
private abbrev e20477 : Expr := (Expr.app e20474 e16232)
private abbrev e20468 : Expr := (Expr.app e20465 e16232)
private abbrev e20466 : Expr := (Expr.app e20465 e5)
private abbrev e20467 : Expr := (Expr.pi e16202 e20466)
private abbrev e20461 : Expr := (Expr.app e20460 e7)
private abbrev e20462 : Expr := (Expr.app e20461 e5)
private abbrev e20463 : Expr := (Expr.pi e16202 e20462)
private abbrev e20464 : Expr := (Expr.pi e20304 e20463)
private abbrev e20454 : Expr := (Expr.app e20323 e38)
private abbrev e20455 : Expr := (Expr.app e20454 e7)
private abbrev e20456 : Expr := (Expr.app e20455 e5)
private abbrev e20457 : Expr := (Expr.pi e2899 e20456)
private abbrev e20458 : Expr := (Expr.pi e20304 e20457)
private abbrev e20459 : Expr := (Expr.pi e1 e20458)
private abbrev e20197 : Expr := (Expr.app e20196 e3560)
private abbrev e20478 : Expr := (Expr.app e20254 e5)
private abbrev e20479 : Expr := (Expr.pi e15980 e20478)
private abbrev e20189 : Expr := (Expr.app e20188 e5)
private abbrev e20190 : Expr := (Expr.app e20189 e3515)
private abbrev e20191 : Expr := (Expr.app e20190 e3525)
private abbrev e20192 : Expr := (Expr.app e20191 e3560)
private abbrev e20193 : Expr := (Expr.lam e15980 e20192)
private abbrev e20480 : Expr := (Expr.app e20246 e7)
private abbrev e20481 : Expr := (Expr.app e20480 e5)
private abbrev e20482 : Expr := (Expr.pi e15980 e20481)
private abbrev e20483 : Expr := (Expr.pi e16117 e20482)
private abbrev e20181 : Expr := (Expr.app e20180 e7)
private abbrev e20182 : Expr := (Expr.app e20181 e5)
private abbrev e20183 : Expr := (Expr.app e20182 e3515)
private abbrev e20184 : Expr := (Expr.app e20183 e3525)
private abbrev e20185 : Expr := (Expr.app e20184 e3560)
private abbrev e20186 : Expr := (Expr.lam e15980 e20185)
private abbrev e20187 : Expr := (Expr.lam e16117 e20186)
private abbrev e20484 : Expr := (Expr.app e20236 e8)
private abbrev e20485 : Expr := (Expr.app e20484 e7)
private abbrev e20486 : Expr := (Expr.app e20485 e5)
private abbrev e20487 : Expr := (Expr.pi e2843 e20486)
private abbrev e20488 : Expr := (Expr.pi e16117 e20487)
private abbrev e20489 : Expr := (Expr.pi e1 e20488)
private abbrev e20171 : Expr := (Expr.app e20170 e8)
private abbrev e20172 : Expr := (Expr.app e20171 e7)
private abbrev e20173 : Expr := (Expr.app e20172 e5)
private abbrev e20174 : Expr := (Expr.app e20173 e3515)
private abbrev e20175 : Expr := (Expr.app e20174 e3525)
private abbrev e20176 : Expr := (Expr.app e20175 e3560)
private abbrev e20177 : Expr := (Expr.lam e2843 e20176)
private abbrev e20178 : Expr := (Expr.lam e16117 e20177)
private abbrev e20179 : Expr := (Expr.lam e1 e20178)
private abbrev e20490 : Expr := (Expr.app e3497 e45)
private abbrev e20491 : Expr := (Expr.app e20490 e8)
private abbrev e20492 : Expr := (Expr.app e20491 e7)
private abbrev e20493 : Expr := (Expr.app e20492 e5)
private abbrev e20494 : Expr := (Expr.pi e2843 e20493)
private abbrev e20495 : Expr := (Expr.pi e2843 e20494)
private abbrev e20496 : Expr := (Expr.pi e1 e20495)
private abbrev e20497 : Expr := (Expr.pi e1 e20496)
private abbrev e3499 : Expr := (Expr.app e3498 e45)
private abbrev e3500 : Expr := (Expr.app e3499 e8)
private abbrev e3501 : Expr := (Expr.app e3500 e7)
private abbrev e3502 : Expr := (Expr.app e3501 e5)
private abbrev e3516 : Expr := (Expr.app e3502 e3515)
private abbrev e3526 : Expr := (Expr.app e3516 e3525)
private abbrev e3561 : Expr := (Expr.app e3526 e3560)
private abbrev e3562 : Expr := (Expr.lam e2843 e3561)
private abbrev e3563 : Expr := (Expr.lam e2843 e3562)
private abbrev e3564 : Expr := (Expr.lam e1 e3563)
private abbrev e3565 : Expr := (Expr.lam e1 e3564)
private abbrev e20498 : Expr := (Expr.app e20200 e4972)
private abbrev e20499 : Expr := (Expr.app e20202 e16122)
private abbrev e20500 : Expr := (Expr.app e20201 e16006)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c7 : G.1.constType 2 0 e36 0
  c17 : G.1.constType 81 1 e257 0
  c38 : G.1.constType 31 1 e532 0
  c40 : G.1.constType 32 0 e544 0
  c43 : G.1.constType 170 1 e575 0
  c53 : G.1.constType 978 1 e769 0
  c62 : G.1.constType 964 1 e1009 0
  c91 : G.1.constType 172 2 e1847 0
  c96 : G.1.constType 79 1 e1889 0
  c98 : G.1.constType 80 0 e1896 0
  c108 : G.1.constType 110 3 e2115 0
  c113 : G.1.constType 111 1 e2149 0
  c114 : G.1.constType 106 0 e2165 0
  c128 : G.1.constType 998 0 e2918 0
  c139 : G.1.constType 984 0 e3361 0
  c140 : G.1.constType 994 0 e3368 0
  c144 : G.1.constType 995 0 e3413 0
  c145 : G.1.constType 997 0 e3447 0
  v17 : G.1.constValue 81 e258 0
  plain17 : G.1.natOpClass 81 = 0
  elim17 : G.1.eliminator 81 = false
  plain96 : G.1.natOpClass 79 = 0
  elim96 : G.1.eliminator 79 = false
  nat : Core.NatSlots G.1
  natAddr : G.1.natAddress 0 = true

private theorem h1 (s : Reads G) : Core.Check G.1 G.2 e1 e0 :=
  baseFull (.check_const 0 0 0 [] e0 e0 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h56 (s : Reads G) : Core.Check G.1 G.2 e4964 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h59 (s : Reads G) : Core.Check G.1 G.2 e4972 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h64 (s : Reads G) : Core.Check G.1 G.2 e37 e36 :=
  baseFull (.check_const 2 0 0 [] e36 e36 rfl s.c7 (by lv) ⟨by decide, by decide⟩)

private theorem h65 (s : Reads G) : Core.Check G.1 G.2 e4967 e1 :=
  baseFull (.check_app e37 e4964 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h69 (s : Reads G) : Core.Check G.1 G.2 e4974 e1 :=
  baseFull (.check_app e37 e4972 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h924 (s : Reads G) : Core.Red G.1 G.2 e5280 e5304 :=
  baseFull (.red_delta 81 1 0 [(Level.succ (Level.succ Level.zero))] e258 e257 e5304 rfl s.plain17 s.elim17 s.v17 s.c17 (by lv) ⟨by decide, by decide⟩)

private theorem h925 (s : Reads G) : Core.Red G.1 G.2 e5281 e5305 :=
  baseFull (.red_app e5280 e5304 e0 (h924 s) ⟨by decide, by decide⟩)

private theorem h928 (s : Reads G) : Core.Red G.1 G.2 e5305 e0 :=
  baseFull (.red_beta e5303 e5 e0 e0 (by exact plugCorrect [e0] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h931 (s : Reads G) : Core.DefEq G.1 G.2 e5305 e0 true :=
  baseFull (.defeq_red e5305 e0 e0 true true false (h928 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e0 [] (Spine.spine_head e0 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h932 (s : Reads G) : Core.DefEq G.1 G.2 e5281 e0 true :=
  baseFull (.defeq_red e5281 e5305 e0 true true true (h925 s) (fun _ => h931 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h933 (s : Reads G) : Core.DefEq G.1 G.2 e0 e5281 true :=
  baseFull (.defeq_symm e0 e5281 true true (h932 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h977 (s : Reads G) : Core.Check G.1 G.2 e537 e5319 :=
  baseFull (.check_const 31 1 0 [Level.zero] e532 e5319 rfl s.c38 (by lv) ⟨by decide, by decide⟩)

private theorem h984 (s : Reads G) : Core.Check G.1 G.2 e538 e5321 :=
  baseFull (.check_app e537 e1 e5319 e0 e5318 e0 e5321 (h977 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e5318 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h994 (s : Reads G) : Core.Check G.1 G.2 e555 e544 :=
  baseFull (.check_const 32 0 0 [] e544 e544 rfl s.c40 (by lv) ⟨by decide, by decide⟩)

private theorem h2467 (s : Reads G) : Core.Check G.1 G.2 e576 e5950 :=
  baseFull (.check_const 170 1 0 [(Level.succ Level.zero)] e575 e5950 rfl s.c43 (by lv) ⟨by decide, by decide⟩)

private theorem h2540 (s : Reads G) : Core.Check G.1 G.2 e5965 e1 :=
  baseFull (.check_fvar 2 e1 ⟨by decide, by decide⟩)

private theorem h2677 (s : Reads G) : Core.Check G.1 G.2 e683 e1 :=
  baseFull (.check_nat 0 0 0 e0 (by unfold natBounded; decide) s.natAddr s.c1 s.nat ⟨by decide, by decide⟩)

private theorem h2682 (s : Reads G) : Core.Check G.1 G.2 e684 e6031 :=
  baseFull (.check_app e538 e683 e5321 e1 e5320 e1 e6031 (h984 s) (.inl rfl) (h2677 s) (fun h => (h rfl).elim) (by exact plugCorrect [e683] rfl e5320 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2683 (s : Reads G) : Core.Check G.1 G.2 e685 e6030 :=
  baseFull (.check_app e555 e683 e544 e1 e543 e1 e6030 (h994 s) (.inl rfl) (h2677 s) (fun h => (h rfl).elim) (by exact plugCorrect [e683] rfl e543 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2685 (s : Reads G) : Core.Check G.1 G.2 e686 e1 :=
  baseFull (.check_app e684 e685 e6031 e6030 e1 e6030 e1 (h2682 s) (.inl rfl) (h2683 s) (fun h => (h rfl).elim) (by exact plugCorrect [e685] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6534 (s : Reads G) : Core.Check G.1 G.2 e839 e29 :=
  baseFull (.check_app e576 e1 e5950 e0 e22 e0 e29 (h2467 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e22 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7480 (s : Reads G) : Core.Check G.1 G.2 e1051 e8022 :=
  baseFull (.check_const 964 1 0 [(Level.succ Level.zero)] e1009 e8022 rfl s.c62 (by lv) ⟨by decide, by decide⟩)

private theorem h7492 (s : Reads G) : Core.Check G.1 G.2 e1052 e8026 :=
  baseFull (.check_app e1051 e1 e8022 e0 e8021 e0 e8026 (h7480 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e8021 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14845 (s : Reads G) : Core.Check G.1 G.2 e1696 e10737 :=
  baseFull (.check_const 978 1 0 [Level.zero] e769 e10737 rfl s.c53 (by lv) ⟨by decide, by decide⟩)

private theorem h16166 (s : Reads G) : Core.Check G.1 G.2 e1848 e11230 :=
  baseFull (.check_const 172 2 0 [Level.zero,(Level.succ Level.zero)] e1847 e11230 rfl s.c91 (by lv) ⟨by decide, by decide⟩)

private theorem h16696 (s : Reads G) : Core.Check G.1 G.2 e1893 e11440 :=
  baseFull (.check_const 79 1 0 [Level.zero] e1889 e11440 rfl s.c96 (by lv) ⟨by decide, by decide⟩)

private theorem h16700 (s : Reads G) : Core.Check G.1 G.2 e1894 e11441 :=
  baseFull (.check_app e1893 e1 e11440 e0 e11439 e0 e11441 (h16696 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e11439 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16702 (s : Reads G) : Core.Check G.1 G.2 e1908 e1896 :=
  baseFull (.check_const 80 0 0 [] e1896 e1896 rfl s.c98 (by lv) ⟨by decide, by decide⟩)

private theorem h16704 (s : Reads G) : Core.Check G.1 G.2 e1909 e29 :=
  baseFull (.check_app e1894 e1908 e11441 e1896 e29 e1896 e29 (h16700 s) (.inl rfl) (h16702 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1908] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29431 (s : Reads G) : Core.Check G.1 G.2 e2836 e28 :=
  baseFull (.check_app e1909 e686 e29 e1 e28 e1 e28 (h16704 s) (.inl rfl) (h2685 s) (fun h => (h rfl).elim) (by exact plugCorrect [e686] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29432 (s : Reads G) : Core.Check G.1 G.2 e15980 e9 :=
  baseFull (.check_app e2836 e4972 e28 e1 e9 e1 e9 (h29431 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29499 (s : Reads G) : Core.Check G.1 G.2 e16006 e15980 :=
  baseFull (.check_fvar 3 e15980 ⟨by decide, by decide⟩)

private theorem h29867 (s : Reads G) : Core.Check G.1 G.2 e16117 e9 :=
  baseFull (.check_app e2836 e4964 e28 e1 e9 e1 e9 (h29431 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30005 (s : Reads G) : Core.Check G.1 G.2 e2884 e9 :=
  baseFull (.check_app e2836 e686 e28 e1 e9 e1 e9 (h29431 s) (.inl rfl) (h2685 s) (fun h => (h rfl).elim) (by exact plugCorrect [e686] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30045 (s : Reads G) : Core.Check G.1 G.2 e16202 e9 :=
  baseFull (.check_app e2836 e4974 e28 e1 e9 e1 e9 (h29431 s) (.inl rfl) (h69 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4974] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37261 (s : Reads G) : Core.Check G.1 G.2 e3399 e19005 :=
  baseFull (.check_const 110 3 0 [Level.zero,Level.zero,Level.zero] e2115 e19005 rfl s.c108 (by lv) ⟨by decide, by decide⟩)

private theorem h37269 (s : Reads G) : Core.Check G.1 G.2 e3400 e19011 :=
  baseFull (.check_app e3399 e1 e19005 e0 e19004 e0 e19011 (h37261 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e19004 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37275 (s : Reads G) : Core.Check G.1 G.2 e3401 e19015 :=
  baseFull (.check_app e3400 e1 e19011 e0 e19010 e0 e19015 (h37269 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e19010 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37279 (s : Reads G) : Core.Check G.1 G.2 e3402 e19017 :=
  baseFull (.check_app e3401 e1 e19015 e5281 e19014 e0 e19017 (h37275 s) (.inl rfl) (h1 s) (fun _ => h933 s) (by exact plugCorrect [e1] rfl e19014 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37287 (s : Reads G) : Core.Check G.1 G.2 e3403 e19023 :=
  baseFull (.check_const 111 1 0 [Level.zero] e2149 e19023 rfl s.c113 (by lv) ⟨by decide, by decide⟩)

private theorem h37295 (s : Reads G) : Core.Check G.1 G.2 e3404 e19024 :=
  baseFull (.check_app e3403 e1 e19023 e0 e19022 e0 e19024 (h37287 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e19022 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37297 (s : Reads G) : Core.Check G.1 G.2 e3405 e2165 :=
  baseFull (.check_const 106 0 0 [] e2165 e2165 rfl s.c114 (by lv) ⟨by decide, by decide⟩)

private theorem h37299 (s : Reads G) : Core.Check G.1 G.2 e3406 e19016 :=
  baseFull (.check_app e3404 e3405 e19024 e2165 e19016 e2165 e19016 (h37295 s) (.inl rfl) (h37297 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3405] rfl e19016 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37301 (s : Reads G) : Core.Check G.1 G.2 e3407 e334 :=
  baseFull (.check_app e3402 e3406 e19017 e19016 e334 e19016 e334 (h37279 s) (.inl rfl) (h37299 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3406] rfl e334 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37302 (s : Reads G) : Core.Check G.1 G.2 e18990 e36 :=
  baseFull (.check_app e3407 e4964 e334 e1 e36 e1 e36 (h37301 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e36 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37303 (s : Reads G) : Core.Check G.1 G.2 e18995 e1 :=
  baseFull (.check_app e18990 e4972 e36 e1 e1 e1 e1 (h37302 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38441 (s : Reads G) : Core.Check G.1 G.2 e19496 e36 :=
  baseFull (.check_app e3407 e4967 e334 e1 e36 e1 e36 (h37301 s) (.inl rfl) (h65 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4967] rfl e36 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38442 (s : Reads G) : Core.Check G.1 G.2 e19501 e1 :=
  baseFull (.check_app e19496 e4974 e36 e1 e1 e1 e1 (h38441 s) (.inl rfl) (h69 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4974] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40139 (s : Reads G) : Core.Check G.1 G.2 e20166 e28 :=
  baseFull (.check_app e1909 e18995 e29 e1 e28 e1 e28 (h16704 s) (.inl rfl) (h37303 s) (fun h => (h rfl).elim) (by exact plugCorrect [e18995] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40140 (s : Reads G) : Core.Check G.1 G.2 e20167 e9 :=
  baseFull (.check_app e20166 e4964 e28 e1 e9 e1 e9 (h40139 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40141 (s : Reads G) : Core.Check G.1 G.2 e20168 e9 :=
  baseFull (.check_pi e15980 e20167 e20167 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e16123] rfl e20167 0 (by decide)) (h29432 s) (.inl rfl) (h40140 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h40142 (s : Reads G) : Core.Check G.1 G.2 e20169 e9 :=
  baseFull (.check_pi e16117 e20168 e20168 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e16122] rfl e20168 0 (by decide)) (h29867 s) (.inl rfl) (h40141 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h40143 (s : Reads G) : Core.Check G.1 G.2 e20165 e9 :=
  baseFull (.check_pi e1 e20164 e20169 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4972] rfl e20164 0 (by decide)) (h1 s) (.inl rfl) (h40142 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h40144 (s : Reads G) : Core.Check G.1 G.2 e3492 e9 :=
  baseFull (.check_pi e1 e3491 e20165 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4964] rfl e3491 0 (by decide)) (h1 s) (.inl rfl) (h40143 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h40194 (s : Reads G) : Core.Check G.1 G.2 e3493 e2918 :=
  baseFull (.check_const 998 0 0 [] e2918 e2918 rfl s.c128 (by lv) ⟨by decide, by decide⟩)

private theorem h40202 (s : Reads G) : Core.Check G.1 G.2 e20201 e16120 :=
  baseFull (.check_lam e15980 e20167 e20167 e9 e9 e9 2 Level.zero (by decide) (by exact plugCorrect [e16123] rfl e20167 0 (by decide)) (h29432 s) (.inl rfl) (h40140 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h40204 (s : Reads G) : Core.Check G.1 G.2 e20202 e16121 :=
  baseFull (.check_lam e16117 e20201 e20201 e16120 e16120 e9 2 Level.zero (by decide) (by exact plugCorrect [e16122] rfl e20201 0 (by decide)) (h29867 s) (.inl rfl) (h40202 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h40208 (s : Reads G) : Core.Check G.1 G.2 e20200 e16119 :=
  baseFull (.check_lam e1 e20199 e20202 e16121 e16118 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e20199 0 (by decide)) (h1 s) (.inl rfl) (h40204 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h40214 (s : Reads G) : Core.Check G.1 G.2 e3497 e2883 :=
  baseFull (.check_lam e1 e3496 e20200 e16119 e2882 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3496 0 (by decide)) (h1 s) (.inl rfl) (h40208 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h40282 (s : Reads G) : Core.Check G.1 G.2 e3498 e20235 :=
  baseFull (.check_app e3493 e3497 e2918 e2883 e2917 e2883 e20235 (h40194 s) (.inl rfl) (h40214 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3497] rfl e2917 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40298 (s : Reads G) : Core.Check G.1 G.2 e20170 e20245 :=
  baseFull (.check_app e3498 e4964 e20235 e1 e20234 e1 e20245 (h40282 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e20234 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40311 (s : Reads G) : Core.Check G.1 G.2 e20180 e20253 :=
  baseFull (.check_app e20170 e4972 e20245 e1 e20244 e1 e20253 (h40298 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e20244 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40312 (s : Reads G) : Core.Check G.1 G.2 e16122 e16117 :=
  baseFull (.check_fvar 2 e16117 ⟨by decide, by decide⟩)

private theorem h40325 (s : Reads G) : Core.Check G.1 G.2 e20188 e20259 :=
  baseFull (.check_app e20180 e16122 e20253 e16117 e20252 e16117 e20259 (h40311 s) (.inl rfl) (h40312 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16122] rfl e20252 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40335 (s : Reads G) : Core.Check G.1 G.2 e20194 e20263 :=
  baseFull (.check_app e20188 e16006 e20259 e15980 e20258 e15980 e20263 (h40325 s) (.inl rfl) (h29499 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16006] rfl e20258 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40368 (s : Reads G) : Core.Check G.1 G.2 e3503 e20279 :=
  baseFull (.check_app e1696 e2884 e10737 e9 e10736 e9 e20279 (h14845 s) (.inl rfl) (h30005 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2884] rfl e10736 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40370 (s : Reads G) : Core.Check G.1 G.2 e3504 e36 :=
  baseFull (.check_app e3407 e686 e334 e1 e36 e1 e36 (h37301 s) (.inl rfl) (h2685 s) (fun h => (h rfl).elim) (by exact plugCorrect [e686] rfl e36 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40371 (s : Reads G) : Core.Check G.1 G.2 e20264 e1 :=
  baseFull (.check_app e3504 e4964 e36 e1 e1 e1 e1 (h40370 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40373 (s : Reads G) : Core.Check G.1 G.2 e20265 e28 :=
  baseFull (.check_app e1909 e20264 e29 e1 e28 e1 e28 (h16704 s) (.inl rfl) (h40371 s) (fun h => (h rfl).elim) (by exact plugCorrect [e20264] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40374 (s : Reads G) : Core.Check G.1 G.2 e20266 e9 :=
  baseFull (.check_app e20265 e686 e28 e1 e9 e1 e9 (h40373 s) (.inl rfl) (h2685 s) (fun h => (h rfl).elim) (by exact plugCorrect [e686] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40381 (s : Reads G) : Core.Check G.1 G.2 e20267 e20281 :=
  baseFull (.check_app e3503 e20266 e20279 e9 e20278 e9 e20281 (h40368 s) (.inl rfl) (h40374 s) (fun h => (h rfl).elim) (by exact plugCorrect [e20266] rfl e20278 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40382 (s : Reads G) : Core.Check G.1 G.2 e20272 e2884 :=
  baseFull (.check_fvar 1 e2884 ⟨by decide, by decide⟩)

private theorem h40384 (s : Reads G) : Core.Check G.1 G.2 e20273 e20280 :=
  baseFull (.check_app e20267 e20272 e20281 e2884 e20280 e2884 e20280 (h40381 s) (.inl rfl) (h40382 s) (fun h => (h rfl).elim) (by exact plugCorrect [e20272] rfl e20280 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40386 (s : Reads G) : Core.Check G.1 G.2 e3510 e3361 :=
  baseFull (.check_const 984 0 0 [] e3361 e3361 rfl s.c139 (by lv) ⟨by decide, by decide⟩)

private theorem h40392 (s : Reads G) : Core.Check G.1 G.2 e3511 e20276 :=
  baseFull (.check_app e3510 e686 e3361 e1 e3360 e1 e20276 (h40386 s) (.inl rfl) (h2685 s) (fun h => (h rfl).elim) (by exact plugCorrect [e686] rfl e3360 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40394 (s : Reads G) : Core.Check G.1 G.2 e20274 e20266 :=
  baseFull (.check_app e20273 e3511 e20280 e20276 e20266 e20276 e20266 (h40384 s) (.inl rfl) (h40392 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3511] rfl e20266 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40396 (s : Reads G) : Core.Check G.1 G.2 e20275 e20282 :=
  baseFull (.check_lam e16117 e20274 e20274 e20266 e20266 e9 2 Level.zero (by decide) (by exact plugCorrect [e16122] rfl e20274 0 (by decide)) (h29867 s) (.inl rfl) (h40394 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h40398 (s : Reads G) : Core.Check G.1 G.2 e20271 e20283 :=
  baseFull (.check_lam e2884 e20270 e20275 e20282 e20282 e9 1 Level.zero (by decide) (by exact plugCorrect [e20272] rfl e20270 0 (by decide)) (h30005 s) (.inl rfl) (h40396 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h40407 (s : Reads G) : Core.Check G.1 G.2 e3515 e20286 :=
  baseFull (.check_lam e1 e3514 e20271 e20283 e20285 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3514 0 (by decide)) (h1 s) (.inl rfl) (h40398 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h40436 (s : Reads G) : Core.Red G.1 G.2 e20203 e20298 :=
  baseFull (.red_beta e1 e3496 e686 e20298 (by exact plugCorrect [e686] rfl e3496 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40437 (s : Reads G) : Core.Red G.1 G.2 e20287 e20299 :=
  baseFull (.red_app e20203 e20298 e4964 (h40436 s) ⟨by decide, by decide⟩)

private theorem h40440 (s : Reads G) : Core.Red G.1 G.2 e20299 e20301 :=
  baseFull (.red_beta e1 e20297 e4964 e20301 (by exact plugCorrect [e4964] rfl e20297 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40441 (s : Reads G) : Core.Red G.1 G.2 e20287 e20301 :=
  baseFull (.red_trans e20287 e20299 e20301 (h40437 s) (h40440 s) ⟨by decide, by decide⟩)

private theorem h40442 (s : Reads G) : Core.Red G.1 G.2 e20292 e20302 :=
  baseFull (.red_app e20287 e20301 e20272 (h40441 s) ⟨by decide, by decide⟩)

private theorem h40444 (s : Reads G) : Core.Red G.1 G.2 e20302 e20300 :=
  baseFull (.red_beta e2884 e20300 e20272 e20300 (by exact plugCorrect [e20272] rfl e20300 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40445 (s : Reads G) : Core.Red G.1 G.2 e20292 e20300 :=
  baseFull (.red_trans e20292 e20302 e20300 (h40442 s) (h40444 s) ⟨by decide, by decide⟩)

private theorem h40446 (s : Reads G) : Core.Red G.1 G.2 e20295 e20303 :=
  baseFull (.red_app e20292 e20300 e16122 (h40445 s) ⟨by decide, by decide⟩)

private theorem h40447 (s : Reads G) : Core.Red G.1 G.2 e20303 e20266 :=
  baseFull (.red_beta e16117 e20266 e16122 e20266 (by exact plugCorrect [e16122] rfl e20266 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40448 (s : Reads G) : Core.Red G.1 G.2 e20295 e20266 :=
  baseFull (.red_trans e20295 e20303 e20266 (h40446 s) (h40447 s) ⟨by decide, by decide⟩)

private theorem h40455 (s : Reads G) : Core.DefEq G.1 G.2 e20295 e20266 true :=
  baseFull (.defeq_red e20295 e20266 e20266 true true false (h40448 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 79 [Level.zero] [e1,e1908,e20264,e686]) s.elim96 s.plain96) ⟨by decide, by decide,.inr rfl⟩)

private theorem h40456 (s : Reads G) : Core.DefEq G.1 G.2 e20266 e20295 true :=
  baseFull (.defeq_symm e20266 e20295 true true (h40455 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h40457 (s : Reads G) : Core.DefEq G.1 G.2 e20282 e20294 true :=
  baseFull (.defeq_pi e16117 e16117 e20266 e20293 e20266 e20295 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e16122] rfl e20266 0 (by decide)) (by exact plugCorrect [e16122] rfl e20293 0 (by decide)) (fun _ => h40456 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h40458 (s : Reads G) : Core.DefEq G.1 G.2 e20283 e20291 true :=
  baseFull (.defeq_pi e2884 e2884 e20282 e20290 e20282 e20294 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e20272] rfl e20282 0 (by decide)) (by exact plugCorrect [e20272] rfl e20290 0 (by decide)) (fun _ => h40457 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h40459 (s : Reads G) : Core.DefEq G.1 G.2 e20286 e20209 true :=
  baseFull (.defeq_pi e1 e1 e20285 e20208 e20283 e20291 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e20285 0 (by decide)) (by exact plugCorrect [e4964] rfl e20208 0 (by decide)) (fun _ => h40458 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h40461 (s : Reads G) : Core.Check G.1 G.2 e20195 e20262 :=
  baseFull (.check_app e20194 e3515 e20263 e20209 e20262 e20286 e20262 (h40335 s) (.inl rfl) (h40407 s) (fun _ => h40459 s) (by exact plugCorrect [e3515] rfl e20262 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40473 (s : Reads G) : Core.Check G.1 G.2 e20304 e9 :=
  baseFull (.check_app e2836 e4967 e28 e1 e9 e1 e9 (h29431 s) (.inl rfl) (h65 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4967] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40480 (s : Reads G) : Core.Check G.1 G.2 e20305 e1 :=
  baseFull (.check_app e19496 e686 e36 e1 e1 e1 e1 (h38441 s) (.inl rfl) (h2685 s) (fun h => (h rfl).elim) (by exact plugCorrect [e686] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40482 (s : Reads G) : Core.Check G.1 G.2 e20306 e28 :=
  baseFull (.check_app e1909 e20305 e29 e1 e28 e1 e28 (h16704 s) (.inl rfl) (h40480 s) (fun h => (h rfl).elim) (by exact plugCorrect [e20305] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40483 (s : Reads G) : Core.Check G.1 G.2 e20307 e9 :=
  baseFull (.check_app e20306 e4967 e28 e1 e9 e1 e9 (h40482 s) (.inl rfl) (h65 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4967] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40490 (s : Reads G) : Core.Check G.1 G.2 e20308 e20317 :=
  baseFull (.check_app e3503 e20307 e20279 e9 e20278 e9 e20317 (h40368 s) (.inl rfl) (h40483 s) (fun h => (h rfl).elim) (by exact plugCorrect [e20307] rfl e20278 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40492 (s : Reads G) : Core.Check G.1 G.2 e20314 e20316 :=
  baseFull (.check_app e20308 e20272 e20317 e2884 e20316 e2884 e20316 (h40490 s) (.inl rfl) (h40382 s) (fun h => (h rfl).elim) (by exact plugCorrect [e20272] rfl e20316 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40494 (s : Reads G) : Core.Check G.1 G.2 e20315 e20307 :=
  baseFull (.check_app e20314 e3511 e20316 e20276 e20307 e20276 e20307 (h40492 s) (.inl rfl) (h40392 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3511] rfl e20307 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40496 (s : Reads G) : Core.Check G.1 G.2 e20311 e20318 :=
  baseFull (.check_lam e2884 e20310 e20315 e20307 e20307 e9 1 Level.zero (by decide) (by exact plugCorrect [e20272] rfl e20310 0 (by decide)) (h30005 s) (.inl rfl) (h40494 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h40498 (s : Reads G) : Core.Check G.1 G.2 e20312 e20319 :=
  baseFull (.check_lam e20304 e20311 e20311 e20318 e20318 e9 1 Level.zero (by decide) (by exact plugCorrect [e20313] rfl e20311 0 (by decide)) (h40473 s) (.inl rfl) (h40496 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h40507 (s : Reads G) : Core.Check G.1 G.2 e3525 e20322 :=
  baseFull (.check_lam e1 e3524 e20312 e20319 e20321 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3524 0 (by decide)) (h1 s) (.inl rfl) (h40498 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h40542 (s : Reads G) : Core.Red G.1 G.2 e20323 e20338 :=
  baseFull (.red_beta e1 e3496 e4967 e20338 (by exact plugCorrect [e4967] rfl e3496 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40543 (s : Reads G) : Core.Red G.1 G.2 e20324 e20339 :=
  baseFull (.red_app e20323 e20338 e686 (h40542 s) ⟨by decide, by decide⟩)

private theorem h40553 (s : Reads G) : Core.Red G.1 G.2 e20339 e20341 :=
  baseFull (.red_beta e1 e20337 e686 e20341 (by exact plugCorrect [e686] rfl e20337 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40554 (s : Reads G) : Core.Red G.1 G.2 e20324 e20341 :=
  baseFull (.red_trans e20324 e20339 e20341 (h40543 s) (h40553 s) ⟨by decide, by decide⟩)

private theorem h40555 (s : Reads G) : Core.Red G.1 G.2 e20329 e20342 :=
  baseFull (.red_app e20324 e20341 e20313 (h40554 s) ⟨by decide, by decide⟩)

private theorem h40557 (s : Reads G) : Core.Red G.1 G.2 e20342 e20340 :=
  baseFull (.red_beta e20304 e20340 e20313 e20340 (by exact plugCorrect [e20313] rfl e20340 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40558 (s : Reads G) : Core.Red G.1 G.2 e20329 e20340 :=
  baseFull (.red_trans e20329 e20342 e20340 (h40555 s) (h40557 s) ⟨by decide, by decide⟩)

private theorem h40559 (s : Reads G) : Core.Red G.1 G.2 e20332 e20343 :=
  baseFull (.red_app e20329 e20340 e16193 (h40558 s) ⟨by decide, by decide⟩)

private theorem h40560 (s : Reads G) : Core.Red G.1 G.2 e20343 e20307 :=
  baseFull (.red_beta e2884 e20307 e16193 e20307 (by exact plugCorrect [e16193] rfl e20307 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40561 (s : Reads G) : Core.Red G.1 G.2 e20332 e20307 :=
  baseFull (.red_trans e20332 e20343 e20307 (h40559 s) (h40560 s) ⟨by decide, by decide⟩)

private theorem h40565 (s : Reads G) : Core.DefEq G.1 G.2 e20332 e20307 true :=
  baseFull (.defeq_red e20332 e20307 e20307 true true false (h40561 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 79 [Level.zero] [e1,e1908,e20305,e4967]) s.elim96 s.plain96) ⟨by decide, by decide,.inr rfl⟩)

private theorem h40566 (s : Reads G) : Core.DefEq G.1 G.2 e20307 e20332 true :=
  baseFull (.defeq_symm e20307 e20332 true true (h40565 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h40567 (s : Reads G) : Core.DefEq G.1 G.2 e20318 e20331 true :=
  baseFull (.defeq_pi e2884 e2884 e20307 e20330 e20307 e20332 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e16193] rfl e20307 0 (by decide)) (by exact plugCorrect [e16193] rfl e20330 0 (by decide)) (fun _ => h40566 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h40568 (s : Reads G) : Core.DefEq G.1 G.2 e20319 e20328 true :=
  baseFull (.defeq_pi e20304 e20304 e20318 e20327 e20318 e20331 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e20313] rfl e20318 0 (by decide)) (by exact plugCorrect [e20313] rfl e20327 0 (by decide)) (fun _ => h40567 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h40569 (s : Reads G) : Core.DefEq G.1 G.2 e20322 e20216 true :=
  baseFull (.defeq_pi e1 e1 e20321 e20215 e20319 e20328 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e20321 0 (by decide)) (by exact plugCorrect [e4964] rfl e20215 0 (by decide)) (fun _ => h40568 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h40571 (s : Reads G) : Core.Check G.1 G.2 e20196 e20261 :=
  baseFull (.check_app e20195 e3525 e20262 e20216 e20261 e20322 e20261 (h40461 s) (.inl rfl) (h40507 s) (fun _ => h40569 s) (by exact plugCorrect [e3525] rfl e20261 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40658 (s : Reads G) : Core.Check G.1 G.2 e3527 e20400 :=
  baseFull (.check_app e1848 e1 e11230 e0 e11229 e0 e20400 (h16166 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e11229 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40684 (s : Reads G) : Core.Check G.1 G.2 e20371 e20409 :=
  baseFull (.check_app e3527 e18995 e20400 e1 e20399 e1 e20409 (h40658 s) (.inl rfl) (h37303 s) (fun h => (h rfl).elim) (by exact plugCorrect [e18995] rfl e20399 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40692 (s : Reads G) : Core.Check G.1 G.2 e20372 e28 :=
  baseFull (.check_app e839 e18995 e29 e1 e28 e1 e28 (h6534 s) (.inl rfl) (h37303 s) (fun h => (h rfl).elim) (by exact plugCorrect [e18995] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40693 (s : Reads G) : Core.Check G.1 G.2 e20410 e9 :=
  baseFull (.check_app e20372 e5965 e28 e1 e9 e1 e9 (h40692 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40695 (s : Reads G) : Core.Check G.1 G.2 e20411 e28 :=
  baseFull (.check_app e1909 e5965 e29 e1 e28 e1 e28 (h16704 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40696 (s : Reads G) : Core.Check G.1 G.2 e20412 e9 :=
  baseFull (.check_app e20411 e4967 e28 e1 e9 e1 e9 (h40695 s) (.inl rfl) (h65 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4967] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40698 (s : Reads G) : Core.Check G.1 G.2 e20413 e20415 :=
  baseFull (.check_lam e20410 e20412 e20412 e9 e9 e9 3 Level.zero (by decide) (by exact plugCorrect [e20414] rfl e20412 0 (by decide)) (h40693 s) (.inl rfl) (h40696 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h40702 (s : Reads G) : Core.Check G.1 G.2 e20375 e20402 :=
  baseFull (.check_lam e1 e20374 e20413 e20415 e20401 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5965] rfl e20374 0 (by decide)) (h1 s) (.inl rfl) (h40698 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h40719 (s : Reads G) : Core.Check G.1 G.2 e20376 e20422 :=
  baseFull (.check_app e20371 e20375 e20409 e20402 e20408 e20402 e20422 (h40684 s) (.inl rfl) (h40702 s) (fun h => (h rfl).elim) (by exact plugCorrect [e20375] rfl e20408 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40720 (s : Reads G) : Core.Check G.1 G.2 e20377 e9 :=
  baseFull (.check_app e20166 e4967 e28 e1 e9 e1 e9 (h40139 s) (.inl rfl) (h65 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4967] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40722 (s : Reads G) : Core.Check G.1 G.2 e3538 e3368 :=
  baseFull (.check_const 994 0 0 [] e3368 e3368 rfl s.c140 (by lv) ⟨by decide, by decide⟩)

private theorem h40733 (s : Reads G) : Core.Check G.1 G.2 e20378 e20426 :=
  baseFull (.check_app e3538 e18995 e3368 e1 e3367 e1 e20426 (h40722 s) (.inl rfl) (h37303 s) (fun h => (h rfl).elim) (by exact plugCorrect [e18995] rfl e3367 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40739 (s : Reads G) : Core.Check G.1 G.2 e20379 e20427 :=
  baseFull (.check_app e20378 e4964 e20426 e1 e20425 e1 e20427 (h40733 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e20425 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40741 (s : Reads G) : Core.Check G.1 G.2 e3541 e3413 :=
  baseFull (.check_const 995 0 0 [] e3413 e3413 rfl s.c144 (by lv) ⟨by decide, by decide⟩)

private theorem h40742 (s : Reads G) : Core.Check G.1 G.2 e20355 e18994 :=
  baseFull (.check_app e3541 e4964 e3413 e1 e3412 e1 e18994 (h40741 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e3412 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40743 (s : Reads G) : Core.Check G.1 G.2 e20380 e18997 :=
  baseFull (.check_app e20355 e4972 e18994 e1 e18993 e1 e18997 (h40742 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e18993 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40745 (s : Reads G) : Core.Check G.1 G.2 e20381 e20377 :=
  baseFull (.check_app e20379 e20380 e20427 e18997 e20377 e18997 e20377 (h40739 s) (.inl rfl) (h40743 s) (fun h => (h rfl).elim) (by exact plugCorrect [e20380] rfl e20377 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40748 (s : Reads G) : Core.Check G.1 G.2 e20382 e20377 :=
  baseFull (.check_let e20377 e20381 e5 e20381 e20377 e9 e20377 Level.zero (by exact plugCorrect [e20381] rfl e5 0 (by decide)) (h40720 s) (.inl rfl) (h40745 s) (fun h => (h rfl).elim) (h40745 s) ⟨by decide, by decide⟩)

private theorem h40757 (s : Reads G) : Core.Red G.1 G.2 e20416 e20429 :=
  baseFull (.red_beta e1 e20374 e18995 e20429 (by exact plugCorrect [e18995] rfl e20374 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40758 (s : Reads G) : Core.Red G.1 G.2 e20417 e20430 :=
  baseFull (.red_app e20416 e20429 e20404 (h40757 s) ⟨by decide, by decide⟩)

private theorem h40760 (s : Reads G) : Core.Red G.1 G.2 e20430 e20377 :=
  baseFull (.red_beta e20428 e20377 e20404 e20377 (by exact plugCorrect [e20404] rfl e20377 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40761 (s : Reads G) : Core.Red G.1 G.2 e20417 e20377 :=
  baseFull (.red_trans e20417 e20430 e20377 (h40758 s) (h40760 s) ⟨by decide, by decide⟩)

private theorem h40765 (s : Reads G) : Core.DefEq G.1 G.2 e20417 e20377 true :=
  baseFull (.defeq_red e20417 e20377 e20377 true true false (h40761 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 79 [Level.zero] [e1,e1908,e18995,e4967]) s.elim96 s.plain96) ⟨by decide, by decide,.inr rfl⟩)

private theorem h40766 (s : Reads G) : Core.DefEq G.1 G.2 e20377 e20417 true :=
  baseFull (.defeq_symm e20377 e20417 true true (h40765 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h40768 (s : Reads G) : Core.Check G.1 G.2 e20383 e20421 :=
  baseFull (.check_app e20376 e20382 e20422 e20417 e20421 e20377 e20421 (h40719 s) (.inl rfl) (h40748 s) (fun _ => h40766 s) (by exact plugCorrect [e20382] rfl e20421 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40779 (s : Reads G) : Core.Check G.1 G.2 e20384 e20434 :=
  baseFull (.check_app e20383 e19501 e20421 e1 e20420 e1 e20434 (h40768 s) (.inl rfl) (h38442 s) (fun h => (h rfl).elim) (by exact plugCorrect [e19501] rfl e20420 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40789 (s : Reads G) : Core.Check G.1 G.2 e20385 e20438 :=
  baseFull (.check_app e1052 e19501 e8026 e1 e8025 e1 e20438 (h7492 s) (.inl rfl) (h38442 s) (fun h => (h rfl).elim) (by exact plugCorrect [e19501] rfl e8025 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40795 (s : Reads G) : Core.Check G.1 G.2 e20386 e20439 :=
  baseFull (.check_app e20385 e18995 e20438 e1 e20437 e1 e20439 (h40789 s) (.inl rfl) (h37303 s) (fun h => (h rfl).elim) (by exact plugCorrect [e18995] rfl e20437 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40797 (s : Reads G) : Core.Check G.1 G.2 e3552 e3447 :=
  baseFull (.check_const 997 0 0 [] e3447 e3447 rfl s.c145 (by lv) ⟨by decide, by decide⟩)

private theorem h40798 (s : Reads G) : Core.Check G.1 G.2 e20364 e19500 :=
  baseFull (.check_app e3552 e4964 e3447 e1 e3446 e1 e19500 (h40797 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e3446 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40799 (s : Reads G) : Core.Check G.1 G.2 e20387 e19503 :=
  baseFull (.check_app e20364 e4972 e19500 e1 e19499 e1 e19503 (h40798 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e19499 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40801 (s : Reads G) : Core.Check G.1 G.2 e20388 e20431 :=
  baseFull (.check_app e20386 e20387 e20439 e19503 e20431 e19503 e20431 (h40795 s) (.inl rfl) (h40799 s) (fun h => (h rfl).elim) (by exact plugCorrect [e20387] rfl e20431 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40806 (s : Reads G) : Core.Check G.1 G.2 e20389 e20440 :=
  baseFull (.check_app e20384 e20388 e20434 e20431 e20433 e20431 e20440 (h40779 s) (.inl rfl) (h40801 s) (fun h => (h rfl).elim) (by exact plugCorrect [e20388] rfl e20433 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40808 (s : Reads G) : Core.Check G.1 G.2 e20390 e20441 :=
  baseFull (.check_lam e16202 e20389 e20389 e20440 e20440 e9 2 Level.zero (by decide) (by exact plugCorrect [e16209] rfl e20389 0 (by decide)) (h30045 s) (.inl rfl) (h40806 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h40810 (s : Reads G) : Core.Check G.1 G.2 e20391 e20442 :=
  baseFull (.check_lam e20304 e20390 e20390 e20441 e20441 e9 2 Level.zero (by decide) (by exact plugCorrect [e20392] rfl e20390 0 (by decide)) (h40473 s) (.inl rfl) (h40808 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h40835 (s : Reads G) : Core.Check G.1 G.2 e20370 e20447 :=
  baseFull (.check_lam e1 e20369 e20391 e20442 e20446 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e20369 0 (by decide)) (h1 s) (.inl rfl) (h40810 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h40867 (s : Reads G) : Core.Check G.1 G.2 e3560 e20453 :=
  baseFull (.check_lam e1 e3559 e20370 e20447 e20452 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3559 0 (by decide)) (h1 s) (.inl rfl) (h40835 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h40909 (s : Reads G) : Core.Red G.1 G.2 e20432 e20471 :=
  baseFull (.red_beta e1 e20374 e19501 e20471 (by exact plugCorrect [e19501] rfl e20374 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40910 (s : Reads G) : Core.Red G.1 G.2 e20440 e20472 :=
  baseFull (.red_app e20432 e20471 e20388 (h40909 s) ⟨by decide, by decide⟩)

private theorem h40912 (s : Reads G) : Core.Red G.1 G.2 e20472 e20470 :=
  baseFull (.red_beta e20431 e20470 e20388 e20470 (by exact plugCorrect [e20388] rfl e20470 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40913 (s : Reads G) : Core.Red G.1 G.2 e20440 e20470 :=
  baseFull (.red_trans e20440 e20472 e20470 (h40910 s) (h40912 s) ⟨by decide, by decide⟩)

private theorem h40914 (s : Reads G) : Core.Red G.1 G.2 e20460 e20473 :=
  baseFull (.red_app e20323 e20338 e4974 (h40542 s) ⟨by decide, by decide⟩)

private theorem h40924 (s : Reads G) : Core.Red G.1 G.2 e20473 e20475 :=
  baseFull (.red_beta e1 e20337 e4974 e20475 (by exact plugCorrect [e4974] rfl e20337 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40925 (s : Reads G) : Core.Red G.1 G.2 e20460 e20475 :=
  baseFull (.red_trans e20460 e20473 e20475 (h40914 s) (h40924 s) ⟨by decide, by decide⟩)

private theorem h40926 (s : Reads G) : Core.Red G.1 G.2 e20465 e20476 :=
  baseFull (.red_app e20460 e20475 e20392 (h40925 s) ⟨by decide, by decide⟩)

private theorem h40928 (s : Reads G) : Core.Red G.1 G.2 e20476 e20474 :=
  baseFull (.red_beta e20304 e20474 e20392 e20474 (by exact plugCorrect [e20392] rfl e20474 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40929 (s : Reads G) : Core.Red G.1 G.2 e20465 e20474 :=
  baseFull (.red_trans e20465 e20476 e20474 (h40926 s) (h40928 s) ⟨by decide, by decide⟩)

private theorem h40930 (s : Reads G) : Core.Red G.1 G.2 e20468 e20477 :=
  baseFull (.red_app e20465 e20474 e16232 (h40929 s) ⟨by decide, by decide⟩)

private theorem h40932 (s : Reads G) : Core.Red G.1 G.2 e20477 e20470 :=
  baseFull (.red_beta e16202 e20470 e16232 e20470 (by exact plugCorrect [e16232] rfl e20470 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40933 (s : Reads G) : Core.Red G.1 G.2 e20468 e20470 :=
  baseFull (.red_trans e20468 e20477 e20470 (h40930 s) (h40932 s) ⟨by decide, by decide⟩)

private theorem h40937 (s : Reads G) : Core.DefEq G.1 G.2 e20468 e20470 true :=
  baseFull (.defeq_red e20468 e20470 e20470 true true false (h40933 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 79 [Level.zero] [e1,e1908,e19501,e4967]) s.elim96 s.plain96) ⟨by decide, by decide,.inr rfl⟩)

private theorem h40938 (s : Reads G) : Core.DefEq G.1 G.2 e20470 e20468 true :=
  baseFull (.defeq_symm e20470 e20468 true true (h40937 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h40939 (s : Reads G) : Core.DefEq G.1 G.2 e20440 e20468 true :=
  baseFull (.defeq_red e20440 e20470 e20468 true true true (h40913 s) (fun _ => h40938 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h40940 (s : Reads G) : Core.DefEq G.1 G.2 e20441 e20467 true :=
  baseFull (.defeq_pi e16202 e16202 e20440 e20466 e20440 e20468 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e16232] rfl e20440 0 (by decide)) (by exact plugCorrect [e16232] rfl e20466 0 (by decide)) (fun _ => h40939 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h40941 (s : Reads G) : Core.DefEq G.1 G.2 e20442 e20464 true :=
  baseFull (.defeq_pi e20304 e20304 e20441 e20463 e20441 e20467 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e20392] rfl e20441 0 (by decide)) (by exact plugCorrect [e20392] rfl e20463 0 (by decide)) (fun _ => h40940 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h40942 (s : Reads G) : Core.DefEq G.1 G.2 e20447 e20459 true :=
  baseFull (.defeq_pi e1 e1 e20446 e20458 e20442 e20464 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4972] rfl e20446 0 (by decide)) (by exact plugCorrect [e4972] rfl e20458 0 (by decide)) (fun _ => h40941 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h40943 (s : Reads G) : Core.DefEq G.1 G.2 e20453 e20224 true :=
  baseFull (.defeq_pi e1 e1 e20452 e20223 e20447 e20459 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e20452 0 (by decide)) (by exact plugCorrect [e4964] rfl e20223 0 (by decide)) (fun _ => h40942 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h40945 (s : Reads G) : Core.Check G.1 G.2 e20197 e20260 :=
  baseFull (.check_app e20196 e3560 e20261 e20224 e20260 e20453 e20260 (h40571 s) (.inl rfl) (h40867 s) (fun _ => h40943 s) (by exact plugCorrect [e3560] rfl e20260 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40949 (s : Reads G) : Core.Check G.1 G.2 e20193 e20479 :=
  baseFull (.check_lam e15980 e20192 e20197 e20260 e20478 e9 3 Level.zero (by decide) (by exact plugCorrect [e16006] rfl e20192 0 (by decide)) (h29432 s) (.inl rfl) (h40945 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h40957 (s : Reads G) : Core.Check G.1 G.2 e20187 e20483 :=
  baseFull (.check_lam e16117 e20186 e20193 e20479 e20482 e9 2 Level.zero (by decide) (by exact plugCorrect [e16122] rfl e20186 0 (by decide)) (h29867 s) (.inl rfl) (h40949 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h40964 (s : Reads G) : Core.Check G.1 G.2 e20179 e20489 :=
  baseFull (.check_lam e1 e20178 e20187 e20483 e20488 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e20178 0 (by decide)) (h1 s) (.inl rfl) (h40957 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h40974 (s : Reads G) : Core.Check G.1 G.2 e3565 e20497 :=
  baseFull (.check_lam e1 e3564 e20179 e20489 e20496 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3564 0 (by decide)) (h1 s) (.inl rfl) (h40964 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h40995 (s : Reads G) : Core.Red G.1 G.2 e20236 e20200 :=
  baseFull (.red_beta e1 e3496 e4964 e20200 (by exact plugCorrect [e4964] rfl e3496 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40996 (s : Reads G) : Core.Red G.1 G.2 e20246 e20498 :=
  baseFull (.red_app e20236 e20200 e4972 (h40995 s) ⟨by decide, by decide⟩)

private theorem h40997 (s : Reads G) : Core.Red G.1 G.2 e20498 e20202 :=
  baseFull (.red_beta e1 e20199 e4972 e20202 (by exact plugCorrect [e4972] rfl e20199 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40998 (s : Reads G) : Core.Red G.1 G.2 e20246 e20202 :=
  baseFull (.red_trans e20246 e20498 e20202 (h40996 s) (h40997 s) ⟨by decide, by decide⟩)

private theorem h40999 (s : Reads G) : Core.Red G.1 G.2 e20254 e20499 :=
  baseFull (.red_app e20246 e20202 e16122 (h40998 s) ⟨by decide, by decide⟩)

private theorem h41000 (s : Reads G) : Core.Red G.1 G.2 e20499 e20201 :=
  baseFull (.red_beta e16117 e20201 e16122 e20201 (by exact plugCorrect [e16122] rfl e20201 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41001 (s : Reads G) : Core.Red G.1 G.2 e20254 e20201 :=
  baseFull (.red_trans e20254 e20499 e20201 (h40999 s) (h41000 s) ⟨by decide, by decide⟩)

private theorem h41002 (s : Reads G) : Core.Red G.1 G.2 e20260 e20500 :=
  baseFull (.red_app e20254 e20201 e16006 (h41001 s) ⟨by decide, by decide⟩)

private theorem h41003 (s : Reads G) : Core.Red G.1 G.2 e20500 e20167 :=
  baseFull (.red_beta e15980 e20167 e16006 e20167 (by exact plugCorrect [e16006] rfl e20167 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41004 (s : Reads G) : Core.Red G.1 G.2 e20260 e20167 :=
  baseFull (.red_trans e20260 e20500 e20167 (h41002 s) (h41003 s) ⟨by decide, by decide⟩)

private theorem h41007 (s : Reads G) : Core.DefEq G.1 G.2 e20260 e20167 true :=
  baseFull (.defeq_red e20260 e20167 e20167 true true false (h41004 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 79 [Level.zero] [e1,e1908,e18995,e4964]) s.elim96 s.plain96) ⟨by decide, by decide,.inr rfl⟩)

private theorem h41008 (s : Reads G) : Core.DefEq G.1 G.2 e20479 e20168 true :=
  baseFull (.defeq_pi e15980 e15980 e20478 e20167 e20260 e20167 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e16006] rfl e20478 0 (by decide)) (by exact plugCorrect [e16006] rfl e20167 0 (by decide)) (fun _ => h41007 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h41009 (s : Reads G) : Core.DefEq G.1 G.2 e20483 e20169 true :=
  baseFull (.defeq_pi e16117 e16117 e20482 e20168 e20479 e20168 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e16122] rfl e20482 0 (by decide)) (by exact plugCorrect [e16122] rfl e20168 0 (by decide)) (fun _ => h41008 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h41010 (s : Reads G) : Core.DefEq G.1 G.2 e20489 e20165 true :=
  baseFull (.defeq_pi e1 e1 e20488 e20164 e20483 e20169 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4972] rfl e20488 0 (by decide)) (by exact plugCorrect [e4972] rfl e20164 0 (by decide)) (fun _ => h41009 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h41011 (s : Reads G) : Core.DefEq G.1 G.2 e20497 e3492 true :=
  baseFull (.defeq_pi e1 e1 e20496 e3491 e20489 e20165 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e20496 0 (by decide)) (by exact plugCorrect [e4964] rfl e3491 0 (by decide)) (fun _ => h41010 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e3492
def declValue : Expr := e3565
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "sub_lt"),0,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h40144 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h40974 s,.inr (relax (h41011 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 170 => (ConLeche.Name.str .anonymous "Eq")
  | 172 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Eq") "rec")
  | 964 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Eq") "symm")
  | 110 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "HSub") "hSub")
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 984 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "lt_irrefl")
  | 994 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "lt_succ_of_le")
  | 995 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "sub_le")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 997 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ_sub_succ_eq_sub")
  | 31 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "OfNat") "ofNat")
  | 998 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "sub_lt") "match_1_1")
  | 978 => (ConLeche.Name.str .anonymous "absurd")
  | 111 => (ConLeche.Name.str .anonymous "instHSub")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | 32 => (ConLeche.Name.str .anonymous "instOfNatNat")
  | 106 => (ConLeche.Name.str .anonymous "instSubNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .thmDecl cv v => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 983).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 983)) := by decide

end VLean.TermAdmission.NatProofNatSub_lt

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofNatNot_succ_le_self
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
private abbrev e36 : Expr := (Expr.pi e1 e1)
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
private abbrev e760 : Expr := (Expr.pi e9 e9)
private abbrev e574 : Expr := (Expr.const 10 [Level.zero])
private abbrev e764 : Expr := (Expr.const 155 [])
private abbrev e17 : Expr := (Expr.const 74 [Level.zero])
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e32 : Expr := (Expr.const 75 [])
private abbrev e33 : Expr := (Expr.app e18 e32)
private abbrev e37 : Expr := (Expr.const 2 [])
private abbrev e445 : Expr := (Expr.app e37 e5)
private abbrev e3021 : Expr := (Expr.app e33 e445)
private abbrev e3309 : Expr := (Expr.app e3021 e5)
private abbrev e3310 : Expr := (Expr.app e764 e3309)
private abbrev e3311 : Expr := (Expr.lam e1 e3310)
private abbrev e3312 : Expr := (Expr.app e574 e3311)
private abbrev e3313 : Expr := (Expr.app e3312 e5)
private abbrev e40 : Expr := (Expr.app e37 e7)
private abbrev e3299 : Expr := (Expr.app e33 e40)
private abbrev e3314 : Expr := (Expr.app e3299 e7)
private abbrev e3315 : Expr := (Expr.app e764 e3314)
private abbrev e3316 : Expr := (Expr.pi e3313 e3315)
private abbrev e3317 : Expr := (Expr.pi e1 e3316)
private abbrev e4977 : Expr := (Expr.app e19 e5)
private abbrev e4978 : Expr := (Expr.pi e4977 e11)
private abbrev e4979 : Expr := (Expr.pi e0 e4978)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e4980 : Expr := (Expr.pi e20 e29)
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e4967 : Expr := (Expr.app e37 e4964)
private abbrev e4968 : Expr := (Expr.app e33 e4967)
private abbrev e6625 : Expr := (Expr.app e574 e8)
private abbrev e6626 : Expr := (Expr.app e6625 e5)
private abbrev e6627 : Expr := (Expr.pi e6626 e360)
private abbrev e6628 : Expr := (Expr.pi e1 e6627)
private abbrev e6629 : Expr := (Expr.pi e6628 e90)
private abbrev e6630 : Expr := (Expr.pi e1 e6629)
private abbrev e6631 : Expr := (Expr.pi e28 e6630)
private abbrev e750 : Expr := (Expr.const 14 [Level.zero])
private abbrev e18547 : Expr := (Expr.app e4968 e4964)
private abbrev e18548 : Expr := (Expr.app e764 e18547)
private abbrev e18841 : Expr := (Expr.app e3311 e4964)
private abbrev e3352 : Expr := (Expr.pi e1 e3310)
private abbrev e18821 : Expr := (Expr.app e3311 e7)
private abbrev e18873 : Expr := (Expr.pi e3313 e18821)
private abbrev e18874 : Expr := (Expr.pi e1 e18873)
private abbrev e18875 : Expr := (Expr.pi e18874 e18821)
private abbrev e18876 : Expr := (Expr.pi e1 e18875)
private abbrev e3353 : Expr := (Expr.app e750 e3311)
private abbrev e18877 : Expr := (Expr.pi e18874 e18841)
private abbrev e18871 : Expr := (Expr.app e3353 e4964)
private abbrev e3355 : Expr := (Expr.const 986 [])
private abbrev e18546 : Expr := (Expr.app e3312 e4964)
private abbrev e18878 : Expr := (Expr.pi e18546 e18841)
private abbrev e18549 : Expr := (Expr.pi e18546 e18548)
private abbrev e18550 : Expr := (Expr.fvar 1 e18546)
private abbrev e18872 : Expr := (Expr.app e18871 e3355)
private abbrev e18879 : Expr := (Expr.app e3311 e5)
private abbrev e18880 : Expr := (Expr.pi e1 e18879)
private abbrev e3354 : Expr := (Expr.app e3353 e5)
private abbrev e3356 : Expr := (Expr.app e3354 e3355)
private abbrev e3357 : Expr := (Expr.lam e1 e3356)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 74 1 e13 0
  c4 : G.1.constType 75 0 e20 0
  c7 : G.1.constType 2 0 e36 0
  c26 : G.1.constType 14 1 e376 0
  c54 : G.1.constType 155 0 e760 0
  c137 : G.1.constType 986 0 e3317 0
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

private theorem h64 (s : Reads G) : Core.Check G.1 G.2 e37 e36 :=
  baseFull (.check_const 2 0 0 [] e36 e36 rfl s.c7 (by lv) ⟨by decide, by decide⟩)

private theorem h65 (s : Reads G) : Core.Check G.1 G.2 e4967 e1 :=
  baseFull (.check_app e37 e4964 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h67 (s : Reads G) : Core.Check G.1 G.2 e4968 e28 :=
  baseFull (.check_app e33 e4967 e29 e1 e28 e1 e28 (h55 s) (.inl rfl) (h65 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4967] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4216 (s : Reads G) : Core.Check G.1 G.2 e750 e6631 :=
  baseFull (.check_const 14 1 0 [Level.zero] e376 e6631 rfl s.c26 (by lv) ⟨by decide, by decide⟩)

private theorem h4280 (s : Reads G) : Core.Check G.1 G.2 e764 e760 :=
  baseFull (.check_const 155 0 0 [] e760 e760 rfl s.c54 (by lv) ⟨by decide, by decide⟩)

private theorem h36036 (s : Reads G) : Core.Check G.1 G.2 e18547 e9 :=
  baseFull (.check_app e4968 e4964 e28 e1 e9 e1 e9 (h67 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36038 (s : Reads G) : Core.Check G.1 G.2 e18548 e9 :=
  baseFull (.check_app e764 e18547 e760 e9 e9 e9 e9 (h4280 s) (.inl rfl) (h36036 s) (fun h => (h rfl).elim) (by exact plugCorrect [e18547] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36039 (s : Reads G) : Core.Check G.1 G.2 e3311 e28 :=
  baseFull (.check_lam e1 e3310 e18548 e9 e9 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3310 0 (by decide)) (h1 s) (.inl rfl) (h36038 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h36765 (s : Reads G) : Core.Red G.1 G.2 e18841 e18548 :=
  baseFull (.red_beta e1 e3310 e4964 e18548 (by exact plugCorrect [e4964] rfl e3310 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36856 (s : Reads G) : Core.Check G.1 G.2 e3352 e9 :=
  baseFull (.check_pi e1 e3310 e18548 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4964] rfl e3310 0 (by decide)) (h1 s) (.inl rfl) (h36038 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h36872 (s : Reads G) : Core.Check G.1 G.2 e3353 e18876 :=
  baseFull (.check_app e750 e3311 e6631 e28 e6630 e28 e18876 (h4216 s) (.inl rfl) (h36039 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3311] rfl e6630 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36875 (s : Reads G) : Core.Check G.1 G.2 e18871 e18877 :=
  baseFull (.check_app e3353 e4964 e18876 e1 e18875 e1 e18877 (h36872 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e18875 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36877 (s : Reads G) : Core.Check G.1 G.2 e3355 e3317 :=
  baseFull (.check_const 986 0 0 [] e3317 e3317 rfl s.c137 (by lv) ⟨by decide, by decide⟩)

private theorem h36880 (s : Reads G) : Core.DefEq G.1 G.2 e18841 e18548 true :=
  baseFull (.defeq_red e18841 e18548 e18548 true true false (h36765 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 155 [] [e18547]) s.elim54 s.plain54) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36881 (s : Reads G) : Core.DefEq G.1 G.2 e18548 e18841 true :=
  baseFull (.defeq_symm e18548 e18841 true true (h36880 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36882 (s : Reads G) : Core.DefEq G.1 G.2 e18549 e18878 true :=
  baseFull (.defeq_pi e18546 e18546 e18548 e18841 e18548 e18841 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e18550] rfl e18548 0 (by decide)) (by exact plugCorrect [e18550] rfl e18841 0 (by decide)) (fun _ => h36881 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h36883 (s : Reads G) : Core.DefEq G.1 G.2 e3317 e18874 true :=
  baseFull (.defeq_pi e1 e1 e3316 e18873 e18549 e18878 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e3316 0 (by decide)) (by exact plugCorrect [e4964] rfl e18873 0 (by decide)) (fun _ => h36882 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h36885 (s : Reads G) : Core.Check G.1 G.2 e18872 e18841 :=
  baseFull (.check_app e18871 e3355 e18877 e18874 e18841 e3317 e18841 (h36875 s) (.inl rfl) (h36877 s) (fun _ => h36883 s) (by exact plugCorrect [e3355] rfl e18841 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36888 (s : Reads G) : Core.Check G.1 G.2 e3357 e18880 :=
  baseFull (.check_lam e1 e3356 e18872 e18841 e18879 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3356 0 (by decide)) (h1 s) (.inl rfl) (h36885 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h36891 (s : Reads G) : Core.DefEq G.1 G.2 e18880 e3352 true :=
  baseFull (.defeq_pi e1 e1 e18879 e3310 e18841 e18548 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e18879 0 (by decide)) (by exact plugCorrect [e4964] rfl e3310 0 (by decide)) (fun _ => h36880 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e3352
def declValue : Expr := e3357
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "not_succ_le_self"),0,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h36856 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h36888 s,.inr (relax (h36891 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 74 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LE") "le")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 14 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "brecOn")
  | 986 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "not_succ_le_self") "_f")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 155 => (ConLeche.Name.str .anonymous "Not")
  | 75 => (ConLeche.Name.str .anonymous "instLENat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .thmDecl cv v => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 985).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 985)) := by decide

end VLean.TermAdmission.NatProofNatNot_succ_le_self

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofNatLe_of_lt_succ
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
private abbrev e36 : Expr := (Expr.pi e1 e1)
private abbrev e1886 : Expr := (Expr.const 76 [(Level.param 0)])
private abbrev e1887 : Expr := (Expr.app e1886 e5)
private abbrev e1888 : Expr := (Expr.pi e1887 e11)
private abbrev e1889 : Expr := (Expr.pi e2 e1888)
private abbrev e1895 : Expr := (Expr.const 76 [Level.zero])
private abbrev e1896 : Expr := (Expr.app e1895 e1)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e17 : Expr := (Expr.const 74 [Level.zero])
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e32 : Expr := (Expr.const 75 [])
private abbrev e33 : Expr := (Expr.app e18 e32)
private abbrev e37 : Expr := (Expr.const 2 [])
private abbrev e40 : Expr := (Expr.app e37 e7)
private abbrev e3299 : Expr := (Expr.app e33 e40)
private abbrev e445 : Expr := (Expr.app e37 e5)
private abbrev e3300 : Expr := (Expr.app e3299 e445)
private abbrev e109 : Expr := (Expr.app e33 e8)
private abbrev e665 : Expr := (Expr.app e109 e7)
private abbrev e3301 : Expr := (Expr.pi e3300 e665)
private abbrev e3302 : Expr := (Expr.pi e1 e3301)
private abbrev e3303 : Expr := (Expr.pi e1 e3302)
private abbrev e14 : Expr := (Expr.proj 71 0 e5)
private abbrev e15 : Expr := (Expr.lam e6 e14)
private abbrev e16 : Expr := (Expr.lam e2 e15)
private abbrev e26 : Expr := (Expr.const 72 [Level.zero])
private abbrev e27 : Expr := (Expr.app e26 e1)
private abbrev e30 : Expr := (Expr.const 65 [])
private abbrev e31 : Expr := (Expr.app e27 e30)
private abbrev e1890 : Expr := (Expr.proj 76 0 e5)
private abbrev e1891 : Expr := (Expr.lam e1887 e1890)
private abbrev e1892 : Expr := (Expr.lam e2 e1891)
private abbrev e1900 : Expr := (Expr.const 77 [Level.zero])
private abbrev e1901 : Expr := (Expr.app e1900 e1)
private abbrev e1906 : Expr := (Expr.const 70 [])
private abbrev e1907 : Expr := (Expr.app e1901 e1906)
private abbrev e1902 : Expr := (Expr.app e30 e40)
private abbrev e1903 : Expr := (Expr.app e1902 e5)
private abbrev e1904 : Expr := (Expr.lam e1 e1903)
private abbrev e1905 : Expr := (Expr.lam e1 e1904)
private abbrev e4977 : Expr := (Expr.app e19 e5)
private abbrev e4978 : Expr := (Expr.pi e4977 e11)
private abbrev e4979 : Expr := (Expr.pi e0 e4978)
private abbrev e4980 : Expr := (Expr.pi e20 e29)
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e4965 : Expr := (Expr.app e33 e4964)
private abbrev e4972 : Expr := (Expr.fvar 1 e1)
private abbrev e4973 : Expr := (Expr.app e4965 e4972)
private abbrev e4974 : Expr := (Expr.app e37 e4972)
private abbrev e5091 : Expr := (Expr.lam e4977 e14)
private abbrev e5092 : Expr := (Expr.lam e0 e5091)
private abbrev e5093 : Expr := (Expr.app e5092 e1)
private abbrev e5094 : Expr := (Expr.app e5093 e32)
private abbrev e5097 : Expr := (Expr.lam e20 e14)
private abbrev e5098 : Expr := (Expr.app e5097 e32)
private abbrev e5099 : Expr := (Expr.proj 71 0 e32)
private abbrev e4967 : Expr := (Expr.app e37 e4964)
private abbrev e5256 : Expr := (Expr.app e5094 e4967)
private abbrev e4968 : Expr := (Expr.app e33 e4967)
private abbrev e5258 : Expr := (Expr.app e5099 e4967)
private abbrev e5243 : Expr := (Expr.app e30 e4967)
private abbrev e5329 : Expr := (Expr.app e5256 e4974)
private abbrev e4975 : Expr := (Expr.app e4968 e4974)
private abbrev e5330 : Expr := (Expr.app e5258 e4974)
private abbrev e5331 : Expr := (Expr.app e5243 e4974)
private abbrev e11438 : Expr := (Expr.app e1895 e5)
private abbrev e11439 : Expr := (Expr.pi e11438 e11)
private abbrev e11440 : Expr := (Expr.pi e0 e11439)
private abbrev e1893 : Expr := (Expr.const 79 [Level.zero])
private abbrev e11441 : Expr := (Expr.pi e1896 e29)
private abbrev e1894 : Expr := (Expr.app e1893 e1)
private abbrev e1908 : Expr := (Expr.const 80 [])
private abbrev e1909 : Expr := (Expr.app e1894 e1908)
private abbrev e11432 : Expr := (Expr.app e1909 e4964)
private abbrev e11456 : Expr := (Expr.lam e11438 e1890)
private abbrev e11457 : Expr := (Expr.lam e0 e11456)
private abbrev e11458 : Expr := (Expr.app e11457 e1)
private abbrev e11459 : Expr := (Expr.app e11458 e1908)
private abbrev e11460 : Expr := (Expr.app e11459 e4964)
private abbrev e11462 : Expr := (Expr.lam e1896 e1890)
private abbrev e11463 : Expr := (Expr.app e11462 e1908)
private abbrev e11464 : Expr := (Expr.proj 76 0 e1908)
private abbrev e11465 : Expr := (Expr.app e11464 e4964)
private abbrev e11469 : Expr := (Expr.app e1906 e4964)
private abbrev e11471 : Expr := (Expr.app e1905 e4964)
private abbrev e5276 : Expr := (Expr.app e5243 e5)
private abbrev e11473 : Expr := (Expr.lam e1 e5276)
private abbrev e3338 : Expr := (Expr.const 987 [])
private abbrev e18892 : Expr := (Expr.app e11432 e4974)
private abbrev e18896 : Expr := (Expr.app e11460 e4974)
private abbrev e18897 : Expr := (Expr.app e11465 e4974)
private abbrev e18898 : Expr := (Expr.app e11469 e4974)
private abbrev e18899 : Expr := (Expr.app e11471 e4974)
private abbrev e18900 : Expr := (Expr.app e11473 e4974)
private abbrev e20587 : Expr := (Expr.pi e18892 e4973)
private abbrev e20588 : Expr := (Expr.fvar 2 e18892)
private abbrev e11632 : Expr := (Expr.app e11432 e445)
private abbrev e5941 : Expr := (Expr.app e4965 e7)
private abbrev e20585 : Expr := (Expr.pi e11632 e5941)
private abbrev e20586 : Expr := (Expr.pi e1 e20585)
private abbrev e1910 : Expr := (Expr.app e1909 e7)
private abbrev e3596 : Expr := (Expr.app e1910 e445)
private abbrev e3597 : Expr := (Expr.pi e3596 e665)
private abbrev e3598 : Expr := (Expr.pi e1 e3597)
private abbrev e3599 : Expr := (Expr.pi e1 e3598)
private abbrev e18523 : Expr := (Expr.app e4968 e445)
private abbrev e18524 : Expr := (Expr.pi e18523 e5941)
private abbrev e18525 : Expr := (Expr.pi e1 e18524)
private abbrev e20589 : Expr := (Expr.app e3338 e4964)
private abbrev e18526 : Expr := (Expr.pi e4975 e4973)
private abbrev e20592 : Expr := (Expr.app e20589 e4972)
private abbrev e20590 : Expr := (Expr.app e20589 e5)
private abbrev e20591 : Expr := (Expr.lam e1 e20590)
private abbrev e3600 : Expr := (Expr.app e3338 e7)
private abbrev e3601 : Expr := (Expr.app e3600 e5)
private abbrev e3602 : Expr := (Expr.lam e1 e3601)
private abbrev e3603 : Expr := (Expr.lam e1 e3602)
private abbrev e18527 : Expr := (Expr.fvar 2 e4975)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 74 1 e13 0
  c4 : G.1.constType 75 0 e20 0
  c7 : G.1.constType 2 0 e36 0
  c96 : G.1.constType 79 1 e1889 0
  c98 : G.1.constType 80 0 e1896 0
  c100 : G.1.constType 70 0 e29 0
  c136 : G.1.constType 987 0 e3303 0
  v2 : G.1.constValue 74 e16 0
  v4 : G.1.constValue 75 e31 0
  v96 : G.1.constValue 79 e1892 0
  v98 : G.1.constValue 80 e1907 0
  v100 : G.1.constValue 70 e1905 0
  plain2 : G.1.natOpClass 74 = 0
  elim2 : G.1.eliminator 74 = false
  plain4 : G.1.natOpClass 75 = 0
  elim4 : G.1.eliminator 75 = false
  plain6 : G.1.natOpClass 65 = 0
  elim6 : G.1.eliminator 65 = false
  plain96 : G.1.natOpClass 79 = 0
  elim96 : G.1.eliminator 79 = false
  plain98 : G.1.natOpClass 80 = 0
  elim98 : G.1.eliminator 80 = false
  plain100 : G.1.natOpClass 70 = 0
  elim100 : G.1.eliminator 70 = false
  le : NatWitnessLE.Slots G
  lt : NatWitnessLT.Slots G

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

private theorem h64 (s : Reads G) : Core.Check G.1 G.2 e37 e36 :=
  baseFull (.check_const 2 0 0 [] e36 e36 rfl s.c7 (by lv) ⟨by decide, by decide⟩)

private theorem h69 (s : Reads G) : Core.Check G.1 G.2 e4974 e1 :=
  baseFull (.check_app e37 e4972 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h366 (s : Reads G) : Core.Red G.1 G.2 e17 e5092 :=
  baseFull (.red_delta 74 1 0 [Level.zero] e16 e13 e5092 rfl s.plain2 s.elim2 s.v2 s.c2 (by lv) ⟨by decide, by decide⟩)

private theorem h367 (s : Reads G) : Core.Red G.1 G.2 e18 e5093 :=
  baseFull (.red_app e17 e5092 e1 (h366 s) ⟨by decide, by decide⟩)

private theorem h368 (s : Reads G) : Core.Red G.1 G.2 e33 e5094 :=
  baseFull (.red_app e18 e5093 e32 (h367 s) ⟨by decide, by decide⟩)

private theorem h373 (s : Reads G) : Core.Red G.1 G.2 e5093 e5097 :=
  baseFull (.red_beta e0 e5091 e1 e5097 (by exact plugCorrect [e1] rfl e5091 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h374 (s : Reads G) : Core.Red G.1 G.2 e5094 e5098 :=
  baseFull (.red_app e5093 e5097 e32 (h373 s) ⟨by decide, by decide⟩)

private theorem h378 (s : Reads G) : Core.Red G.1 G.2 e5098 e5099 :=
  baseFull (.red_beta e20 e14 e32 e5099 (by exact plugCorrect [e32] rfl e14 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h379 (s : Reads G) : Core.Red G.1 G.2 e5094 e5099 :=
  baseFull (.red_trans e5094 e5098 e5099 (h374 s) (h378 s) ⟨by decide, by decide⟩)

private theorem h383 (s : Reads G) : Core.Red G.1 G.2 e32 e31 :=
  baseFull (.red_delta 75 0 0 [] e31 e20 e31 rfl s.plain4 s.elim4 s.v4 s.c4 (by lv) ⟨by decide, by decide⟩)

private theorem h389 (s : Reads G) : Core.Red G.1 G.2 e5099 e30 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 71 0 e32 e31 e30 (.inr (h383 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨72,1,1,0,0,[Level.zero],[e1,e30],s.le.fields,by decide,s.le.parent,IotaWitness.spine 72 [Level.zero] [e1,e30],getOfLookup rfl,⟨rfl,⟨0,s.le.data⟩,rfl,s.le.universes.symm⟩⟩

private theorem h785 (s : Reads G) : Core.Red G.1 G.2 e4968 e5256 :=
  baseFull (.red_app e33 e5094 e4967 (h368 s) ⟨by decide, by decide⟩)

private theorem h787 (s : Reads G) : Core.Red G.1 G.2 e5256 e5258 :=
  baseFull (.red_app e5094 e5099 e4967 (h379 s) ⟨by decide, by decide⟩)

private theorem h789 (s : Reads G) : Core.Red G.1 G.2 e5258 e5243 :=
  baseFull (.red_app e5099 e30 e4967 (h389 s) ⟨by decide, by decide⟩)

private theorem h1017 (s : Reads G) : Core.Red G.1 G.2 e4975 e5329 :=
  baseFull (.red_app e4968 e5256 e4974 (h785 s) ⟨by decide, by decide⟩)

private theorem h1018 (s : Reads G) : Core.Red G.1 G.2 e5329 e5330 :=
  baseFull (.red_app e5256 e5258 e4974 (h787 s) ⟨by decide, by decide⟩)

private theorem h1019 (s : Reads G) : Core.Red G.1 G.2 e5330 e5331 :=
  baseFull (.red_app e5258 e5243 e4974 (h789 s) ⟨by decide, by decide⟩)

private theorem h16696 (s : Reads G) : Core.Check G.1 G.2 e1893 e11440 :=
  baseFull (.check_const 79 1 0 [Level.zero] e1889 e11440 rfl s.c96 (by lv) ⟨by decide, by decide⟩)

private theorem h16700 (s : Reads G) : Core.Check G.1 G.2 e1894 e11441 :=
  baseFull (.check_app e1893 e1 e11440 e0 e11439 e0 e11441 (h16696 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e11439 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16702 (s : Reads G) : Core.Check G.1 G.2 e1908 e1896 :=
  baseFull (.check_const 80 0 0 [] e1896 e1896 rfl s.c98 (by lv) ⟨by decide, by decide⟩)

private theorem h16704 (s : Reads G) : Core.Check G.1 G.2 e1909 e29 :=
  baseFull (.check_app e1894 e1908 e11441 e1896 e29 e1896 e29 (h16700 s) (.inl rfl) (h16702 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1908] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16705 (s : Reads G) : Core.Check G.1 G.2 e11432 e28 :=
  baseFull (.check_app e1909 e4964 e29 e1 e28 e1 e28 (h16704 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16747 (s : Reads G) : Core.Red G.1 G.2 e1893 e11457 :=
  baseFull (.red_delta 79 1 0 [Level.zero] e1892 e1889 e11457 rfl s.plain96 s.elim96 s.v96 s.c96 (by lv) ⟨by decide, by decide⟩)

private theorem h16748 (s : Reads G) : Core.Red G.1 G.2 e1894 e11458 :=
  baseFull (.red_app e1893 e11457 e1 (h16747 s) ⟨by decide, by decide⟩)

private theorem h16749 (s : Reads G) : Core.Red G.1 G.2 e1909 e11459 :=
  baseFull (.red_app e1894 e11458 e1908 (h16748 s) ⟨by decide, by decide⟩)

private theorem h16750 (s : Reads G) : Core.Red G.1 G.2 e11432 e11460 :=
  baseFull (.red_app e1909 e11459 e4964 (h16749 s) ⟨by decide, by decide⟩)

private theorem h16754 (s : Reads G) : Core.Red G.1 G.2 e11458 e11462 :=
  baseFull (.red_beta e0 e11456 e1 e11462 (by exact plugCorrect [e1] rfl e11456 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16755 (s : Reads G) : Core.Red G.1 G.2 e11459 e11463 :=
  baseFull (.red_app e11458 e11462 e1908 (h16754 s) ⟨by decide, by decide⟩)

private theorem h16759 (s : Reads G) : Core.Red G.1 G.2 e11463 e11464 :=
  baseFull (.red_beta e1896 e1890 e1908 e11464 (by exact plugCorrect [e1908] rfl e1890 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16760 (s : Reads G) : Core.Red G.1 G.2 e11459 e11464 :=
  baseFull (.red_trans e11459 e11463 e11464 (h16755 s) (h16759 s) ⟨by decide, by decide⟩)

private theorem h16761 (s : Reads G) : Core.Red G.1 G.2 e11460 e11465 :=
  baseFull (.red_app e11459 e11464 e4964 (h16760 s) ⟨by decide, by decide⟩)

private theorem h16766 (s : Reads G) : Core.Red G.1 G.2 e1908 e1907 :=
  baseFull (.red_delta 80 0 0 [] e1907 e1896 e1907 rfl s.plain98 s.elim98 s.v98 s.c98 (by lv) ⟨by decide, by decide⟩)

private theorem h16772 (s : Reads G) : Core.Red G.1 G.2 e11464 e1906 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 76 0 e1908 e1907 e1906 (.inr (h16766 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨77,1,1,0,0,[Level.zero],[e1,e1906],s.lt.fields,by decide,s.lt.parent,IotaWitness.spine 77 [Level.zero] [e1,e1906],getOfLookup rfl,⟨rfl,⟨0,s.lt.data⟩,rfl,s.lt.universes.symm⟩⟩

private theorem h16773 (s : Reads G) : Core.Red G.1 G.2 e11465 e11469 :=
  baseFull (.red_app e11464 e1906 e4964 (h16772 s) ⟨by decide, by decide⟩)

private theorem h16776 (s : Reads G) : Core.Red G.1 G.2 e1906 e1905 :=
  baseFull (.red_delta 70 0 0 [] e1905 e29 e1905 rfl s.plain100 s.elim100 s.v100 s.c100 (by lv) ⟨by decide, by decide⟩)

private theorem h16777 (s : Reads G) : Core.Red G.1 G.2 e11469 e11471 :=
  baseFull (.red_app e1906 e1905 e4964 (h16776 s) ⟨by decide, by decide⟩)

private theorem h16782 (s : Reads G) : Core.Red G.1 G.2 e11471 e11473 :=
  baseFull (.red_beta e1 e1904 e4964 e11473 (by exact plugCorrect [e4964] rfl e1904 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36196 (s : Reads G) : Core.Check G.1 G.2 e3338 e3303 :=
  baseFull (.check_const 987 0 0 [] e3303 e3303 rfl s.c136 (by lv) ⟨by decide, by decide⟩)

private theorem h36941 (s : Reads G) : Core.Check G.1 G.2 e18892 e9 :=
  baseFull (.check_app e11432 e4974 e28 e1 e9 e1 e9 (h16705 s) (.inl rfl) (h69 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4974] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36958 (s : Reads G) : Core.Red G.1 G.2 e18892 e18896 :=
  baseFull (.red_app e11432 e11460 e4974 (h16750 s) ⟨by decide, by decide⟩)

private theorem h36959 (s : Reads G) : Core.Red G.1 G.2 e18896 e18897 :=
  baseFull (.red_app e11460 e11465 e4974 (h16761 s) ⟨by decide, by decide⟩)

private theorem h36960 (s : Reads G) : Core.Red G.1 G.2 e18897 e18898 :=
  baseFull (.red_app e11465 e11469 e4974 (h16773 s) ⟨by decide, by decide⟩)

private theorem h36961 (s : Reads G) : Core.Red G.1 G.2 e18898 e18899 :=
  baseFull (.red_app e11469 e11471 e4974 (h16777 s) ⟨by decide, by decide⟩)

private theorem h36962 (s : Reads G) : Core.Red G.1 G.2 e18899 e18900 :=
  baseFull (.red_app e11471 e11473 e4974 (h16782 s) ⟨by decide, by decide⟩)

private theorem h36963 (s : Reads G) : Core.Red G.1 G.2 e18900 e5331 :=
  baseFull (.red_beta e1 e5276 e4974 e5331 (by exact plugCorrect [e4974] rfl e5276 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36964 (s : Reads G) : Core.Red G.1 G.2 e18899 e5331 :=
  baseFull (.red_trans e18899 e18900 e5331 (h36962 s) (h36963 s) ⟨by decide, by decide⟩)

private theorem h36965 (s : Reads G) : Core.DefEq G.1 G.2 e18899 e5331 true :=
  baseFull (.defeq_red e18899 e5331 e5331 true true false (h36964 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4967,e4974]) s.elim6 s.plain6) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36966 (s : Reads G) : Core.DefEq G.1 G.2 e18898 e5331 true :=
  baseFull (.defeq_red e18898 e18899 e5331 true true true (h36961 s) (fun _ => h36965 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36967 (s : Reads G) : Core.DefEq G.1 G.2 e18897 e5331 true :=
  baseFull (.defeq_red e18897 e18898 e5331 true true true (h36960 s) (fun _ => h36966 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36968 (s : Reads G) : Core.DefEq G.1 G.2 e5331 e18897 true :=
  baseFull (.defeq_symm e5331 e18897 true true (h36967 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36969 (s : Reads G) : Core.DefEq G.1 G.2 e5330 e18897 true :=
  baseFull (.defeq_red e5330 e5331 e18897 true true true (h1019 s) (fun _ => h36968 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36970 (s : Reads G) : Core.DefEq G.1 G.2 e5329 e18897 true :=
  baseFull (.defeq_red e5329 e5330 e18897 true true true (h1018 s) (fun _ => h36969 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36971 (s : Reads G) : Core.DefEq G.1 G.2 e18897 e5329 true :=
  baseFull (.defeq_symm e18897 e5329 true true (h36970 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36972 (s : Reads G) : Core.DefEq G.1 G.2 e18896 e5329 true :=
  baseFull (.defeq_red e18896 e18897 e5329 true true true (h36959 s) (fun _ => h36971 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36973 (s : Reads G) : Core.DefEq G.1 G.2 e18892 e5329 true :=
  baseFull (.defeq_red e18892 e18896 e5329 true true true (h36958 s) (fun _ => h36972 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36974 (s : Reads G) : Core.DefEq G.1 G.2 e5329 e18892 true :=
  baseFull (.defeq_symm e5329 e18892 true true (h36973 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36975 (s : Reads G) : Core.DefEq G.1 G.2 e4975 e18892 true :=
  baseFull (.defeq_red e4975 e5329 e18892 true true true (h1017 s) (fun _ => h36974 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h41227 (s : Reads G) : Core.Check G.1 G.2 e20587 e9 :=
  baseFull (.check_pi e18892 e4973 e4973 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e20588] rfl e4973 0 (by decide)) (h36941 s) (.inl rfl) (h61 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h41228 (s : Reads G) : Core.Check G.1 G.2 e20586 e9 :=
  baseFull (.check_pi e1 e20585 e20587 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4972] rfl e20585 0 (by decide)) (h1 s) (.inl rfl) (h41227 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h41229 (s : Reads G) : Core.Check G.1 G.2 e3599 e9 :=
  baseFull (.check_pi e1 e3598 e20586 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4964] rfl e3598 0 (by decide)) (h1 s) (.inl rfl) (h41228 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h41236 (s : Reads G) : Core.Check G.1 G.2 e20589 e18525 :=
  baseFull (.check_app e3338 e4964 e3303 e1 e3302 e1 e18525 (h36196 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e3302 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41237 (s : Reads G) : Core.Check G.1 G.2 e20592 e18526 :=
  baseFull (.check_app e20589 e4972 e18525 e1 e18524 e1 e18526 (h41236 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e18524 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41239 (s : Reads G) : Core.Check G.1 G.2 e20591 e18525 :=
  baseFull (.check_lam e1 e20590 e20592 e18526 e18524 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e20590 0 (by decide)) (h1 s) (.inl rfl) (h41237 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h41242 (s : Reads G) : Core.Check G.1 G.2 e3603 e3303 :=
  baseFull (.check_lam e1 e3602 e20591 e18525 e3302 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3602 0 (by decide)) (h1 s) (.inl rfl) (h41239 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h41243 (s : Reads G) : Core.DefEq G.1 G.2 e18526 e20587 true :=
  baseFull (.defeq_pi e4975 e18892 e4973 e4973 e4973 e4973 2 true true (fun _ => h36975 s) (by decide) (by decide) (by exact plugCorrect [e18527] rfl e4973 0 (by decide)) (by exact plugCorrect [e18527] rfl e4973 0 (by decide)) (fun h => (h rfl).elim) ⟨by decide,by decide,.inr rfl⟩)

private theorem h41244 (s : Reads G) : Core.DefEq G.1 G.2 e18525 e20586 true :=
  baseFull (.defeq_pi e1 e1 e18524 e20585 e18526 e20587 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4972] rfl e18524 0 (by decide)) (by exact plugCorrect [e4972] rfl e20585 0 (by decide)) (fun _ => h41243 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h41245 (s : Reads G) : Core.DefEq G.1 G.2 e3303 e3599 true :=
  baseFull (.defeq_pi e1 e1 e3302 e3598 e18525 e20586 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e3302 0 (by decide)) (by exact plugCorrect [e4964] rfl e3598 0 (by decide)) (fun _ => h41244 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e3599
def declValue : Expr := e3603
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le_of_lt_succ"),0,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h41229 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h41242 s,.inr (relax (h41245 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 74 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LE") "le")
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 987 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le_of_succ_le_succ")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 75 => (ConLeche.Name.str .anonymous "instLENat")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .thmDecl cv v => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 1001).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1001)) := by decide

end VLean.TermAdmission.NatProofNatLe_of_lt_succ

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofNatLt_succ_of_le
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


private abbrev e1 : Expr := (Expr.const 0 [])
private abbrev e17 : Expr := (Expr.const 74 [Level.zero])
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e32 : Expr := (Expr.const 75 [])
private abbrev e33 : Expr := (Expr.app e18 e32)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e34 : Expr := (Expr.app e33 e7)
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e35 : Expr := (Expr.app e34 e5)
private abbrev e37 : Expr := (Expr.const 2 [])
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e38 : Expr := (Expr.app e37 e8)
private abbrev e39 : Expr := (Expr.app e33 e38)
private abbrev e40 : Expr := (Expr.app e37 e7)
private abbrev e41 : Expr := (Expr.app e39 e40)
private abbrev e42 : Expr := (Expr.pi e35 e41)
private abbrev e43 : Expr := (Expr.pi e1 e42)
private abbrev e44 : Expr := (Expr.pi e1 e43)
private abbrev e0 : Expr := (Expr.sort (Level.succ Level.zero))
private abbrev e2 : Expr := (Expr.sort (Level.succ (Level.param 0)))
private abbrev e4 : Expr := (Expr.const 71 [(Level.param 0)])
private abbrev e6 : Expr := (Expr.app e4 e5)
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e10 : Expr := (Expr.pi e8 e9)
private abbrev e11 : Expr := (Expr.pi e7 e10)
private abbrev e12 : Expr := (Expr.pi e6 e11)
private abbrev e13 : Expr := (Expr.pi e2 e12)
private abbrev e19 : Expr := (Expr.const 71 [Level.zero])
private abbrev e20 : Expr := (Expr.app e19 e1)
private abbrev e36 : Expr := (Expr.pi e1 e1)
private abbrev e1886 : Expr := (Expr.const 76 [(Level.param 0)])
private abbrev e1887 : Expr := (Expr.app e1886 e5)
private abbrev e1888 : Expr := (Expr.pi e1887 e11)
private abbrev e1889 : Expr := (Expr.pi e2 e1888)
private abbrev e1895 : Expr := (Expr.const 76 [Level.zero])
private abbrev e1896 : Expr := (Expr.app e1895 e1)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e14 : Expr := (Expr.proj 71 0 e5)
private abbrev e15 : Expr := (Expr.lam e6 e14)
private abbrev e16 : Expr := (Expr.lam e2 e15)
private abbrev e26 : Expr := (Expr.const 72 [Level.zero])
private abbrev e27 : Expr := (Expr.app e26 e1)
private abbrev e30 : Expr := (Expr.const 65 [])
private abbrev e31 : Expr := (Expr.app e27 e30)
private abbrev e1890 : Expr := (Expr.proj 76 0 e5)
private abbrev e1891 : Expr := (Expr.lam e1887 e1890)
private abbrev e1892 : Expr := (Expr.lam e2 e1891)
private abbrev e1900 : Expr := (Expr.const 77 [Level.zero])
private abbrev e1901 : Expr := (Expr.app e1900 e1)
private abbrev e1906 : Expr := (Expr.const 70 [])
private abbrev e1907 : Expr := (Expr.app e1901 e1906)
private abbrev e1902 : Expr := (Expr.app e30 e40)
private abbrev e1903 : Expr := (Expr.app e1902 e5)
private abbrev e1904 : Expr := (Expr.lam e1 e1903)
private abbrev e1905 : Expr := (Expr.lam e1 e1904)
private abbrev e4977 : Expr := (Expr.app e19 e5)
private abbrev e4978 : Expr := (Expr.pi e4977 e11)
private abbrev e4979 : Expr := (Expr.pi e0 e4978)
private abbrev e4980 : Expr := (Expr.pi e20 e29)
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e4965 : Expr := (Expr.app e33 e4964)
private abbrev e4972 : Expr := (Expr.fvar 1 e1)
private abbrev e4973 : Expr := (Expr.app e4965 e4972)
private abbrev e4974 : Expr := (Expr.app e37 e4972)
private abbrev e5091 : Expr := (Expr.lam e4977 e14)
private abbrev e5092 : Expr := (Expr.lam e0 e5091)
private abbrev e5093 : Expr := (Expr.app e5092 e1)
private abbrev e5094 : Expr := (Expr.app e5093 e32)
private abbrev e5097 : Expr := (Expr.lam e20 e14)
private abbrev e5098 : Expr := (Expr.app e5097 e32)
private abbrev e5099 : Expr := (Expr.proj 71 0 e32)
private abbrev e4967 : Expr := (Expr.app e37 e4964)
private abbrev e5256 : Expr := (Expr.app e5094 e4967)
private abbrev e4968 : Expr := (Expr.app e33 e4967)
private abbrev e5258 : Expr := (Expr.app e5099 e4967)
private abbrev e5243 : Expr := (Expr.app e30 e4967)
private abbrev e5329 : Expr := (Expr.app e5256 e4974)
private abbrev e4975 : Expr := (Expr.app e4968 e4974)
private abbrev e5330 : Expr := (Expr.app e5258 e4974)
private abbrev e5331 : Expr := (Expr.app e5243 e4974)
private abbrev e734 : Expr := (Expr.const 958 [])
private abbrev e4966 : Expr := (Expr.app e4965 e5)
private abbrev e4969 : Expr := (Expr.app e4968 e40)
private abbrev e4970 : Expr := (Expr.pi e4966 e4969)
private abbrev e4971 : Expr := (Expr.pi e1 e4970)
private abbrev e6055 : Expr := (Expr.app e734 e4964)
private abbrev e4976 : Expr := (Expr.pi e4973 e4975)
private abbrev e6064 : Expr := (Expr.app e6055 e4972)
private abbrev e11438 : Expr := (Expr.app e1895 e5)
private abbrev e11439 : Expr := (Expr.pi e11438 e11)
private abbrev e11440 : Expr := (Expr.pi e0 e11439)
private abbrev e1893 : Expr := (Expr.const 79 [Level.zero])
private abbrev e11441 : Expr := (Expr.pi e1896 e29)
private abbrev e1894 : Expr := (Expr.app e1893 e1)
private abbrev e1908 : Expr := (Expr.const 80 [])
private abbrev e1909 : Expr := (Expr.app e1894 e1908)
private abbrev e11432 : Expr := (Expr.app e1909 e4964)
private abbrev e11456 : Expr := (Expr.lam e11438 e1890)
private abbrev e11457 : Expr := (Expr.lam e0 e11456)
private abbrev e11458 : Expr := (Expr.app e11457 e1)
private abbrev e11459 : Expr := (Expr.app e11458 e1908)
private abbrev e11460 : Expr := (Expr.app e11459 e4964)
private abbrev e11462 : Expr := (Expr.lam e1896 e1890)
private abbrev e11463 : Expr := (Expr.app e11462 e1908)
private abbrev e11464 : Expr := (Expr.proj 76 0 e1908)
private abbrev e11465 : Expr := (Expr.app e11464 e4964)
private abbrev e11469 : Expr := (Expr.app e1906 e4964)
private abbrev e11471 : Expr := (Expr.app e1905 e4964)
private abbrev e5276 : Expr := (Expr.app e5243 e5)
private abbrev e11473 : Expr := (Expr.lam e1 e5276)
private abbrev e18892 : Expr := (Expr.app e11432 e4974)
private abbrev e18893 : Expr := (Expr.pi e4973 e18892)
private abbrev e4981 : Expr := (Expr.fvar 2 e4973)
private abbrev e18889 : Expr := (Expr.app e11432 e40)
private abbrev e18890 : Expr := (Expr.pi e4966 e18889)
private abbrev e18891 : Expr := (Expr.pi e1 e18890)
private abbrev e1981 : Expr := (Expr.app e1909 e8)
private abbrev e3365 : Expr := (Expr.app e1981 e40)
private abbrev e3366 : Expr := (Expr.pi e35 e3365)
private abbrev e3367 : Expr := (Expr.pi e1 e3366)
private abbrev e3368 : Expr := (Expr.pi e1 e3367)
private abbrev e18894 : Expr := (Expr.app e6055 e5)
private abbrev e18895 : Expr := (Expr.lam e1 e18894)
private abbrev e3369 : Expr := (Expr.app e734 e7)
private abbrev e3370 : Expr := (Expr.app e3369 e5)
private abbrev e3371 : Expr := (Expr.lam e1 e3370)
private abbrev e3372 : Expr := (Expr.lam e1 e3371)
private abbrev e18896 : Expr := (Expr.app e11460 e4974)
private abbrev e18897 : Expr := (Expr.app e11465 e4974)
private abbrev e18898 : Expr := (Expr.app e11469 e4974)
private abbrev e18899 : Expr := (Expr.app e11471 e4974)
private abbrev e18900 : Expr := (Expr.app e11473 e4974)

structure Reads (G : Context) : Prop where
  c0 : G.1.constType 958 0 e44 0
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 74 1 e13 0
  c4 : G.1.constType 75 0 e20 0
  c7 : G.1.constType 2 0 e36 0
  c96 : G.1.constType 79 1 e1889 0
  c98 : G.1.constType 80 0 e1896 0
  c100 : G.1.constType 70 0 e29 0
  v2 : G.1.constValue 74 e16 0
  v4 : G.1.constValue 75 e31 0
  v96 : G.1.constValue 79 e1892 0
  v98 : G.1.constValue 80 e1907 0
  v100 : G.1.constValue 70 e1905 0
  plain2 : G.1.natOpClass 74 = 0
  elim2 : G.1.eliminator 74 = false
  plain4 : G.1.natOpClass 75 = 0
  elim4 : G.1.eliminator 75 = false
  plain6 : G.1.natOpClass 65 = 0
  elim6 : G.1.eliminator 65 = false
  plain96 : G.1.natOpClass 79 = 0
  elim96 : G.1.eliminator 79 = false
  plain98 : G.1.natOpClass 80 = 0
  elim98 : G.1.eliminator 80 = false
  plain100 : G.1.natOpClass 70 = 0
  elim100 : G.1.eliminator 70 = false
  le : NatWitnessLE.Slots G
  lt : NatWitnessLT.Slots G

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

private theorem h64 (s : Reads G) : Core.Check G.1 G.2 e37 e36 :=
  baseFull (.check_const 2 0 0 [] e36 e36 rfl s.c7 (by lv) ⟨by decide, by decide⟩)

private theorem h69 (s : Reads G) : Core.Check G.1 G.2 e4974 e1 :=
  baseFull (.check_app e37 e4972 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h366 (s : Reads G) : Core.Red G.1 G.2 e17 e5092 :=
  baseFull (.red_delta 74 1 0 [Level.zero] e16 e13 e5092 rfl s.plain2 s.elim2 s.v2 s.c2 (by lv) ⟨by decide, by decide⟩)

private theorem h367 (s : Reads G) : Core.Red G.1 G.2 e18 e5093 :=
  baseFull (.red_app e17 e5092 e1 (h366 s) ⟨by decide, by decide⟩)

private theorem h368 (s : Reads G) : Core.Red G.1 G.2 e33 e5094 :=
  baseFull (.red_app e18 e5093 e32 (h367 s) ⟨by decide, by decide⟩)

private theorem h373 (s : Reads G) : Core.Red G.1 G.2 e5093 e5097 :=
  baseFull (.red_beta e0 e5091 e1 e5097 (by exact plugCorrect [e1] rfl e5091 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h374 (s : Reads G) : Core.Red G.1 G.2 e5094 e5098 :=
  baseFull (.red_app e5093 e5097 e32 (h373 s) ⟨by decide, by decide⟩)

private theorem h378 (s : Reads G) : Core.Red G.1 G.2 e5098 e5099 :=
  baseFull (.red_beta e20 e14 e32 e5099 (by exact plugCorrect [e32] rfl e14 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h379 (s : Reads G) : Core.Red G.1 G.2 e5094 e5099 :=
  baseFull (.red_trans e5094 e5098 e5099 (h374 s) (h378 s) ⟨by decide, by decide⟩)

private theorem h383 (s : Reads G) : Core.Red G.1 G.2 e32 e31 :=
  baseFull (.red_delta 75 0 0 [] e31 e20 e31 rfl s.plain4 s.elim4 s.v4 s.c4 (by lv) ⟨by decide, by decide⟩)

private theorem h389 (s : Reads G) : Core.Red G.1 G.2 e5099 e30 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 71 0 e32 e31 e30 (.inr (h383 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨72,1,1,0,0,[Level.zero],[e1,e30],s.le.fields,by decide,s.le.parent,IotaWitness.spine 72 [Level.zero] [e1,e30],getOfLookup rfl,⟨rfl,⟨0,s.le.data⟩,rfl,s.le.universes.symm⟩⟩

private theorem h785 (s : Reads G) : Core.Red G.1 G.2 e4968 e5256 :=
  baseFull (.red_app e33 e5094 e4967 (h368 s) ⟨by decide, by decide⟩)

private theorem h787 (s : Reads G) : Core.Red G.1 G.2 e5256 e5258 :=
  baseFull (.red_app e5094 e5099 e4967 (h379 s) ⟨by decide, by decide⟩)

private theorem h789 (s : Reads G) : Core.Red G.1 G.2 e5258 e5243 :=
  baseFull (.red_app e5099 e30 e4967 (h389 s) ⟨by decide, by decide⟩)

private theorem h1017 (s : Reads G) : Core.Red G.1 G.2 e4975 e5329 :=
  baseFull (.red_app e4968 e5256 e4974 (h785 s) ⟨by decide, by decide⟩)

private theorem h1018 (s : Reads G) : Core.Red G.1 G.2 e5329 e5330 :=
  baseFull (.red_app e5256 e5258 e4974 (h787 s) ⟨by decide, by decide⟩)

private theorem h1019 (s : Reads G) : Core.Red G.1 G.2 e5330 e5331 :=
  baseFull (.red_app e5258 e5243 e4974 (h789 s) ⟨by decide, by decide⟩)

private theorem h2827 (s : Reads G) : Core.Check G.1 G.2 e734 e44 :=
  baseFull (.check_const 958 0 0 [] e44 e44 rfl s.c0 (by lv) ⟨by decide, by decide⟩)

private theorem h2828 (s : Reads G) : Core.Check G.1 G.2 e6055 e4971 :=
  baseFull (.check_app e734 e4964 e44 e1 e43 e1 e4971 (h2827 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e43 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2829 (s : Reads G) : Core.Check G.1 G.2 e6064 e4976 :=
  baseFull (.check_app e6055 e4972 e4971 e1 e4970 e1 e4976 (h2828 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e4970 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16696 (s : Reads G) : Core.Check G.1 G.2 e1893 e11440 :=
  baseFull (.check_const 79 1 0 [Level.zero] e1889 e11440 rfl s.c96 (by lv) ⟨by decide, by decide⟩)

private theorem h16700 (s : Reads G) : Core.Check G.1 G.2 e1894 e11441 :=
  baseFull (.check_app e1893 e1 e11440 e0 e11439 e0 e11441 (h16696 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e11439 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16702 (s : Reads G) : Core.Check G.1 G.2 e1908 e1896 :=
  baseFull (.check_const 80 0 0 [] e1896 e1896 rfl s.c98 (by lv) ⟨by decide, by decide⟩)

private theorem h16704 (s : Reads G) : Core.Check G.1 G.2 e1909 e29 :=
  baseFull (.check_app e1894 e1908 e11441 e1896 e29 e1896 e29 (h16700 s) (.inl rfl) (h16702 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1908] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16705 (s : Reads G) : Core.Check G.1 G.2 e11432 e28 :=
  baseFull (.check_app e1909 e4964 e29 e1 e28 e1 e28 (h16704 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16747 (s : Reads G) : Core.Red G.1 G.2 e1893 e11457 :=
  baseFull (.red_delta 79 1 0 [Level.zero] e1892 e1889 e11457 rfl s.plain96 s.elim96 s.v96 s.c96 (by lv) ⟨by decide, by decide⟩)

private theorem h16748 (s : Reads G) : Core.Red G.1 G.2 e1894 e11458 :=
  baseFull (.red_app e1893 e11457 e1 (h16747 s) ⟨by decide, by decide⟩)

private theorem h16749 (s : Reads G) : Core.Red G.1 G.2 e1909 e11459 :=
  baseFull (.red_app e1894 e11458 e1908 (h16748 s) ⟨by decide, by decide⟩)

private theorem h16750 (s : Reads G) : Core.Red G.1 G.2 e11432 e11460 :=
  baseFull (.red_app e1909 e11459 e4964 (h16749 s) ⟨by decide, by decide⟩)

private theorem h16754 (s : Reads G) : Core.Red G.1 G.2 e11458 e11462 :=
  baseFull (.red_beta e0 e11456 e1 e11462 (by exact plugCorrect [e1] rfl e11456 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16755 (s : Reads G) : Core.Red G.1 G.2 e11459 e11463 :=
  baseFull (.red_app e11458 e11462 e1908 (h16754 s) ⟨by decide, by decide⟩)

private theorem h16759 (s : Reads G) : Core.Red G.1 G.2 e11463 e11464 :=
  baseFull (.red_beta e1896 e1890 e1908 e11464 (by exact plugCorrect [e1908] rfl e1890 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16760 (s : Reads G) : Core.Red G.1 G.2 e11459 e11464 :=
  baseFull (.red_trans e11459 e11463 e11464 (h16755 s) (h16759 s) ⟨by decide, by decide⟩)

private theorem h16761 (s : Reads G) : Core.Red G.1 G.2 e11460 e11465 :=
  baseFull (.red_app e11459 e11464 e4964 (h16760 s) ⟨by decide, by decide⟩)

private theorem h16766 (s : Reads G) : Core.Red G.1 G.2 e1908 e1907 :=
  baseFull (.red_delta 80 0 0 [] e1907 e1896 e1907 rfl s.plain98 s.elim98 s.v98 s.c98 (by lv) ⟨by decide, by decide⟩)

private theorem h16772 (s : Reads G) : Core.Red G.1 G.2 e11464 e1906 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 76 0 e1908 e1907 e1906 (.inr (h16766 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨77,1,1,0,0,[Level.zero],[e1,e1906],s.lt.fields,by decide,s.lt.parent,IotaWitness.spine 77 [Level.zero] [e1,e1906],getOfLookup rfl,⟨rfl,⟨0,s.lt.data⟩,rfl,s.lt.universes.symm⟩⟩

private theorem h16773 (s : Reads G) : Core.Red G.1 G.2 e11465 e11469 :=
  baseFull (.red_app e11464 e1906 e4964 (h16772 s) ⟨by decide, by decide⟩)

private theorem h16776 (s : Reads G) : Core.Red G.1 G.2 e1906 e1905 :=
  baseFull (.red_delta 70 0 0 [] e1905 e29 e1905 rfl s.plain100 s.elim100 s.v100 s.c100 (by lv) ⟨by decide, by decide⟩)

private theorem h16777 (s : Reads G) : Core.Red G.1 G.2 e11469 e11471 :=
  baseFull (.red_app e1906 e1905 e4964 (h16776 s) ⟨by decide, by decide⟩)

private theorem h16782 (s : Reads G) : Core.Red G.1 G.2 e11471 e11473 :=
  baseFull (.red_beta e1 e1904 e4964 e11473 (by exact plugCorrect [e4964] rfl e1904 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36941 (s : Reads G) : Core.Check G.1 G.2 e18892 e9 :=
  baseFull (.check_app e11432 e4974 e28 e1 e9 e1 e9 (h16705 s) (.inl rfl) (h69 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4974] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36942 (s : Reads G) : Core.Check G.1 G.2 e18893 e9 :=
  baseFull (.check_pi e4973 e18892 e18892 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e4981] rfl e18892 0 (by decide)) (h61 s) (.inl rfl) (h36941 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h36943 (s : Reads G) : Core.Check G.1 G.2 e18891 e9 :=
  baseFull (.check_pi e1 e18890 e18893 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4972] rfl e18890 0 (by decide)) (h1 s) (.inl rfl) (h36942 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h36944 (s : Reads G) : Core.Check G.1 G.2 e3368 e9 :=
  baseFull (.check_pi e1 e3367 e18891 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4964] rfl e3367 0 (by decide)) (h1 s) (.inl rfl) (h36943 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h36953 (s : Reads G) : Core.Check G.1 G.2 e18895 e4971 :=
  baseFull (.check_lam e1 e18894 e6064 e4976 e4970 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e18894 0 (by decide)) (h1 s) (.inl rfl) (h2829 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h36957 (s : Reads G) : Core.Check G.1 G.2 e3372 e44 :=
  baseFull (.check_lam e1 e3371 e18895 e4971 e43 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3371 0 (by decide)) (h1 s) (.inl rfl) (h36953 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h36958 (s : Reads G) : Core.Red G.1 G.2 e18892 e18896 :=
  baseFull (.red_app e11432 e11460 e4974 (h16750 s) ⟨by decide, by decide⟩)

private theorem h36959 (s : Reads G) : Core.Red G.1 G.2 e18896 e18897 :=
  baseFull (.red_app e11460 e11465 e4974 (h16761 s) ⟨by decide, by decide⟩)

private theorem h36960 (s : Reads G) : Core.Red G.1 G.2 e18897 e18898 :=
  baseFull (.red_app e11465 e11469 e4974 (h16773 s) ⟨by decide, by decide⟩)

private theorem h36961 (s : Reads G) : Core.Red G.1 G.2 e18898 e18899 :=
  baseFull (.red_app e11469 e11471 e4974 (h16777 s) ⟨by decide, by decide⟩)

private theorem h36962 (s : Reads G) : Core.Red G.1 G.2 e18899 e18900 :=
  baseFull (.red_app e11471 e11473 e4974 (h16782 s) ⟨by decide, by decide⟩)

private theorem h36963 (s : Reads G) : Core.Red G.1 G.2 e18900 e5331 :=
  baseFull (.red_beta e1 e5276 e4974 e5331 (by exact plugCorrect [e4974] rfl e5276 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36964 (s : Reads G) : Core.Red G.1 G.2 e18899 e5331 :=
  baseFull (.red_trans e18899 e18900 e5331 (h36962 s) (h36963 s) ⟨by decide, by decide⟩)

private theorem h36965 (s : Reads G) : Core.DefEq G.1 G.2 e18899 e5331 true :=
  baseFull (.defeq_red e18899 e5331 e5331 true true false (h36964 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4967,e4974]) s.elim6 s.plain6) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36966 (s : Reads G) : Core.DefEq G.1 G.2 e18898 e5331 true :=
  baseFull (.defeq_red e18898 e18899 e5331 true true true (h36961 s) (fun _ => h36965 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36967 (s : Reads G) : Core.DefEq G.1 G.2 e18897 e5331 true :=
  baseFull (.defeq_red e18897 e18898 e5331 true true true (h36960 s) (fun _ => h36966 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36968 (s : Reads G) : Core.DefEq G.1 G.2 e5331 e18897 true :=
  baseFull (.defeq_symm e5331 e18897 true true (h36967 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36969 (s : Reads G) : Core.DefEq G.1 G.2 e5330 e18897 true :=
  baseFull (.defeq_red e5330 e5331 e18897 true true true (h1019 s) (fun _ => h36968 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36970 (s : Reads G) : Core.DefEq G.1 G.2 e5329 e18897 true :=
  baseFull (.defeq_red e5329 e5330 e18897 true true true (h1018 s) (fun _ => h36969 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36971 (s : Reads G) : Core.DefEq G.1 G.2 e18897 e5329 true :=
  baseFull (.defeq_symm e18897 e5329 true true (h36970 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36972 (s : Reads G) : Core.DefEq G.1 G.2 e18896 e5329 true :=
  baseFull (.defeq_red e18896 e18897 e5329 true true true (h36959 s) (fun _ => h36971 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36973 (s : Reads G) : Core.DefEq G.1 G.2 e18892 e5329 true :=
  baseFull (.defeq_red e18892 e18896 e5329 true true true (h36958 s) (fun _ => h36972 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36974 (s : Reads G) : Core.DefEq G.1 G.2 e5329 e18892 true :=
  baseFull (.defeq_symm e5329 e18892 true true (h36973 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36975 (s : Reads G) : Core.DefEq G.1 G.2 e4975 e18892 true :=
  baseFull (.defeq_red e4975 e5329 e18892 true true true (h1017 s) (fun _ => h36974 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36976 (s : Reads G) : Core.DefEq G.1 G.2 e4976 e18893 true :=
  baseFull (.defeq_pi e4973 e4973 e4975 e18892 e4975 e18892 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4981] rfl e4975 0 (by decide)) (by exact plugCorrect [e4981] rfl e18892 0 (by decide)) (fun _ => h36975 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h36977 (s : Reads G) : Core.DefEq G.1 G.2 e4971 e18891 true :=
  baseFull (.defeq_pi e1 e1 e4970 e18890 e4976 e18893 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4972] rfl e4970 0 (by decide)) (by exact plugCorrect [e4972] rfl e18890 0 (by decide)) (fun _ => h36976 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h36978 (s : Reads G) : Core.DefEq G.1 G.2 e44 e3368 true :=
  baseFull (.defeq_pi e1 e1 e43 e3367 e4971 e18891 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e43 0 (by decide)) (by exact plugCorrect [e4964] rfl e3367 0 (by decide)) (fun _ => h36977 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e3368
def declValue : Expr := e3372
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "lt_succ_of_le"),0,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h36944 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h36957 s,.inr (relax (h36978 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 74 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LE") "le")
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 958 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ_le_succ")
  | 75 => (ConLeche.Name.str .anonymous "instLENat")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .thmDecl cv v => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 994).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 994)) := by decide

end VLean.TermAdmission.NatProofNatLt_succ_of_le

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofNatNoConfusionType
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
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e339 : Expr := (Expr.const 1 [])
private abbrev e456 : Expr := (Expr.app e7 e339)
private abbrev e45 : Expr := (Expr.bvar 3)
private abbrev e37 : Expr := (Expr.const 2 [])
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e445 : Expr := (Expr.app e37 e5)
private abbrev e457 : Expr := (Expr.app e45 e445)
private abbrev e458 : Expr := (Expr.pi e1 e457)
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e79 : Expr := (Expr.app e45 e8)
private abbrev e459 : Expr := (Expr.pi e458 e79)
private abbrev e460 : Expr := (Expr.pi e456 e459)
private abbrev e461 : Expr := (Expr.pi e1 e460)
private abbrev e462 : Expr := (Expr.pi e335 e461)
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e21 : Expr := (Expr.pi e7 e9)
private abbrev e22 : Expr := (Expr.pi e5 e21)
private abbrev e575 : Expr := (Expr.pi e256 e22)
private abbrev e4972 : Expr := (Expr.fvar 1 e1)
private abbrev e5950 : Expr := (Expr.pi e0 e22)
private abbrev e576 : Expr := (Expr.const 170 [(Level.succ Level.zero)])
private abbrev e5965 : Expr := (Expr.fvar 2 e1)
private abbrev e2 : Expr := (Expr.sort (Level.succ (Level.param 0)))
private abbrev e6751 : Expr := (Expr.fvar 3 e1)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e839 : Expr := (Expr.app e576 e1)
private abbrev e7412 : Expr := (Expr.app e839 e6751)
private abbrev e8886 : Expr := (Expr.fvar 4 e1)
private abbrev e10753 : Expr := (Expr.fvar 0 e256)
private abbrev e10756 : Expr := (Expr.pi e10753 e10753)
private abbrev e10792 : Expr := (Expr.fvar 1 e10753)
private abbrev e10755 : Expr := (Expr.sort (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))))
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e442 : Expr := (Expr.pi e1 e335)
private abbrev e2963 : Expr := (Expr.pi e256 e442)
private abbrev e525 : Expr := (Expr.pi e1 e2)
private abbrev e16577 : Expr := (Expr.pi e525 e461)
private abbrev e2964 : Expr := (Expr.const 11 [(Level.succ (Level.param 0))])
private abbrev e2965 : Expr := (Expr.lam e1 e256)
private abbrev e16578 : Expr := (Expr.app e2965 e339)
private abbrev e16579 : Expr := (Expr.app e2965 e445)
private abbrev e16580 : Expr := (Expr.pi e1 e16579)
private abbrev e16581 : Expr := (Expr.app e2965 e8)
private abbrev e16582 : Expr := (Expr.pi e16580 e16581)
private abbrev e16583 : Expr := (Expr.pi e16578 e16582)
private abbrev e16584 : Expr := (Expr.pi e1 e16583)
private abbrev e2966 : Expr := (Expr.app e2964 e2965)
private abbrev e16585 : Expr := (Expr.app e2965 e4972)
private abbrev e16586 : Expr := (Expr.pi e16580 e16585)
private abbrev e16587 : Expr := (Expr.pi e16578 e16586)
private abbrev e16565 : Expr := (Expr.app e2966 e4972)
private abbrev e16588 : Expr := (Expr.app e2965 e5965)
private abbrev e16589 : Expr := (Expr.pi e16580 e16588)
private abbrev e16590 : Expr := (Expr.pi e16578 e16589)
private abbrev e16569 : Expr := (Expr.app e2966 e5965)
private abbrev e16570 : Expr := (Expr.app e16569 e10756)
private abbrev e16553 : Expr := (Expr.lam e1 e10753)
private abbrev e4967 : Expr := (Expr.app e37 e4964)
private abbrev e16591 : Expr := (Expr.app e2965 e4967)
private abbrev e16571 : Expr := (Expr.app e16570 e16553)
private abbrev e16572 : Expr := (Expr.app e16565 e16571)
private abbrev e16573 : Expr := (Expr.app e16569 e10753)
private abbrev e16596 : Expr := (Expr.app e7412 e8886)
private abbrev e16597 : Expr := (Expr.pi e16596 e10753)
private abbrev e16599 : Expr := (Expr.fvar 5 e16596)
private abbrev e16598 : Expr := (Expr.pi e16597 e10753)
private abbrev e16600 : Expr := (Expr.fvar 5 e16597)
private abbrev e8027 : Expr := (Expr.app e7412 e5)
private abbrev e16592 : Expr := (Expr.pi e8027 e10753)
private abbrev e16593 : Expr := (Expr.pi e16592 e10753)
private abbrev e16594 : Expr := (Expr.lam e1 e16593)
private abbrev e16595 : Expr := (Expr.app e16573 e16594)
private abbrev e16601 : Expr := (Expr.pi e1 e16588)
private abbrev e2974 : Expr := (Expr.app e839 e7)
private abbrev e2975 : Expr := (Expr.app e2974 e5)
private abbrev e16557 : Expr := (Expr.pi e2975 e10753)
private abbrev e16558 : Expr := (Expr.pi e16557 e10753)
private abbrev e16559 : Expr := (Expr.lam e1 e16558)
private abbrev e16574 : Expr := (Expr.app e16573 e16559)
private abbrev e16575 : Expr := (Expr.lam e1 e16574)
private abbrev e6794 : Expr := (Expr.app e37 e6751)
private abbrev e16602 : Expr := (Expr.app e2965 e6794)
private abbrev e16576 : Expr := (Expr.app e16572 e16575)
private abbrev e16603 : Expr := (Expr.pi e1 e16585)
private abbrev e2968 : Expr := (Expr.app e2966 e5)
private abbrev e16552 : Expr := (Expr.app e2968 e10756)
private abbrev e16554 : Expr := (Expr.app e16552 e16553)
private abbrev e16566 : Expr := (Expr.app e16565 e16554)
private abbrev e2967 : Expr := (Expr.app e2966 e7)
private abbrev e16556 : Expr := (Expr.app e2967 e10753)
private abbrev e16560 : Expr := (Expr.app e16556 e16559)
private abbrev e16561 : Expr := (Expr.lam e1 e16560)
private abbrev e16567 : Expr := (Expr.app e16566 e16561)
private abbrev e16568 : Expr := (Expr.lam e1 e16567)
private abbrev e16604 : Expr := (Expr.app e2965 e7)
private abbrev e16605 : Expr := (Expr.pi e1 e16604)
private abbrev e16606 : Expr := (Expr.pi e1 e16605)
private abbrev e16555 : Expr := (Expr.app e2967 e16554)
private abbrev e16562 : Expr := (Expr.app e16555 e16561)
private abbrev e16563 : Expr := (Expr.lam e1 e16562)
private abbrev e16564 : Expr := (Expr.lam e1 e16563)
private abbrev e16607 : Expr := (Expr.pi e256 e16606)
private abbrev e306 : Expr := (Expr.pi e8 e45)
private abbrev e2969 : Expr := (Expr.app e2968 e306)
private abbrev e2970 : Expr := (Expr.lam e1 e45)
private abbrev e2971 : Expr := (Expr.app e2969 e2970)
private abbrev e2972 : Expr := (Expr.app e2967 e2971)
private abbrev e2973 : Expr := (Expr.app e2967 e45)
private abbrev e69 : Expr := (Expr.bvar 5)
private abbrev e2976 : Expr := (Expr.pi e2975 e69)
private abbrev e2977 : Expr := (Expr.pi e2976 e69)
private abbrev e2978 : Expr := (Expr.lam e1 e2977)
private abbrev e2979 : Expr := (Expr.app e2973 e2978)
private abbrev e2980 : Expr := (Expr.lam e1 e2979)
private abbrev e2981 : Expr := (Expr.app e2972 e2980)
private abbrev e2982 : Expr := (Expr.lam e1 e2981)
private abbrev e2983 : Expr := (Expr.lam e1 e2982)
private abbrev e2984 : Expr := (Expr.lam e256 e2983)
private abbrev e16608 : Expr := (Expr.app e2965 e4964)
private abbrev e16609 : Expr := (Expr.pi e1 e16608)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c37 : G.1.constType 11 1 e462 0
  c43 : G.1.constType 170 1 e575 0

private theorem h1 (s : Reads G) : Core.Check G.1 G.2 e1 e0 :=
  baseFull (.check_const 0 0 0 [] e0 e0 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h59 (s : Reads G) : Core.Check G.1 G.2 e4972 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h2467 (s : Reads G) : Core.Check G.1 G.2 e576 e5950 :=
  baseFull (.check_const 170 1 0 [(Level.succ Level.zero)] e575 e5950 rfl s.c43 (by lv) ⟨by decide, by decide⟩)

private theorem h2540 (s : Reads G) : Core.Check G.1 G.2 e5965 e1 :=
  baseFull (.check_fvar 2 e1 ⟨by decide, by decide⟩)

private theorem h4270 (s : Reads G) : Core.Check G.1 G.2 e256 e2 :=
  baseFull (.check_sort (Level.param 0) ⟨by decide, by decide⟩)

private theorem h4636 (s : Reads G) : Core.Check G.1 G.2 e6751 e1 :=
  baseFull (.check_fvar 3 e1 ⟨by decide, by decide⟩)

private theorem h6534 (s : Reads G) : Core.Check G.1 G.2 e839 e29 :=
  baseFull (.check_app e576 e1 e5950 e0 e22 e0 e29 (h2467 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e22 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6536 (s : Reads G) : Core.Check G.1 G.2 e7412 e28 :=
  baseFull (.check_app e839 e6751 e29 e1 e28 e1 e28 (h6534 s) (.inl rfl) (h4636 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6751] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9990 (s : Reads G) : Core.Check G.1 G.2 e8886 e1 :=
  baseFull (.check_fvar 4 e1 ⟨by decide, by decide⟩)

private theorem h15007 (s : Reads G) : Core.Check G.1 G.2 e10753 e256 :=
  baseFull (.check_fvar 0 e256 ⟨by decide, by decide⟩)

private theorem h15010 (s : Reads G) : Core.Check G.1 G.2 e10756 e256 :=
  baseFull (.check_pi e10753 e10753 e10753 e256 e256 1 (Level.param 0) (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e10792] rfl e10753 0 (by decide)) (h15007 s) (.inl rfl) (h15007 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h31005 (s : Reads G) : Core.Check G.1 G.2 e335 e10755 :=
  baseFull (.check_pi e1 e256 e256 e0 e2 0 (Level.succ Level.zero) (Level.succ (Level.param 0)) (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))) (by decide) (by exact plugCorrect [e4964] rfl e256 0 (by decide)) (h1 s) (.inl rfl) (h4270 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h31006 (s : Reads G) : Core.Check G.1 G.2 e442 e10755 :=
  baseFull (.check_pi e1 e335 e335 e0 e10755 0 (Level.succ Level.zero) (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))) (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))) (by decide) (by exact plugCorrect [e4964] rfl e335 0 (by decide)) (h1 s) (.inl rfl) (h31005 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h31007 (s : Reads G) : Core.Check G.1 G.2 e2963 e10755 :=
  baseFull (.check_pi e256 e442 e442 e2 e10755 0 (Level.succ (Level.param 0)) (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))) (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))) (by decide) (by exact plugCorrect [e10753] rfl e442 0 (by decide)) (h4270 s) (.inl rfl) (h31006 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h31057 (s : Reads G) : Core.Check G.1 G.2 e2964 e16577 :=
  baseFull (.check_const 11 1 0 [(Level.succ (Level.param 0))] e462 e16577 rfl s.c37 (by lv) ⟨by decide, by decide⟩)

private theorem h31059 (s : Reads G) : Core.Check G.1 G.2 e2965 e525 :=
  baseFull (.check_lam e1 e256 e256 e2 e2 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e256 0 (by decide)) (h1 s) (.inl rfl) (h4270 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h31075 (s : Reads G) : Core.Check G.1 G.2 e2966 e16584 :=
  baseFull (.check_app e2964 e2965 e16577 e525 e461 e525 e16584 (h31057 s) (.inl rfl) (h31059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2965] rfl e461 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31082 (s : Reads G) : Core.Check G.1 G.2 e16565 e16587 :=
  baseFull (.check_app e2966 e4972 e16584 e1 e16583 e1 e16587 (h31075 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e16583 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31089 (s : Reads G) : Core.Check G.1 G.2 e16569 e16590 :=
  baseFull (.check_app e2966 e5965 e16584 e1 e16583 e1 e16590 (h31075 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e16583 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31091 (s : Reads G) : Core.Red G.1 G.2 e16578 e256 :=
  baseFull (.red_beta e1 e256 e339 e256 (by exact plugCorrect [e339] rfl e256 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31092 (s : Reads G) : Core.DefEq G.1 G.2 e16578 e256 true :=
  baseFull (.defeq_red e16578 e256 e256 true true false (h31091 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e256 [] (Spine.spine_head e256 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h31093 (s : Reads G) : Core.DefEq G.1 G.2 e256 e16578 true :=
  baseFull (.defeq_symm e256 e16578 true true (h31092 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h31095 (s : Reads G) : Core.Check G.1 G.2 e16570 e16589 :=
  baseFull (.check_app e16569 e10756 e16590 e16578 e16589 e256 e16589 (h31089 s) (.inl rfl) (h15010 s) (fun _ => h31093 s) (by exact plugCorrect [e10756] rfl e16589 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31098 (s : Reads G) : Core.Check G.1 G.2 e16553 e335 :=
  baseFull (.check_lam e1 e10753 e10753 e256 e256 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e10753 0 (by decide)) (h1 s) (.inl rfl) (h15007 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h31102 (s : Reads G) : Core.Red G.1 G.2 e16591 e256 :=
  baseFull (.red_beta e1 e256 e4967 e256 (by exact plugCorrect [e4967] rfl e256 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31103 (s : Reads G) : Core.DefEq G.1 G.2 e16591 e256 true :=
  baseFull (.defeq_red e16591 e256 e256 true true false (h31102 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e256 [] (Spine.spine_head e256 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h31104 (s : Reads G) : Core.DefEq G.1 G.2 e256 e16591 true :=
  baseFull (.defeq_symm e256 e16591 true true (h31103 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h31105 (s : Reads G) : Core.DefEq G.1 G.2 e335 e16580 true :=
  baseFull (.defeq_pi e1 e1 e256 e16579 e256 e16591 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e256 0 (by decide)) (by exact plugCorrect [e4964] rfl e16579 0 (by decide)) (fun _ => h31104 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h31107 (s : Reads G) : Core.Check G.1 G.2 e16571 e16588 :=
  baseFull (.check_app e16570 e16553 e16589 e16580 e16588 e335 e16588 (h31095 s) (.inl rfl) (h31098 s) (fun _ => h31105 s) (by exact plugCorrect [e16553] rfl e16588 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31109 (s : Reads G) : Core.Red G.1 G.2 e16588 e256 :=
  baseFull (.red_beta e1 e256 e5965 e256 (by exact plugCorrect [e5965] rfl e256 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31110 (s : Reads G) : Core.DefEq G.1 G.2 e16588 e16578 true :=
  baseFull (.defeq_red e16588 e256 e16578 true true true (h31109 s) (fun _ => h31093 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h31112 (s : Reads G) : Core.Check G.1 G.2 e16572 e16586 :=
  baseFull (.check_app e16565 e16571 e16587 e16578 e16586 e16588 e16586 (h31082 s) (.inl rfl) (h31107 s) (fun _ => h31110 s) (by exact plugCorrect [e16571] rfl e16586 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31120 (s : Reads G) : Core.Check G.1 G.2 e16573 e16589 :=
  baseFull (.check_app e16569 e10753 e16590 e16578 e16589 e256 e16589 (h31089 s) (.inl rfl) (h15007 s) (fun _ => h31093 s) (by exact plugCorrect [e10753] rfl e16589 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31126 (s : Reads G) : Core.Check G.1 G.2 e16596 e9 :=
  baseFull (.check_app e7412 e8886 e28 e1 e9 e1 e9 (h6536 s) (.inl rfl) (h9990 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8886] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31128 (s : Reads G) : Core.Check G.1 G.2 e16597 e256 :=
  baseFull (.check_pi e16596 e10753 e10753 e9 e256 5 Level.zero (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e16599] rfl e10753 0 (by decide)) (h31126 s) (.inl rfl) (h15007 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h31130 (s : Reads G) : Core.Check G.1 G.2 e16598 e256 :=
  baseFull (.check_pi e16597 e10753 e10753 e256 e256 5 (Level.param 0) (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e16600] rfl e10753 0 (by decide)) (h31128 s) (.inl rfl) (h15007 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h31132 (s : Reads G) : Core.Check G.1 G.2 e16594 e335 :=
  baseFull (.check_lam e1 e16593 e16598 e256 e256 e0 4 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e8886] rfl e16593 0 (by decide)) (h1 s) (.inl rfl) (h31130 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h31134 (s : Reads G) : Core.Check G.1 G.2 e16595 e16588 :=
  baseFull (.check_app e16573 e16594 e16589 e16580 e16588 e335 e16588 (h31120 s) (.inl rfl) (h31132 s) (fun _ => h31105 s) (by exact plugCorrect [e16594] rfl e16588 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31136 (s : Reads G) : Core.Check G.1 G.2 e16575 e16601 :=
  baseFull (.check_lam e1 e16574 e16595 e16588 e16588 e0 3 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6751] rfl e16574 0 (by decide)) (h1 s) (.inl rfl) (h31134 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h31141 (s : Reads G) : Core.Red G.1 G.2 e16602 e256 :=
  baseFull (.red_beta e1 e256 e6794 e256 (by exact plugCorrect [e6794] rfl e256 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31142 (s : Reads G) : Core.DefEq G.1 G.2 e16602 e256 true :=
  baseFull (.defeq_red e16602 e256 e256 true true false (h31141 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e256 [] (Spine.spine_head e256 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h31143 (s : Reads G) : Core.DefEq G.1 G.2 e256 e16602 true :=
  baseFull (.defeq_symm e256 e16602 true true (h31142 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h31144 (s : Reads G) : Core.DefEq G.1 G.2 e16588 e16602 true :=
  baseFull (.defeq_red e16588 e256 e16602 true true true (h31109 s) (fun _ => h31143 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h31145 (s : Reads G) : Core.DefEq G.1 G.2 e16601 e16580 true :=
  baseFull (.defeq_pi e1 e1 e16588 e16579 e16588 e16602 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6751] rfl e16588 0 (by decide)) (by exact plugCorrect [e6751] rfl e16579 0 (by decide)) (fun _ => h31144 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h31147 (s : Reads G) : Core.Check G.1 G.2 e16576 e16585 :=
  baseFull (.check_app e16572 e16575 e16586 e16580 e16585 e16601 e16585 (h31112 s) (.inl rfl) (h31136 s) (fun _ => h31145 s) (by exact plugCorrect [e16575] rfl e16585 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31149 (s : Reads G) : Core.Check G.1 G.2 e16568 e16603 :=
  baseFull (.check_lam e1 e16567 e16576 e16585 e16585 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5965] rfl e16567 0 (by decide)) (h1 s) (.inl rfl) (h31147 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h31153 (s : Reads G) : Core.Check G.1 G.2 e16564 e16606 :=
  baseFull (.check_lam e1 e16563 e16568 e16603 e16605 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e16563 0 (by decide)) (h1 s) (.inl rfl) (h31149 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h31155 (s : Reads G) : Core.Check G.1 G.2 e2984 e16607 :=
  baseFull (.check_lam e256 e2983 e16564 e16606 e16606 e2 0 (Level.succ (Level.param 0)) (by decide) (by exact plugCorrect [e10753] rfl e2983 0 (by decide)) (h4270 s) (.inl rfl) (h31153 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h31162 (s : Reads G) : Core.Red G.1 G.2 e16608 e256 :=
  baseFull (.red_beta e1 e256 e4964 e256 (by exact plugCorrect [e4964] rfl e256 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31163 (s : Reads G) : Core.DefEq G.1 G.2 e16608 e256 true :=
  baseFull (.defeq_red e16608 e256 e256 true true false (h31162 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e256 [] (Spine.spine_head e256 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h31164 (s : Reads G) : Core.DefEq G.1 G.2 e16609 e335 true :=
  baseFull (.defeq_pi e1 e1 e16608 e256 e16608 e256 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4972] rfl e16608 0 (by decide)) (by exact plugCorrect [e4972] rfl e256 0 (by decide)) (fun _ => h31163 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h31165 (s : Reads G) : Core.DefEq G.1 G.2 e16606 e442 true :=
  baseFull (.defeq_pi e1 e1 e16605 e335 e16609 e335 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e16605 0 (by decide)) (by exact plugCorrect [e4964] rfl e335 0 (by decide)) (fun _ => h31164 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h31166 (s : Reads G) : Core.DefEq G.1 G.2 e16607 e2963 true :=
  baseFull (.defeq_pi e256 e256 e16606 e442 e16606 e442 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e10753] rfl e16606 0 (by decide)) (by exact plugCorrect [e10753] rfl e442 0 (by decide)) (fun _ => h31165 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e2963
def declValue : Expr := e2984
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "noConfusionType"),1,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 1; decide⟩ (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0)))
    ⟨_,h31007 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 1; decide⟩,_,h31155 s,.inr (relax (h31166 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 170 => (ConLeche.Name.str .anonymous "Eq")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 11 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "casesOn")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 992).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 992)) := by decide

end VLean.TermAdmission.NatProofNatNoConfusionType

namespace VLean.TermAdmission.NatProofNatDiv_rec_lemma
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
private abbrev e257 : Expr := (Expr.pi e256 e256)
private abbrev e527 : Expr := (Expr.const 28 [(Level.param 0)])
private abbrev e528 : Expr := (Expr.app e527 e7)
private abbrev e529 : Expr := (Expr.app e528 e5)
private abbrev e530 : Expr := (Expr.pi e529 e8)
private abbrev e531 : Expr := (Expr.pi e1 e530)
private abbrev e532 : Expr := (Expr.pi e2 e531)
private abbrev e541 : Expr := (Expr.const 28 [Level.zero])
private abbrev e542 : Expr := (Expr.app e541 e1)
private abbrev e543 : Expr := (Expr.app e542 e5)
private abbrev e544 : Expr := (Expr.pi e1 e543)
private abbrev e1886 : Expr := (Expr.const 76 [(Level.param 0)])
private abbrev e1887 : Expr := (Expr.app e1886 e5)
private abbrev e1888 : Expr := (Expr.pi e1887 e11)
private abbrev e1889 : Expr := (Expr.pi e2 e1888)
private abbrev e1895 : Expr := (Expr.const 76 [Level.zero])
private abbrev e1896 : Expr := (Expr.app e1895 e1)
private abbrev e255 : Expr := (Expr.sort (Level.succ (Level.param 1)))
private abbrev e259 : Expr := (Expr.const 81 [(Level.succ (Level.succ (Level.param 2)))])
private abbrev e260 : Expr := (Expr.sort (Level.succ (Level.param 2)))
private abbrev e261 : Expr := (Expr.app e259 e260)
private abbrev e2079 : Expr := (Expr.const 107 [(Level.param 0),(Level.param 1),(Level.param 2)])
private abbrev e2109 : Expr := (Expr.app e2079 e8)
private abbrev e2110 : Expr := (Expr.app e2109 e7)
private abbrev e2111 : Expr := (Expr.app e2110 e5)
private abbrev e45 : Expr := (Expr.bvar 3)
private abbrev e270 : Expr := (Expr.pi e45 e45)
private abbrev e271 : Expr := (Expr.pi e45 e270)
private abbrev e2112 : Expr := (Expr.pi e2111 e271)
private abbrev e2113 : Expr := (Expr.pi e261 e2112)
private abbrev e2114 : Expr := (Expr.pi e255 e2113)
private abbrev e2115 : Expr := (Expr.pi e2 e2114)
private abbrev e2121 : Expr := (Expr.const 102 [(Level.param 0)])
private abbrev e2138 : Expr := (Expr.app e2121 e5)
private abbrev e2144 : Expr := (Expr.const 107 [(Level.param 0),(Level.param 0),(Level.param 0)])
private abbrev e2145 : Expr := (Expr.app e2144 e7)
private abbrev e2146 : Expr := (Expr.app e2145 e7)
private abbrev e2147 : Expr := (Expr.app e2146 e7)
private abbrev e2148 : Expr := (Expr.pi e2138 e2147)
private abbrev e2149 : Expr := (Expr.pi e2 e2148)
private abbrev e2164 : Expr := (Expr.const 102 [Level.zero])
private abbrev e2165 : Expr := (Expr.app e2164 e1)
private abbrev e1893 : Expr := (Expr.const 79 [Level.zero])
private abbrev e1894 : Expr := (Expr.app e1893 e1)
private abbrev e1908 : Expr := (Expr.const 80 [])
private abbrev e1909 : Expr := (Expr.app e1894 e1908)
private abbrev e1981 : Expr := (Expr.app e1909 e8)
private abbrev e2775 : Expr := (Expr.app e1981 e7)
private abbrev e17 : Expr := (Expr.const 74 [Level.zero])
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e32 : Expr := (Expr.const 75 [])
private abbrev e33 : Expr := (Expr.app e18 e32)
private abbrev e109 : Expr := (Expr.app e33 e8)
private abbrev e665 : Expr := (Expr.app e109 e7)
private abbrev e50 : Expr := (Expr.bvar 4)
private abbrev e1983 : Expr := (Expr.app e1909 e50)
private abbrev e2776 : Expr := (Expr.app e1983 e8)
private abbrev e2777 : Expr := (Expr.pi e665 e2776)
private abbrev e2778 : Expr := (Expr.pi e2775 e2777)
private abbrev e2779 : Expr := (Expr.pi e1 e2778)
private abbrev e2780 : Expr := (Expr.pi e1 e2779)
private abbrev e2781 : Expr := (Expr.pi e1 e2780)
private abbrev e760 : Expr := (Expr.pi e9 e9)
private abbrev e2789 : Expr := (Expr.pi e9 e760)
private abbrev e2790 : Expr := (Expr.const 334 [])
private abbrev e537 : Expr := (Expr.const 31 [Level.zero])
private abbrev e538 : Expr := (Expr.app e537 e1)
private abbrev e683 : Expr := (Expr.natLit 0)
private abbrev e684 : Expr := (Expr.app e538 e683)
private abbrev e555 : Expr := (Expr.const 32 [])
private abbrev e685 : Expr := (Expr.app e555 e683)
private abbrev e686 : Expr := (Expr.app e684 e685)
private abbrev e2836 : Expr := (Expr.app e1909 e686)
private abbrev e2837 : Expr := (Expr.app e2836 e5)
private abbrev e2838 : Expr := (Expr.app e2790 e2837)
private abbrev e2839 : Expr := (Expr.app e33 e5)
private abbrev e2840 : Expr := (Expr.app e2839 e7)
private abbrev e2841 : Expr := (Expr.app e2838 e2840)
private abbrev e2842 : Expr := (Expr.pi e2841 e9)
private abbrev e2843 : Expr := (Expr.app e2836 e7)
private abbrev e2844 : Expr := (Expr.app e2790 e2843)
private abbrev e34 : Expr := (Expr.app e33 e7)
private abbrev e2845 : Expr := (Expr.app e34 e8)
private abbrev e2846 : Expr := (Expr.app e2844 e2845)
private abbrev e2847 : Expr := (Expr.app e2836 e8)
private abbrev e46 : Expr := (Expr.app e33 e45)
private abbrev e2848 : Expr := (Expr.app e46 e50)
private abbrev e2800 : Expr := (Expr.const 335 [])
private abbrev e2849 : Expr := (Expr.app e2836 e50)
private abbrev e2850 : Expr := (Expr.app e2800 e2849)
private abbrev e88 : Expr := (Expr.app e33 e50)
private abbrev e69 : Expr := (Expr.bvar 5)
private abbrev e2851 : Expr := (Expr.app e88 e69)
private abbrev e2852 : Expr := (Expr.app e2850 e2851)
private abbrev e2853 : Expr := (Expr.app e2852 e7)
private abbrev e2854 : Expr := (Expr.app e2853 e5)
private abbrev e2855 : Expr := (Expr.app e45 e2854)
private abbrev e2856 : Expr := (Expr.pi e2848 e2855)
private abbrev e2857 : Expr := (Expr.pi e2847 e2856)
private abbrev e90 : Expr := (Expr.app e8 e7)
private abbrev e2858 : Expr := (Expr.pi e2857 e90)
private abbrev e2859 : Expr := (Expr.pi e2846 e2858)
private abbrev e2860 : Expr := (Expr.pi e2842 e2859)
private abbrev e2861 : Expr := (Expr.pi e1 e2860)
private abbrev e2862 : Expr := (Expr.pi e1 e2861)
private abbrev e3399 : Expr := (Expr.const 110 [Level.zero,Level.zero,Level.zero])
private abbrev e3400 : Expr := (Expr.app e3399 e1)
private abbrev e3401 : Expr := (Expr.app e3400 e1)
private abbrev e3402 : Expr := (Expr.app e3401 e1)
private abbrev e3403 : Expr := (Expr.const 111 [Level.zero])
private abbrev e3404 : Expr := (Expr.app e3403 e1)
private abbrev e3405 : Expr := (Expr.const 106 [])
private abbrev e3406 : Expr := (Expr.app e3404 e3405)
private abbrev e3407 : Expr := (Expr.app e3402 e3406)
private abbrev e3425 : Expr := (Expr.app e3407 e45)
private abbrev e3486 : Expr := (Expr.app e3425 e8)
private abbrev e3487 : Expr := (Expr.app e1909 e3486)
private abbrev e3488 : Expr := (Expr.app e3487 e45)
private abbrev e3489 : Expr := (Expr.pi e2843 e3488)
private abbrev e3490 : Expr := (Expr.pi e2843 e3489)
private abbrev e3491 : Expr := (Expr.pi e1 e3490)
private abbrev e3492 : Expr := (Expr.pi e1 e3491)
private abbrev e258 : Expr := (Expr.lam e256 e5)
private abbrev e4977 : Expr := (Expr.app e19 e5)
private abbrev e4978 : Expr := (Expr.pi e4977 e11)
private abbrev e4979 : Expr := (Expr.pi e0 e4978)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e4980 : Expr := (Expr.pi e20 e29)
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e4972 : Expr := (Expr.fvar 1 e1)
private abbrev e5303 : Expr := (Expr.sort (Level.succ (Level.succ Level.zero)))
private abbrev e5304 : Expr := (Expr.lam e5303 e5)
private abbrev e5280 : Expr := (Expr.const 81 [(Level.succ (Level.succ Level.zero))])
private abbrev e5305 : Expr := (Expr.app e5304 e0)
private abbrev e5281 : Expr := (Expr.app e5280 e0)
private abbrev e5315 : Expr := (Expr.app e541 e7)
private abbrev e5316 : Expr := (Expr.app e5315 e5)
private abbrev e5317 : Expr := (Expr.pi e5316 e8)
private abbrev e5318 : Expr := (Expr.pi e1 e5317)
private abbrev e5319 : Expr := (Expr.pi e0 e5318)
private abbrev e5320 : Expr := (Expr.pi e543 e1)
private abbrev e5321 : Expr := (Expr.pi e1 e5320)
private abbrev e6030 : Expr := (Expr.app e542 e683)
private abbrev e6031 : Expr := (Expr.pi e6030 e1)
private abbrev e11438 : Expr := (Expr.app e1895 e5)
private abbrev e11439 : Expr := (Expr.pi e11438 e11)
private abbrev e11440 : Expr := (Expr.pi e0 e11439)
private abbrev e11441 : Expr := (Expr.pi e1896 e29)
private abbrev e12559 : Expr := (Expr.app e33 e4972)
private abbrev e15980 : Expr := (Expr.app e2836 e4972)
private abbrev e15981 : Expr := (Expr.app e2790 e15980)
private abbrev e15982 : Expr := (Expr.app e12559 e4964)
private abbrev e15983 : Expr := (Expr.app e15981 e15982)
private abbrev e18998 : Expr := (Expr.const 107 [Level.zero,Level.zero,Level.zero])
private abbrev e18999 : Expr := (Expr.app e18998 e8)
private abbrev e19000 : Expr := (Expr.app e18999 e7)
private abbrev e19001 : Expr := (Expr.app e19000 e5)
private abbrev e19002 : Expr := (Expr.pi e19001 e271)
private abbrev e19003 : Expr := (Expr.pi e5281 e19002)
private abbrev e19004 : Expr := (Expr.pi e0 e19003)
private abbrev e19005 : Expr := (Expr.pi e0 e19004)
private abbrev e19006 : Expr := (Expr.app e18998 e1)
private abbrev e19007 : Expr := (Expr.app e19006 e7)
private abbrev e19008 : Expr := (Expr.app e19007 e5)
private abbrev e5293 : Expr := (Expr.pi e1 e270)
private abbrev e19009 : Expr := (Expr.pi e19008 e5293)
private abbrev e19010 : Expr := (Expr.pi e5281 e19009)
private abbrev e19011 : Expr := (Expr.pi e0 e19010)
private abbrev e19012 : Expr := (Expr.app e19006 e1)
private abbrev e19013 : Expr := (Expr.app e19012 e5)
private abbrev e5299 : Expr := (Expr.pi e1 e45)
private abbrev e5300 : Expr := (Expr.pi e1 e5299)
private abbrev e19014 : Expr := (Expr.pi e19013 e5300)
private abbrev e19015 : Expr := (Expr.pi e5281 e19014)
private abbrev e19016 : Expr := (Expr.app e19012 e1)
private abbrev e36 : Expr := (Expr.pi e1 e1)
private abbrev e334 : Expr := (Expr.pi e1 e36)
private abbrev e19017 : Expr := (Expr.pi e19016 e334)
private abbrev e19018 : Expr := (Expr.app e2164 e5)
private abbrev e19019 : Expr := (Expr.app e18998 e7)
private abbrev e19020 : Expr := (Expr.app e19019 e7)
private abbrev e19021 : Expr := (Expr.app e19020 e7)
private abbrev e19022 : Expr := (Expr.pi e19018 e19021)
private abbrev e19023 : Expr := (Expr.pi e0 e19022)
private abbrev e19024 : Expr := (Expr.pi e2165 e19016)
private abbrev e18990 : Expr := (Expr.app e3407 e4964)
private abbrev e18995 : Expr := (Expr.app e18990 e4972)
private abbrev e20166 : Expr := (Expr.app e1909 e18995)
private abbrev e20167 : Expr := (Expr.app e20166 e4964)
private abbrev e20506 : Expr := (Expr.pi e15983 e20167)
private abbrev e15995 : Expr := (Expr.fvar 2 e15983)
private abbrev e15963 : Expr := (Expr.app e2839 e4964)
private abbrev e15964 : Expr := (Expr.app e2838 e15963)
private abbrev e20501 : Expr := (Expr.app e18990 e7)
private abbrev e20502 : Expr := (Expr.app e1909 e20501)
private abbrev e20503 : Expr := (Expr.app e20502 e4964)
private abbrev e20504 : Expr := (Expr.pi e15964 e20503)
private abbrev e20505 : Expr := (Expr.pi e1 e20504)
private abbrev e3415 : Expr := (Expr.app e3407 e8)
private abbrev e3566 : Expr := (Expr.app e3415 e7)
private abbrev e3567 : Expr := (Expr.app e1909 e3566)
private abbrev e3568 : Expr := (Expr.app e3567 e8)
private abbrev e3569 : Expr := (Expr.pi e2841 e3568)
private abbrev e3570 : Expr := (Expr.pi e1 e3569)
private abbrev e3571 : Expr := (Expr.pi e1 e3570)
private abbrev e3572 : Expr := (Expr.const 999 [])
private abbrev e15965 : Expr := (Expr.pi e15964 e9)
private abbrev e15966 : Expr := (Expr.app e34 e4964)
private abbrev e15967 : Expr := (Expr.app e2844 e15966)
private abbrev e15968 : Expr := (Expr.app e46 e4964)
private abbrev e15969 : Expr := (Expr.app e88 e4964)
private abbrev e15970 : Expr := (Expr.app e2850 e15969)
private abbrev e15971 : Expr := (Expr.app e15970 e7)
private abbrev e15972 : Expr := (Expr.app e15971 e5)
private abbrev e15973 : Expr := (Expr.app e45 e15972)
private abbrev e15974 : Expr := (Expr.pi e15968 e15973)
private abbrev e15975 : Expr := (Expr.pi e2847 e15974)
private abbrev e15976 : Expr := (Expr.pi e15975 e90)
private abbrev e15977 : Expr := (Expr.pi e15967 e15976)
private abbrev e15978 : Expr := (Expr.pi e15965 e15977)
private abbrev e15979 : Expr := (Expr.pi e1 e15978)
private abbrev e20507 : Expr := (Expr.app e3572 e4964)
private abbrev e15984 : Expr := (Expr.pi e15983 e9)
private abbrev e15985 : Expr := (Expr.app e2800 e15980)
private abbrev e15986 : Expr := (Expr.app e15985 e15982)
private abbrev e15987 : Expr := (Expr.app e15986 e7)
private abbrev e15988 : Expr := (Expr.app e15987 e5)
private abbrev e15989 : Expr := (Expr.app e45 e15988)
private abbrev e15990 : Expr := (Expr.pi e15982 e15989)
private abbrev e15991 : Expr := (Expr.pi e15980 e15990)
private abbrev e15992 : Expr := (Expr.pi e15991 e90)
private abbrev e15993 : Expr := (Expr.pi e15983 e15992)
private abbrev e15994 : Expr := (Expr.pi e15984 e15993)
private abbrev e20525 : Expr := (Expr.app e20507 e4972)
private abbrev e20526 : Expr := (Expr.lam e15983 e20167)
private abbrev e20542 : Expr := (Expr.app e20526 e15988)
private abbrev e20543 : Expr := (Expr.pi e15982 e20542)
private abbrev e20544 : Expr := (Expr.pi e15980 e20543)
private abbrev e20545 : Expr := (Expr.app e20526 e7)
private abbrev e20546 : Expr := (Expr.pi e20544 e20545)
private abbrev e20547 : Expr := (Expr.pi e15983 e20546)
private abbrev e20527 : Expr := (Expr.app e20525 e20526)
private abbrev e20548 : Expr := (Expr.app e20526 e15995)
private abbrev e20549 : Expr := (Expr.pi e20544 e20548)
private abbrev e20540 : Expr := (Expr.app e20527 e15995)
private abbrev e3579 : Expr := (Expr.const 983 [])
private abbrev e16117 : Expr := (Expr.app e2836 e4964)
private abbrev e20160 : Expr := (Expr.app e18990 e8)
private abbrev e20161 : Expr := (Expr.app e1909 e20160)
private abbrev e20162 : Expr := (Expr.app e20161 e4964)
private abbrev e20163 : Expr := (Expr.pi e2843 e20162)
private abbrev e20164 : Expr := (Expr.pi e16117 e20163)
private abbrev e20165 : Expr := (Expr.pi e1 e20164)
private abbrev e20513 : Expr := (Expr.app e3579 e4964)
private abbrev e20168 : Expr := (Expr.pi e15980 e20167)
private abbrev e20169 : Expr := (Expr.pi e16117 e20168)
private abbrev e20529 : Expr := (Expr.app e20513 e4972)
private abbrev e3582 : Expr := (Expr.const 980 [])
private abbrev e20559 : Expr := (Expr.pi e665 e2847)
private abbrev e20560 : Expr := (Expr.pi e2843 e20559)
private abbrev e20561 : Expr := (Expr.pi e1 e20560)
private abbrev e20562 : Expr := (Expr.pi e1 e20561)
private abbrev e3583 : Expr := (Expr.app e3582 e686)
private abbrev e12560 : Expr := (Expr.app e12559 e7)
private abbrev e20563 : Expr := (Expr.pi e12560 e2847)
private abbrev e20564 : Expr := (Expr.pi e15980 e20563)
private abbrev e20565 : Expr := (Expr.pi e1 e20564)
private abbrev e20530 : Expr := (Expr.app e3583 e4972)
private abbrev e20566 : Expr := (Expr.pi e15982 e16117)
private abbrev e20567 : Expr := (Expr.pi e15980 e20566)
private abbrev e20531 : Expr := (Expr.app e20530 e4964)
private abbrev e16123 : Expr := (Expr.fvar 2 e15980)
private abbrev e20550 : Expr := (Expr.app e20531 e16123)
private abbrev e20555 : Expr := (Expr.fvar 3 e15982)
private abbrev e20556 : Expr := (Expr.app e20550 e20555)
private abbrev e20557 : Expr := (Expr.app e20529 e20556)
private abbrev e20558 : Expr := (Expr.app e20557 e16123)
private abbrev e20568 : Expr := (Expr.pi e15982 e20167)
private abbrev e20551 : Expr := (Expr.app e20550 e5)
private abbrev e20552 : Expr := (Expr.app e20529 e20551)
private abbrev e20553 : Expr := (Expr.app e20552 e16123)
private abbrev e20554 : Expr := (Expr.lam e15982 e20553)
private abbrev e20569 : Expr := (Expr.pi e15980 e20568)
private abbrev e20532 : Expr := (Expr.app e20531 e7)
private abbrev e20533 : Expr := (Expr.app e20532 e5)
private abbrev e20534 : Expr := (Expr.app e20529 e20533)
private abbrev e20535 : Expr := (Expr.app e20534 e7)
private abbrev e20536 : Expr := (Expr.lam e15982 e20535)
private abbrev e20537 : Expr := (Expr.lam e15980 e20536)
private abbrev e20570 : Expr := (Expr.app e15986 e16123)
private abbrev e20574 : Expr := (Expr.app e20570 e20555)
private abbrev e20575 : Expr := (Expr.app e20526 e20574)
private abbrev e20571 : Expr := (Expr.app e20570 e5)
private abbrev e20572 : Expr := (Expr.app e20526 e20571)
private abbrev e20573 : Expr := (Expr.pi e15982 e20572)
private abbrev e20541 : Expr := (Expr.app e20540 e20537)
private abbrev e20576 : Expr := (Expr.app e20526 e5)
private abbrev e20577 : Expr := (Expr.pi e15983 e20576)
private abbrev e20528 : Expr := (Expr.app e20527 e5)
private abbrev e20538 : Expr := (Expr.app e20528 e20537)
private abbrev e20539 : Expr := (Expr.lam e15983 e20538)
private abbrev e20509 : Expr := (Expr.lam e15967 e20162)
private abbrev e20578 : Expr := (Expr.app e20509 e5)
private abbrev e20579 : Expr := (Expr.pi e15964 e20578)
private abbrev e20580 : Expr := (Expr.pi e1 e20579)
private abbrev e20508 : Expr := (Expr.app e20507 e7)
private abbrev e20510 : Expr := (Expr.app e20508 e20509)
private abbrev e20511 : Expr := (Expr.app e20510 e5)
private abbrev e20512 : Expr := (Expr.app e109 e4964)
private abbrev e20514 : Expr := (Expr.app e20513 e45)
private abbrev e3584 : Expr := (Expr.app e3583 e45)
private abbrev e20515 : Expr := (Expr.app e3584 e4964)
private abbrev e20516 : Expr := (Expr.app e20515 e7)
private abbrev e20517 : Expr := (Expr.app e20516 e5)
private abbrev e20518 : Expr := (Expr.app e20514 e20517)
private abbrev e20519 : Expr := (Expr.app e20518 e7)
private abbrev e20520 : Expr := (Expr.lam e20512 e20519)
private abbrev e20521 : Expr := (Expr.lam e2843 e20520)
private abbrev e20522 : Expr := (Expr.app e20511 e20521)
private abbrev e20523 : Expr := (Expr.lam e15964 e20522)
private abbrev e20524 : Expr := (Expr.lam e1 e20523)
private abbrev e3575 : Expr := (Expr.lam e2846 e3488)
private abbrev e20581 : Expr := (Expr.app e3575 e5)
private abbrev e20582 : Expr := (Expr.pi e2841 e20581)
private abbrev e20583 : Expr := (Expr.pi e1 e20582)
private abbrev e20584 : Expr := (Expr.pi e1 e20583)
private abbrev e3573 : Expr := (Expr.app e3572 e8)
private abbrev e3574 : Expr := (Expr.app e3573 e7)
private abbrev e3576 : Expr := (Expr.app e3574 e3575)
private abbrev e3577 : Expr := (Expr.app e3576 e5)
private abbrev e3578 : Expr := (Expr.app e109 e45)
private abbrev e3580 : Expr := (Expr.app e3579 e50)
private abbrev e3581 : Expr := (Expr.app e3580 e45)
private abbrev e3585 : Expr := (Expr.app e3584 e50)
private abbrev e3586 : Expr := (Expr.app e3585 e7)
private abbrev e3587 : Expr := (Expr.app e3586 e5)
private abbrev e3588 : Expr := (Expr.app e3581 e3587)
private abbrev e3589 : Expr := (Expr.app e3588 e7)
private abbrev e3590 : Expr := (Expr.lam e3578 e3589)
private abbrev e3591 : Expr := (Expr.lam e2843 e3590)
private abbrev e3592 : Expr := (Expr.app e3577 e3591)
private abbrev e3593 : Expr := (Expr.lam e2841 e3592)
private abbrev e3594 : Expr := (Expr.lam e1 e3593)
private abbrev e3595 : Expr := (Expr.lam e1 e3594)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 74 1 e13 0
  c4 : G.1.constType 75 0 e20 0
  c17 : G.1.constType 81 1 e257 0
  c38 : G.1.constType 31 1 e532 0
  c40 : G.1.constType 32 0 e544 0
  c96 : G.1.constType 79 1 e1889 0
  c98 : G.1.constType 80 0 e1896 0
  c108 : G.1.constType 110 3 e2115 0
  c113 : G.1.constType 111 1 e2149 0
  c114 : G.1.constType 106 0 e2165 0
  c122 : G.1.constType 980 0 e2781 0
  c123 : G.1.constType 334 0 e2789 0
  c127 : G.1.constType 999 0 e2862 0
  c147 : G.1.constType 983 0 e3492 0
  v17 : G.1.constValue 81 e258 0
  plain17 : G.1.natOpClass 81 = 0
  elim17 : G.1.eliminator 81 = false
  plain96 : G.1.natOpClass 79 = 0
  elim96 : G.1.eliminator 79 = false
  nat : Core.NatSlots G.1
  natAddr : G.1.natAddress 0 = true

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

private theorem h59 (s : Reads G) : Core.Check G.1 G.2 e4972 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h924 (s : Reads G) : Core.Red G.1 G.2 e5280 e5304 :=
  baseFull (.red_delta 81 1 0 [(Level.succ (Level.succ Level.zero))] e258 e257 e5304 rfl s.plain17 s.elim17 s.v17 s.c17 (by lv) ⟨by decide, by decide⟩)

private theorem h925 (s : Reads G) : Core.Red G.1 G.2 e5281 e5305 :=
  baseFull (.red_app e5280 e5304 e0 (h924 s) ⟨by decide, by decide⟩)

private theorem h928 (s : Reads G) : Core.Red G.1 G.2 e5305 e0 :=
  baseFull (.red_beta e5303 e5 e0 e0 (by exact plugCorrect [e0] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h931 (s : Reads G) : Core.DefEq G.1 G.2 e5305 e0 true :=
  baseFull (.defeq_red e5305 e0 e0 true true false (h928 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e0 [] (Spine.spine_head e0 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h932 (s : Reads G) : Core.DefEq G.1 G.2 e5281 e0 true :=
  baseFull (.defeq_red e5281 e5305 e0 true true true (h925 s) (fun _ => h931 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h933 (s : Reads G) : Core.DefEq G.1 G.2 e0 e5281 true :=
  baseFull (.defeq_symm e0 e5281 true true (h932 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h977 (s : Reads G) : Core.Check G.1 G.2 e537 e5319 :=
  baseFull (.check_const 31 1 0 [Level.zero] e532 e5319 rfl s.c38 (by lv) ⟨by decide, by decide⟩)

private theorem h984 (s : Reads G) : Core.Check G.1 G.2 e538 e5321 :=
  baseFull (.check_app e537 e1 e5319 e0 e5318 e0 e5321 (h977 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e5318 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h994 (s : Reads G) : Core.Check G.1 G.2 e555 e544 :=
  baseFull (.check_const 32 0 0 [] e544 e544 rfl s.c40 (by lv) ⟨by decide, by decide⟩)

private theorem h2677 (s : Reads G) : Core.Check G.1 G.2 e683 e1 :=
  baseFull (.check_nat 0 0 0 e0 (by unfold natBounded; decide) s.natAddr s.c1 s.nat ⟨by decide, by decide⟩)

private theorem h2682 (s : Reads G) : Core.Check G.1 G.2 e684 e6031 :=
  baseFull (.check_app e538 e683 e5321 e1 e5320 e1 e6031 (h984 s) (.inl rfl) (h2677 s) (fun h => (h rfl).elim) (by exact plugCorrect [e683] rfl e5320 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2683 (s : Reads G) : Core.Check G.1 G.2 e685 e6030 :=
  baseFull (.check_app e555 e683 e544 e1 e543 e1 e6030 (h994 s) (.inl rfl) (h2677 s) (fun h => (h rfl).elim) (by exact plugCorrect [e683] rfl e543 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2685 (s : Reads G) : Core.Check G.1 G.2 e686 e1 :=
  baseFull (.check_app e684 e685 e6031 e6030 e1 e6030 e1 (h2682 s) (.inl rfl) (h2683 s) (fun h => (h rfl).elim) (by exact plugCorrect [e685] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16696 (s : Reads G) : Core.Check G.1 G.2 e1893 e11440 :=
  baseFull (.check_const 79 1 0 [Level.zero] e1889 e11440 rfl s.c96 (by lv) ⟨by decide, by decide⟩)

private theorem h16700 (s : Reads G) : Core.Check G.1 G.2 e1894 e11441 :=
  baseFull (.check_app e1893 e1 e11440 e0 e11439 e0 e11441 (h16696 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e11439 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16702 (s : Reads G) : Core.Check G.1 G.2 e1908 e1896 :=
  baseFull (.check_const 80 0 0 [] e1896 e1896 rfl s.c98 (by lv) ⟨by decide, by decide⟩)

private theorem h16704 (s : Reads G) : Core.Check G.1 G.2 e1909 e29 :=
  baseFull (.check_app e1894 e1908 e11441 e1896 e29 e1896 e29 (h16700 s) (.inl rfl) (h16702 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1908] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20643 (s : Reads G) : Core.Check G.1 G.2 e12559 e28 :=
  baseFull (.check_app e33 e4972 e29 e1 e28 e1 e28 (h55 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28539 (s : Reads G) : Core.Check G.1 G.2 e2790 e2789 :=
  baseFull (.check_const 334 0 0 [] e2789 e2789 rfl s.c123 (by lv) ⟨by decide, by decide⟩)

private theorem h29431 (s : Reads G) : Core.Check G.1 G.2 e2836 e28 :=
  baseFull (.check_app e1909 e686 e29 e1 e28 e1 e28 (h16704 s) (.inl rfl) (h2685 s) (fun h => (h rfl).elim) (by exact plugCorrect [e686] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29432 (s : Reads G) : Core.Check G.1 G.2 e15980 e9 :=
  baseFull (.check_app e2836 e4972 e28 e1 e9 e1 e9 (h29431 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29434 (s : Reads G) : Core.Check G.1 G.2 e15981 e760 :=
  baseFull (.check_app e2790 e15980 e2789 e9 e760 e9 e760 (h28539 s) (.inl rfl) (h29432 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15980] rfl e760 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29435 (s : Reads G) : Core.Check G.1 G.2 e15982 e9 :=
  baseFull (.check_app e12559 e4964 e28 e1 e9 e1 e9 (h20643 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29437 (s : Reads G) : Core.Check G.1 G.2 e15983 e9 :=
  baseFull (.check_app e15981 e15982 e760 e9 e9 e9 e9 (h29434 s) (.inl rfl) (h29435 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15982] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37261 (s : Reads G) : Core.Check G.1 G.2 e3399 e19005 :=
  baseFull (.check_const 110 3 0 [Level.zero,Level.zero,Level.zero] e2115 e19005 rfl s.c108 (by lv) ⟨by decide, by decide⟩)

private theorem h37269 (s : Reads G) : Core.Check G.1 G.2 e3400 e19011 :=
  baseFull (.check_app e3399 e1 e19005 e0 e19004 e0 e19011 (h37261 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e19004 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37275 (s : Reads G) : Core.Check G.1 G.2 e3401 e19015 :=
  baseFull (.check_app e3400 e1 e19011 e0 e19010 e0 e19015 (h37269 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e19010 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37279 (s : Reads G) : Core.Check G.1 G.2 e3402 e19017 :=
  baseFull (.check_app e3401 e1 e19015 e5281 e19014 e0 e19017 (h37275 s) (.inl rfl) (h1 s) (fun _ => h933 s) (by exact plugCorrect [e1] rfl e19014 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37287 (s : Reads G) : Core.Check G.1 G.2 e3403 e19023 :=
  baseFull (.check_const 111 1 0 [Level.zero] e2149 e19023 rfl s.c113 (by lv) ⟨by decide, by decide⟩)

private theorem h37295 (s : Reads G) : Core.Check G.1 G.2 e3404 e19024 :=
  baseFull (.check_app e3403 e1 e19023 e0 e19022 e0 e19024 (h37287 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e19022 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37297 (s : Reads G) : Core.Check G.1 G.2 e3405 e2165 :=
  baseFull (.check_const 106 0 0 [] e2165 e2165 rfl s.c114 (by lv) ⟨by decide, by decide⟩)

private theorem h37299 (s : Reads G) : Core.Check G.1 G.2 e3406 e19016 :=
  baseFull (.check_app e3404 e3405 e19024 e2165 e19016 e2165 e19016 (h37295 s) (.inl rfl) (h37297 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3405] rfl e19016 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37301 (s : Reads G) : Core.Check G.1 G.2 e3407 e334 :=
  baseFull (.check_app e3402 e3406 e19017 e19016 e334 e19016 e334 (h37279 s) (.inl rfl) (h37299 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3406] rfl e334 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37302 (s : Reads G) : Core.Check G.1 G.2 e18990 e36 :=
  baseFull (.check_app e3407 e4964 e334 e1 e36 e1 e36 (h37301 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e36 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37303 (s : Reads G) : Core.Check G.1 G.2 e18995 e1 :=
  baseFull (.check_app e18990 e4972 e36 e1 e1 e1 e1 (h37302 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40139 (s : Reads G) : Core.Check G.1 G.2 e20166 e28 :=
  baseFull (.check_app e1909 e18995 e29 e1 e28 e1 e28 (h16704 s) (.inl rfl) (h37303 s) (fun h => (h rfl).elim) (by exact plugCorrect [e18995] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40140 (s : Reads G) : Core.Check G.1 G.2 e20167 e9 :=
  baseFull (.check_app e20166 e4964 e28 e1 e9 e1 e9 (h40139 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41024 (s : Reads G) : Core.Check G.1 G.2 e20506 e9 :=
  baseFull (.check_pi e15983 e20167 e20167 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e15995] rfl e20167 0 (by decide)) (h29437 s) (.inl rfl) (h40140 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h41025 (s : Reads G) : Core.Check G.1 G.2 e20505 e9 :=
  baseFull (.check_pi e1 e20504 e20506 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4972] rfl e20504 0 (by decide)) (h1 s) (.inl rfl) (h41024 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h41026 (s : Reads G) : Core.Check G.1 G.2 e3571 e9 :=
  baseFull (.check_pi e1 e3570 e20505 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4964] rfl e3570 0 (by decide)) (h1 s) (.inl rfl) (h41025 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h41075 (s : Reads G) : Core.Check G.1 G.2 e3572 e2862 :=
  baseFull (.check_const 999 0 0 [] e2862 e2862 rfl s.c127 (by lv) ⟨by decide, by decide⟩)

private theorem h41076 (s : Reads G) : Core.Check G.1 G.2 e20507 e15979 :=
  baseFull (.check_app e3572 e4964 e2862 e1 e2861 e1 e15979 (h41075 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e2861 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41077 (s : Reads G) : Core.Check G.1 G.2 e20525 e15994 :=
  baseFull (.check_app e20507 e4972 e15979 e1 e15978 e1 e15994 (h41076 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e15978 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41079 (s : Reads G) : Core.Check G.1 G.2 e20526 e15984 :=
  baseFull (.check_lam e15983 e20167 e20167 e9 e9 e9 2 Level.zero (by decide) (by exact plugCorrect [e15995] rfl e20167 0 (by decide)) (h29437 s) (.inl rfl) (h40140 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h41094 (s : Reads G) : Core.Check G.1 G.2 e20527 e20547 :=
  baseFull (.check_app e20525 e20526 e15994 e15984 e15993 e15984 e20547 (h41077 s) (.inl rfl) (h41079 s) (fun h => (h rfl).elim) (by exact plugCorrect [e20526] rfl e15993 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41095 (s : Reads G) : Core.Check G.1 G.2 e15995 e15983 :=
  baseFull (.check_fvar 2 e15983 ⟨by decide, by decide⟩)

private theorem h41101 (s : Reads G) : Core.Check G.1 G.2 e20540 e20549 :=
  baseFull (.check_app e20527 e15995 e20547 e15983 e20546 e15983 e20549 (h41094 s) (.inl rfl) (h41095 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15995] rfl e20546 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41122 (s : Reads G) : Core.Check G.1 G.2 e3579 e3492 :=
  baseFull (.check_const 983 0 0 [] e3492 e3492 rfl s.c147 (by lv) ⟨by decide, by decide⟩)

private theorem h41123 (s : Reads G) : Core.Check G.1 G.2 e20513 e20165 :=
  baseFull (.check_app e3579 e4964 e3492 e1 e3491 e1 e20165 (h41122 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e3491 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41124 (s : Reads G) : Core.Check G.1 G.2 e20529 e20169 :=
  baseFull (.check_app e20513 e4972 e20165 e1 e20164 e1 e20169 (h41123 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e20164 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41126 (s : Reads G) : Core.Check G.1 G.2 e3582 e2781 :=
  baseFull (.check_const 980 0 0 [] e2781 e2781 rfl s.c122 (by lv) ⟨by decide, by decide⟩)

private theorem h41141 (s : Reads G) : Core.Check G.1 G.2 e3583 e20562 :=
  baseFull (.check_app e3582 e686 e2781 e1 e2780 e1 e20562 (h41126 s) (.inl rfl) (h2685 s) (fun h => (h rfl).elim) (by exact plugCorrect [e686] rfl e2780 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41146 (s : Reads G) : Core.Check G.1 G.2 e20530 e20565 :=
  baseFull (.check_app e3583 e4972 e20562 e1 e20561 e1 e20565 (h41141 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e20561 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41154 (s : Reads G) : Core.Check G.1 G.2 e20531 e20567 :=
  baseFull (.check_app e20530 e4964 e20565 e1 e20564 e1 e20567 (h41146 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e20564 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41155 (s : Reads G) : Core.Check G.1 G.2 e16123 e15980 :=
  baseFull (.check_fvar 2 e15980 ⟨by decide, by decide⟩)

private theorem h41157 (s : Reads G) : Core.Check G.1 G.2 e20550 e20566 :=
  baseFull (.check_app e20531 e16123 e20567 e15980 e20566 e15980 e20566 (h41154 s) (.inl rfl) (h41155 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16123] rfl e20566 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41158 (s : Reads G) : Core.Check G.1 G.2 e20555 e15982 :=
  baseFull (.check_fvar 3 e15982 ⟨by decide, by decide⟩)

private theorem h41160 (s : Reads G) : Core.Check G.1 G.2 e20556 e16117 :=
  baseFull (.check_app e20550 e20555 e20566 e15982 e16117 e15982 e16117 (h41157 s) (.inl rfl) (h41158 s) (fun h => (h rfl).elim) (by exact plugCorrect [e20555] rfl e16117 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41162 (s : Reads G) : Core.Check G.1 G.2 e20557 e20168 :=
  baseFull (.check_app e20529 e20556 e20169 e16117 e20168 e16117 e20168 (h41124 s) (.inl rfl) (h41160 s) (fun h => (h rfl).elim) (by exact plugCorrect [e20556] rfl e20168 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41163 (s : Reads G) : Core.Check G.1 G.2 e20558 e20167 :=
  baseFull (.check_app e20557 e16123 e20168 e15980 e20167 e15980 e20167 (h41162 s) (.inl rfl) (h41155 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16123] rfl e20167 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41165 (s : Reads G) : Core.Check G.1 G.2 e20554 e20568 :=
  baseFull (.check_lam e15982 e20553 e20558 e20167 e20167 e9 3 Level.zero (by decide) (by exact plugCorrect [e20555] rfl e20553 0 (by decide)) (h29435 s) (.inl rfl) (h41163 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h41167 (s : Reads G) : Core.Check G.1 G.2 e20537 e20569 :=
  baseFull (.check_lam e15980 e20536 e20554 e20568 e20568 e9 2 Level.zero (by decide) (by exact plugCorrect [e16123] rfl e20536 0 (by decide)) (h29432 s) (.inl rfl) (h41165 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h41181 (s : Reads G) : Core.Red G.1 G.2 e20575 e20167 :=
  baseFull (.red_beta e15983 e20167 e20574 e20167 (by exact plugCorrect [e20574] rfl e20167 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41182 (s : Reads G) : Core.DefEq G.1 G.2 e20575 e20167 true :=
  baseFull (.defeq_red e20575 e20167 e20167 true true false (h41181 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 79 [Level.zero] [e1,e1908,e18995,e4964]) s.elim96 s.plain96) ⟨by decide, by decide,.inr rfl⟩)

private theorem h41183 (s : Reads G) : Core.DefEq G.1 G.2 e20167 e20575 true :=
  baseFull (.defeq_symm e20167 e20575 true true (h41182 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h41184 (s : Reads G) : Core.DefEq G.1 G.2 e20568 e20573 true :=
  baseFull (.defeq_pi e15982 e15982 e20167 e20572 e20167 e20575 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e20555] rfl e20167 0 (by decide)) (by exact plugCorrect [e20555] rfl e20572 0 (by decide)) (fun _ => h41183 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h41185 (s : Reads G) : Core.DefEq G.1 G.2 e20569 e20544 true :=
  baseFull (.defeq_pi e15980 e15980 e20568 e20543 e20568 e20573 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e16123] rfl e20568 0 (by decide)) (by exact plugCorrect [e16123] rfl e20543 0 (by decide)) (fun _ => h41184 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h41187 (s : Reads G) : Core.Check G.1 G.2 e20541 e20548 :=
  baseFull (.check_app e20540 e20537 e20549 e20544 e20548 e20569 e20548 (h41101 s) (.inl rfl) (h41167 s) (fun _ => h41185 s) (by exact plugCorrect [e20537] rfl e20548 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41191 (s : Reads G) : Core.Check G.1 G.2 e20539 e20577 :=
  baseFull (.check_lam e15983 e20538 e20541 e20548 e20576 e9 2 Level.zero (by decide) (by exact plugCorrect [e15995] rfl e20538 0 (by decide)) (h29437 s) (.inl rfl) (h41187 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h41199 (s : Reads G) : Core.Check G.1 G.2 e20524 e20580 :=
  baseFull (.check_lam e1 e20523 e20539 e20577 e20579 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e20523 0 (by decide)) (h1 s) (.inl rfl) (h41191 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h41207 (s : Reads G) : Core.Check G.1 G.2 e3595 e20584 :=
  baseFull (.check_lam e1 e3594 e20524 e20580 e20583 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3594 0 (by decide)) (h1 s) (.inl rfl) (h41199 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h41215 (s : Reads G) : Core.Red G.1 G.2 e20548 e20167 :=
  baseFull (.red_beta e15983 e20167 e15995 e20167 (by exact plugCorrect [e15995] rfl e20167 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41216 (s : Reads G) : Core.DefEq G.1 G.2 e20548 e20167 true :=
  baseFull (.defeq_red e20548 e20167 e20167 true true false (h41215 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 79 [Level.zero] [e1,e1908,e18995,e4964]) s.elim96 s.plain96) ⟨by decide, by decide,.inr rfl⟩)

private theorem h41217 (s : Reads G) : Core.DefEq G.1 G.2 e20577 e20506 true :=
  baseFull (.defeq_pi e15983 e15983 e20576 e20167 e20548 e20167 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e15995] rfl e20576 0 (by decide)) (by exact plugCorrect [e15995] rfl e20167 0 (by decide)) (fun _ => h41216 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h41218 (s : Reads G) : Core.DefEq G.1 G.2 e20580 e20505 true :=
  baseFull (.defeq_pi e1 e1 e20579 e20504 e20577 e20506 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4972] rfl e20579 0 (by decide)) (by exact plugCorrect [e4972] rfl e20504 0 (by decide)) (fun _ => h41217 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h41219 (s : Reads G) : Core.DefEq G.1 G.2 e20584 e3571 true :=
  baseFull (.defeq_pi e1 e1 e20583 e3570 e20580 e20505 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e20583 0 (by decide)) (by exact plugCorrect [e4964] rfl e3570 0 (by decide)) (fun _ => h41218 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e3571
def declValue : Expr := e3595
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "div_rec_lemma"),0,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h41026 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h41207 s,.inr (relax (h41219 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 334 => (ConLeche.Name.str .anonymous "And")
  | 110 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "HSub") "hSub")
  | 74 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LE") "le")
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 980 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "lt_of_lt_of_le")
  | 983 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "sub_lt")
  | 31 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "OfNat") "ofNat")
  | 999 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "div_rec_lemma") "match_1_1")
  | 111 => (ConLeche.Name.str .anonymous "instHSub")
  | 75 => (ConLeche.Name.str .anonymous "instLENat")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | 32 => (ConLeche.Name.str .anonymous "instOfNatNat")
  | 106 => (ConLeche.Name.str .anonymous "instSubNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .thmDecl cv v => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 979).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 979)) := by decide

end VLean.TermAdmission.NatProofNatDiv_rec_lemma
