/- The exported Nat.le.below family, including its dependent second index.
   The four type checks replay recorded rows. The recursive family certificate
   independently checks the openings, erasure, recursion and both equations. -/
import Proof.TermAdmission.NatDivisionLtSuccReal
import Proof.TermAdmission.NatReflectsReduction
import Proof.TermAdmission.NatLeWitness
import Spec.ArithmeticCertificate.Data

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatLeBelowTyping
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
private abbrev e2434 : Expr := (Expr.fvar 1 e51)
private abbrev e2818 : Expr := (Expr.fvar 3 e51)
private abbrev e2823 : Expr := (Expr.app e57 e2818)
private abbrev e3013 : Expr := (Expr.fvar 2 e51)
private abbrev e3028 : Expr := (Expr.app e57 e3013)
private abbrev e2423 : Expr := (Expr.fvar 0 e51)
private abbrev e4765 : Expr := (Expr.app e720 e2423)
private abbrev e4775 : Expr := (Expr.app e4765 e2434)
private abbrev e4920 : Expr := (Expr.pi e4775 e3)
private abbrev e4778 : Expr := (Expr.fvar 2 e4775)
private abbrev e4771 : Expr := (Expr.app e4765 e1)
private abbrev e4903 : Expr := (Expr.pi e4771 e3)
private abbrev e4904 : Expr := (Expr.pi e51 e4903)
private abbrev e4921 : Expr := (Expr.fvar 1 e4904)
private abbrev e4906 : Expr := (Expr.app e733 e2423)
private abbrev e4766 : Expr := (Expr.app e4765 e2423)
private abbrev e4937 : Expr := (Expr.app e4765 e3013)
private abbrev e4938 : Expr := (Expr.app e4921 e3013)
private abbrev e4951 : Expr := (Expr.pi e4937 e3)
private abbrev e4946 : Expr := (Expr.fvar 3 e4937)
private abbrev e4947 : Expr := (Expr.app e4938 e4946)
private abbrev e4908 : Expr := (Expr.app e740 e2423)
private abbrev e4772 : Expr := (Expr.app e4765 e58)
private abbrev e4773 : Expr := (Expr.pi e4771 e4772)
private abbrev e4774 : Expr := (Expr.pi e51 e4773)
private abbrev e4941 : Expr := (Expr.app e4908 e3013)
private abbrev e4953 : Expr := (Expr.app e4765 e3028)
private abbrev e4955 : Expr := (Expr.pi e4937 e4953)
private abbrev e4948 : Expr := (Expr.app e4941 e4946)
private abbrev e7673 : Expr := (Expr.pi e4904 e4904)
private abbrev e7699 : Expr := (Expr.app e1295 e2423)
private abbrev e7704 : Expr := (Expr.app e7699 e4921)
private abbrev e7705 : Expr := (Expr.app e7704 e2423)
private abbrev e4935 : Expr := (Expr.pi e4766 e3)
private abbrev e7706 : Expr := (Expr.app e7705 e4906)
private abbrev e7700 : Expr := (Expr.app e7699 e1)
private abbrev e7701 : Expr := (Expr.app e7700 e2423)
private abbrev e7702 : Expr := (Expr.app e7701 e4906)
private abbrev e7703 : Expr := (Expr.pi e4904 e7702)
private abbrev e7742 : Expr := (Expr.app e7704 e3013)
private abbrev e7751 : Expr := (Expr.app e7742 e4946)
private abbrev e7745 : Expr := (Expr.app e7704 e3028)
private abbrev e4954 : Expr := (Expr.pi e4953 e3)
private abbrev e7752 : Expr := (Expr.app e7745 e4948)
private abbrev e7753 : Expr := (Expr.pi e4947 e7752)
private abbrev e4952 : Expr := (Expr.fvar 4 e4947)
private abbrev e7754 : Expr := (Expr.pi e7751 e7753)
private abbrev e7755 : Expr := (Expr.fvar 4 e7751)
private abbrev e7743 : Expr := (Expr.app e7742 e1)
private abbrev e7744 : Expr := (Expr.app e4938 e2)
private abbrev e7746 : Expr := (Expr.app e4941 e15)
private abbrev e7747 : Expr := (Expr.app e7745 e7746)
private abbrev e7748 : Expr := (Expr.pi e7744 e7747)
private abbrev e7749 : Expr := (Expr.pi e7743 e7748)
private abbrev e7750 : Expr := (Expr.pi e4937 e7749)
private abbrev e7732 : Expr := (Expr.app e7704 e2)
private abbrev e7733 : Expr := (Expr.app e7732 e1)
private abbrev e7734 : Expr := (Expr.app e4921 e15)
private abbrev e7735 : Expr := (Expr.app e7734 e2)
private abbrev e7736 : Expr := (Expr.app e7704 e1159)
private abbrev e7724 : Expr := (Expr.app e4908 e26)
private abbrev e7725 : Expr := (Expr.app e7724 e15)
private abbrev e7737 : Expr := (Expr.app e7736 e7725)
private abbrev e7738 : Expr := (Expr.pi e7735 e7737)
private abbrev e7739 : Expr := (Expr.pi e7733 e7738)
private abbrev e7740 : Expr := (Expr.pi e4771 e7739)
private abbrev e7741 : Expr := (Expr.pi e51 e7740)
private abbrev e7719 : Expr := (Expr.app e7699 e15)
private abbrev e7720 : Expr := (Expr.app e7719 e2)
private abbrev e7721 : Expr := (Expr.app e7720 e1)
private abbrev e7722 : Expr := (Expr.app e7699 e27)
private abbrev e7723 : Expr := (Expr.app e7722 e1159)
private abbrev e7726 : Expr := (Expr.app e7723 e7725)
private abbrev e7727 : Expr := (Expr.pi e894 e7726)
private abbrev e7728 : Expr := (Expr.pi e7721 e7727)
private abbrev e7729 : Expr := (Expr.pi e4771 e7728)
private abbrev e7730 : Expr := (Expr.pi e51 e7729)
private abbrev e7731 : Expr := (Expr.pi e4904 e7730)
private abbrev e8109 : Expr := (Expr.pi e7751 e3)
private abbrev e8107 : Expr := (Expr.pi e7743 e3)
private abbrev e8108 : Expr := (Expr.pi e4937 e8107)
private abbrev e8085 : Expr := (Expr.pi e7733 e3)
private abbrev e8086 : Expr := (Expr.pi e4771 e8085)
private abbrev e8087 : Expr := (Expr.pi e51 e8086)
private abbrev e8110 : Expr := (Expr.fvar 2 e8087)
private abbrev e8111 : Expr := (Expr.app e8110 e2423)
private abbrev e8133 : Expr := (Expr.app e7705 e1)
private abbrev e8134 : Expr := (Expr.pi e8133 e3)
private abbrev e8135 : Expr := (Expr.pi e4766 e8134)
private abbrev e8112 : Expr := (Expr.app e8111 e4906)
private abbrev e8136 : Expr := (Expr.pi e7706 e3)
private abbrev e1323 : Expr := (Expr.const 960 [])
private abbrev e8055 : Expr := (Expr.app e1323 e2423)
private abbrev e8088 : Expr := (Expr.app e8055 e4921)
private abbrev e8113 : Expr := (Expr.app e8112 e8088)
private abbrev e8138 : Expr := (Expr.app e4765 e2818)
private abbrev e8139 : Expr := (Expr.app e7704 e2818)
private abbrev e8173 : Expr := (Expr.pi e8138 e3)
private abbrev e8159 : Expr := (Expr.fvar 4 e8138)
private abbrev e8160 : Expr := (Expr.app e8139 e8159)
private abbrev e8141 : Expr := (Expr.app e4921 e2818)
private abbrev e8161 : Expr := (Expr.app e8141 e8159)
private abbrev e8143 : Expr := (Expr.app e8110 e2818)
private abbrev e8140 : Expr := (Expr.app e8139 e1)
private abbrev e8185 : Expr := (Expr.pi e8140 e3)
private abbrev e8186 : Expr := (Expr.pi e8138 e8185)
private abbrev e8162 : Expr := (Expr.app e8143 e8159)
private abbrev e8187 : Expr := (Expr.pi e8160 e3)
private abbrev e8174 : Expr := (Expr.fvar 5 e8160)
private abbrev e8175 : Expr := (Expr.app e8162 e8174)
private abbrev e8146 : Expr := (Expr.app e8110 e2823)
private abbrev e8189 : Expr := (Expr.app e4765 e2823)
private abbrev e8190 : Expr := (Expr.app e7704 e2823)
private abbrev e8191 : Expr := (Expr.app e8190 e1)
private abbrev e8192 : Expr := (Expr.pi e8191 e3)
private abbrev e8193 : Expr := (Expr.pi e8189 e8192)
private abbrev e8147 : Expr := (Expr.app e4908 e2818)
private abbrev e8194 : Expr := (Expr.pi e8138 e8189)
private abbrev e8164 : Expr := (Expr.app e8147 e8159)
private abbrev e8165 : Expr := (Expr.app e8146 e8164)
private abbrev e8195 : Expr := (Expr.app e8190 e8164)
private abbrev e8196 : Expr := (Expr.pi e8195 e3)
private abbrev e1340 : Expr := (Expr.const 961 [])
private abbrev e8063 : Expr := (Expr.app e1340 e2423)
private abbrev e8090 : Expr := (Expr.app e8063 e4921)
private abbrev e8150 : Expr := (Expr.app e8090 e2818)
private abbrev e8142 : Expr := (Expr.app e8141 e2)
private abbrev e8197 : Expr := (Expr.app e8147 e15)
private abbrev e8198 : Expr := (Expr.app e8190 e8197)
private abbrev e8199 : Expr := (Expr.pi e8142 e8198)
private abbrev e8200 : Expr := (Expr.pi e8140 e8199)
private abbrev e8201 : Expr := (Expr.pi e8138 e8200)
private abbrev e8166 : Expr := (Expr.app e8150 e8159)
private abbrev e8202 : Expr := (Expr.pi e8161 e8195)
private abbrev e8203 : Expr := (Expr.pi e8160 e8202)
private abbrev e8176 : Expr := (Expr.app e8166 e8174)
private abbrev e8181 : Expr := (Expr.fvar 6 e8161)
private abbrev e8182 : Expr := (Expr.app e8176 e8181)
private abbrev e8183 : Expr := (Expr.app e8165 e8182)
private abbrev e8184 : Expr := (Expr.pi e8175 e8183)
private abbrev e8188 : Expr := (Expr.fvar 7 e8175)
private abbrev e8177 : Expr := (Expr.app e8176 e2)
private abbrev e8178 : Expr := (Expr.app e8165 e8177)
private abbrev e8179 : Expr := (Expr.pi e8175 e8178)
private abbrev e8180 : Expr := (Expr.pi e8161 e8179)
private abbrev e8163 : Expr := (Expr.app e8162 e2)
private abbrev e8167 : Expr := (Expr.app e8166 e15)
private abbrev e8168 : Expr := (Expr.app e8167 e2)
private abbrev e8169 : Expr := (Expr.app e8165 e8168)
private abbrev e8170 : Expr := (Expr.pi e8163 e8169)
private abbrev e8171 : Expr := (Expr.pi e8161 e8170)
private abbrev e8172 : Expr := (Expr.pi e8160 e8171)
private abbrev e8144 : Expr := (Expr.app e8143 e15)
private abbrev e8145 : Expr := (Expr.app e8144 e2)
private abbrev e8148 : Expr := (Expr.app e8147 e26)
private abbrev e8149 : Expr := (Expr.app e8146 e8148)
private abbrev e8151 : Expr := (Expr.app e8150 e26)
private abbrev e8152 : Expr := (Expr.app e8151 e15)
private abbrev e8153 : Expr := (Expr.app e8152 e2)
private abbrev e8154 : Expr := (Expr.app e8149 e8153)
private abbrev e8155 : Expr := (Expr.pi e8145 e8154)
private abbrev e8156 : Expr := (Expr.pi e8142 e8155)
private abbrev e8157 : Expr := (Expr.pi e8140 e8156)
private abbrev e8158 : Expr := (Expr.pi e8138 e8157)
private abbrev e8114 : Expr := (Expr.app e8110 e26)
private abbrev e8115 : Expr := (Expr.app e8114 e15)
private abbrev e8116 : Expr := (Expr.app e8115 e2)
private abbrev e1334 : Expr := (Expr.app e57 e27)
private abbrev e8117 : Expr := (Expr.app e8110 e1334)
private abbrev e8060 : Expr := (Expr.app e4908 e27)
private abbrev e8061 : Expr := (Expr.app e8060 e26)
private abbrev e8118 : Expr := (Expr.app e8117 e8061)
private abbrev e8091 : Expr := (Expr.app e8090 e27)
private abbrev e8092 : Expr := (Expr.app e8091 e26)
private abbrev e8093 : Expr := (Expr.app e8092 e15)
private abbrev e8094 : Expr := (Expr.app e8093 e2)
private abbrev e8119 : Expr := (Expr.app e8118 e8094)
private abbrev e8120 : Expr := (Expr.pi e8116 e8119)
private abbrev e8121 : Expr := (Expr.pi e7735 e8120)
private abbrev e8122 : Expr := (Expr.pi e7733 e8121)
private abbrev e8123 : Expr := (Expr.pi e4771 e8122)
private abbrev e8124 : Expr := (Expr.pi e51 e8123)
private abbrev e8209 : Expr := (Expr.app e8162 e1)
private abbrev e8210 : Expr := (Expr.pi e8160 e8209)
private abbrev e8205 : Expr := (Expr.app e8143 e2)
private abbrev e8206 : Expr := (Expr.app e8205 e1)
private abbrev e8207 : Expr := (Expr.pi e8140 e8206)
private abbrev e8208 : Expr := (Expr.pi e8138 e8207)
private abbrev e8125 : Expr := (Expr.app e8110 e15)
private abbrev e8126 : Expr := (Expr.app e8125 e2)
private abbrev e8127 : Expr := (Expr.app e8126 e1)
private abbrev e8128 : Expr := (Expr.pi e7733 e8127)
private abbrev e8129 : Expr := (Expr.pi e4771 e8128)
private abbrev e8130 : Expr := (Expr.pi e51 e8129)
private abbrev e8131 : Expr := (Expr.pi e8124 e8130)
private abbrev e8204 : Expr := (Expr.fvar 3 e8124)
private abbrev e8132 : Expr := (Expr.pi e8113 e8131)
private abbrev e8137 : Expr := (Expr.fvar 3 e8113)
private abbrev e4905 : Expr := (Expr.app e1 e2423)
private abbrev e4907 : Expr := (Expr.app e4905 e4906)
private abbrev e8089 : Expr := (Expr.app e4907 e8088)
private abbrev e1331 : Expr := (Expr.app e210 e26)
private abbrev e1332 : Expr := (Expr.app e1331 e15)
private abbrev e1333 : Expr := (Expr.app e1332 e2)
private abbrev e219 : Expr := (Expr.bvar 6)
private abbrev e1335 : Expr := (Expr.app e219 e1334)
private abbrev e8062 : Expr := (Expr.app e1335 e8061)
private abbrev e8095 : Expr := (Expr.app e8062 e8094)
private abbrev e8096 : Expr := (Expr.pi e1333 e8095)
private abbrev e8097 : Expr := (Expr.pi e7735 e8096)
private abbrev e8098 : Expr := (Expr.pi e7733 e8097)
private abbrev e8099 : Expr := (Expr.pi e4771 e8098)
private abbrev e8100 : Expr := (Expr.pi e51 e8099)
private abbrev e1329 : Expr := (Expr.app e210 e15)
private abbrev e1330 : Expr := (Expr.app e1329 e2)
private abbrev e1359 : Expr := (Expr.app e1330 e1)
private abbrev e8101 : Expr := (Expr.pi e7733 e1359)
private abbrev e8102 : Expr := (Expr.pi e4771 e8101)
private abbrev e8103 : Expr := (Expr.pi e51 e8102)
private abbrev e8104 : Expr := (Expr.pi e8100 e8103)
private abbrev e8105 : Expr := (Expr.pi e8089 e8104)
private abbrev e8106 : Expr := (Expr.pi e8087 e8105)
private abbrev e8052 : Expr := (Expr.pi e7721 e3)
private abbrev e8053 : Expr := (Expr.pi e4771 e8052)
private abbrev e8054 : Expr := (Expr.pi e51 e8053)
private abbrev e8056 : Expr := (Expr.app e8055 e2)
private abbrev e8057 : Expr := (Expr.app e4907 e8056)
private abbrev e8058 : Expr := (Expr.app e7722 e2)
private abbrev e8059 : Expr := (Expr.app e8058 e1)
private abbrev e214 : Expr := (Expr.bvar 7)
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
private abbrev e1318 : Expr := (Expr.pi e1305 e3)
private abbrev e1319 : Expr := (Expr.pi e1290 e1318)
private abbrev e1320 : Expr := (Expr.pi e51 e1319)
private abbrev e599 : Expr := (Expr.app e1 e15)
private abbrev e1321 : Expr := (Expr.app e733 e15)
private abbrev e1322 : Expr := (Expr.app e599 e1321)
private abbrev e1324 : Expr := (Expr.app e1323 e15)
private abbrev e1325 : Expr := (Expr.app e1324 e2)
private abbrev e1326 : Expr := (Expr.app e1322 e1325)
private abbrev e748 : Expr := (Expr.app e720 e27)
private abbrev e749 : Expr := (Expr.app e748 e1)
private abbrev e1327 : Expr := (Expr.app e1307 e2)
private abbrev e1328 : Expr := (Expr.app e1327 e1)
private abbrev e246 : Expr := (Expr.bvar 8)
private abbrev e1336 : Expr := (Expr.app e740 e246)
private abbrev e1337 : Expr := (Expr.app e1336 e27)
private abbrev e1338 : Expr := (Expr.app e1337 e26)
private abbrev e1339 : Expr := (Expr.app e1335 e1338)
private abbrev e1341 : Expr := (Expr.app e1340 e246)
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
private abbrev e1360 : Expr := (Expr.pi e1358 e1359)
private abbrev e1361 : Expr := (Expr.pi e1354 e1360)
private abbrev e1362 : Expr := (Expr.pi e51 e1361)
private abbrev e1363 : Expr := (Expr.pi e1352 e1362)
private abbrev e1364 : Expr := (Expr.pi e1326 e1363)
private abbrev e1365 : Expr := (Expr.pi e1320 e1364)
private abbrev e1366 : Expr := (Expr.pi e732 e1365)
private abbrev e1367 : Expr := (Expr.pi e51 e1366)
private abbrev e7934 : Expr := (Expr.lam e1352 e2)
private abbrev e7935 : Expr := (Expr.lam e1326 e7934)
private abbrev e7936 : Expr := (Expr.lam e1320 e7935)
private abbrev e7938 : Expr := (Expr.lam e732 e7936)
private abbrev e7939 : Expr := (Expr.lam e51 e7938)
private abbrev e8015 : Expr := (Expr.app e219 e15)
private abbrev e8016 : Expr := (Expr.app e8015 e2)
private abbrev e396 : Expr := (Expr.app e27 e26)
private abbrev e397 : Expr := (Expr.app e396 e15)
private abbrev e7977 : Expr := (Expr.app e397 e2)
private abbrev e7978 : Expr := (Expr.app e7977 e1)
private abbrev e1443 : Expr := (Expr.const 966 [])
private abbrev e8033 : Expr := (Expr.app e1443 e246)
private abbrev e8034 : Expr := (Expr.app e8033 e214)
private abbrev e8035 : Expr := (Expr.app e8034 e219)
private abbrev e8036 : Expr := (Expr.app e8035 e210)
private abbrev e8037 : Expr := (Expr.app e8036 e27)
private abbrev e8038 : Expr := (Expr.app e8037 e26)
private abbrev e8039 : Expr := (Expr.app e8038 e15)
private abbrev e8040 : Expr := (Expr.app e8039 e2)
private abbrev e8041 : Expr := (Expr.app e7978 e8040)
private abbrev e8042 : Expr := (Expr.lam e8016 e8041)
private abbrev e8043 : Expr := (Expr.lam e1358 e8042)
private abbrev e8044 : Expr := (Expr.lam e1354 e8043)
private abbrev e8045 : Expr := (Expr.lam e51 e8044)
private abbrev e8046 : Expr := (Expr.lam e1352 e8045)
private abbrev e8047 : Expr := (Expr.lam e1326 e8046)
private abbrev e8048 : Expr := (Expr.lam e1320 e8047)
private abbrev e8050 : Expr := (Expr.lam e732 e8048)
private abbrev e8051 : Expr := (Expr.lam e51 e8050)
private abbrev e7674 : Expr := (Expr.fvar 0 e51)
private abbrev e7675 : Expr := (Expr.app e720 e7674)
private abbrev e7676 : Expr := (Expr.app e7675 e1)
private abbrev e7677 : Expr := (Expr.pi e7676 e3)
private abbrev e7678 : Expr := (Expr.pi e51 e7677)
private abbrev e7682 : Expr := (Expr.fvar 1 e7678)
private abbrev e7679 : Expr := (Expr.fvar 5 e51)
private abbrev e7680 : Expr := (Expr.app e7675 e7679)
private abbrev e7684 : Expr := (Expr.fvar 6 e7680)
private abbrev e7685 : Expr := (Expr.app e1295 e7674)
private abbrev e7686 : Expr := (Expr.app e7685 e7682)
private abbrev e7692 : Expr := (Expr.app e7686 e2)
private abbrev e7693 : Expr := (Expr.app e7692 e1)
private abbrev e7694 : Expr := (Expr.pi e7693 e3)
private abbrev e7696 : Expr := (Expr.pi e7676 e7694)
private abbrev e7697 : Expr := (Expr.pi e51 e7696)
private abbrev e7698 : Expr := (Expr.fvar 2 e7697)
private abbrev e7716 : Expr := (Expr.app e7698 e7674)
private abbrev e7708 : Expr := (Expr.app e733 e7674)
private abbrev e7717 : Expr := (Expr.app e7716 e7708)
private abbrev e7714 : Expr := (Expr.app e1323 e7674)
private abbrev e7715 : Expr := (Expr.app e7714 e7682)
private abbrev e7718 : Expr := (Expr.app e7717 e7715)
private abbrev e7856 : Expr := (Expr.fvar 3 e7718)
private abbrev e7784 : Expr := (Expr.app e7682 e15)
private abbrev e7785 : Expr := (Expr.app e7784 e2)
private abbrev e7838 : Expr := (Expr.app e7698 e26)
private abbrev e7839 : Expr := (Expr.app e7838 e15)
private abbrev e7840 : Expr := (Expr.app e7839 e2)
private abbrev e7841 : Expr := (Expr.app e7698 e1334)
private abbrev e7765 : Expr := (Expr.app e740 e7674)
private abbrev e7842 : Expr := (Expr.app e7765 e27)
private abbrev e7843 : Expr := (Expr.app e7842 e26)
private abbrev e7844 : Expr := (Expr.app e7841 e7843)
private abbrev e7802 : Expr := (Expr.app e1340 e7674)
private abbrev e7803 : Expr := (Expr.app e7802 e7682)
private abbrev e7845 : Expr := (Expr.app e7803 e27)
private abbrev e7846 : Expr := (Expr.app e7845 e26)
private abbrev e7847 : Expr := (Expr.app e7846 e15)
private abbrev e7848 : Expr := (Expr.app e7847 e2)
private abbrev e7849 : Expr := (Expr.app e7844 e7848)
private abbrev e7850 : Expr := (Expr.pi e7840 e7849)
private abbrev e7851 : Expr := (Expr.pi e7785 e7850)
private abbrev e7852 : Expr := (Expr.pi e7693 e7851)
private abbrev e7854 : Expr := (Expr.pi e7676 e7852)
private abbrev e7855 : Expr := (Expr.pi e51 e7854)
private abbrev e7857 : Expr := (Expr.fvar 4 e7855)
private abbrev e7687 : Expr := (Expr.app e7686 e7679)
private abbrev e7688 : Expr := (Expr.app e7687 e7684)
private abbrev e7865 : Expr := (Expr.fvar 7 e7688)
private abbrev e7863 : Expr := (Expr.app e7698 e7679)
private abbrev e7864 : Expr := (Expr.app e7863 e7684)
private abbrev e7866 : Expr := (Expr.app e7864 e7865)
private abbrev e7707 : Expr := (Expr.app e7686 e7674)
private abbrev e7709 : Expr := (Expr.app e7707 e7708)
private abbrev e7756 : Expr := (Expr.fvar 8 e51)
private abbrev e7763 : Expr := (Expr.app e57 e7756)
private abbrev e7764 : Expr := (Expr.app e7686 e7763)
private abbrev e7766 : Expr := (Expr.app e7765 e7756)
private abbrev e7757 : Expr := (Expr.app e7675 e7756)
private abbrev e7759 : Expr := (Expr.fvar 9 e7757)
private abbrev e7767 : Expr := (Expr.app e7766 e7759)
private abbrev e7768 : Expr := (Expr.app e7764 e7767)
private abbrev e7808 : Expr := (Expr.app e7698 e7763)
private abbrev e7809 : Expr := (Expr.app e7808 e7767)
private abbrev e7943 : Expr := (Expr.app e7857 e7756)
private abbrev e7944 : Expr := (Expr.app e7943 e7759)
private abbrev e7758 : Expr := (Expr.app e7686 e7756)
private abbrev e7760 : Expr := (Expr.app e7758 e7759)
private abbrev e7769 : Expr := (Expr.fvar 10 e7760)
private abbrev e7945 : Expr := (Expr.app e7944 e7769)
private abbrev e7761 : Expr := (Expr.app e7682 e7756)
private abbrev e7762 : Expr := (Expr.app e7761 e7759)
private abbrev e7770 : Expr := (Expr.fvar 11 e7762)
private abbrev e7946 : Expr := (Expr.app e7945 e7770)
private abbrev e7858 : Expr := (Expr.app e1443 e7674)
private abbrev e7859 : Expr := (Expr.app e7858 e7682)
private abbrev e7860 : Expr := (Expr.app e7859 e7698)
private abbrev e7861 : Expr := (Expr.app e7860 e7856)
private abbrev e7862 : Expr := (Expr.app e7861 e7857)
private abbrev e7940 : Expr := (Expr.app e7862 e7756)
private abbrev e7941 : Expr := (Expr.app e7940 e7759)
private abbrev e7942 : Expr := (Expr.app e7941 e7769)
private abbrev e7947 : Expr := (Expr.app e7946 e7942)
private abbrev e7804 : Expr := (Expr.app e7803 e7756)
private abbrev e7805 : Expr := (Expr.app e7804 e7759)
private abbrev e7806 : Expr := (Expr.app e7805 e7769)
private abbrev e7807 : Expr := (Expr.app e7806 e7770)
private abbrev e7814 : Expr := (Expr.app e7809 e7807)
private abbrev e7810 : Expr := (Expr.app e7698 e7756)
private abbrev e7811 : Expr := (Expr.app e7810 e7759)
private abbrev e7812 : Expr := (Expr.app e7811 e7769)
private abbrev e7813 : Expr := (Expr.fvar 12 e7812)

structure Reads (G : Context) : Prop where
  c7 : G.1.constType 0 0 e39 0
  c9 : G.1.constType 2 0 e52 0
  c63 : G.1.constType 65 0 e719 0
  c64 : G.1.constType 66 0 e723 0
  c65 : G.1.constType 67 0 e730 0
  c96 : G.1.constType 959 0 e1294 0
  c97 : G.1.constType 960 0 e1301 0
  c98 : G.1.constType 961 0 e1317 0

private theorem h17  : Core.Check G.1 G.2 e3 e39 :=
  baseFull (.check_sort Level.zero ⟨by decide, by decide⟩)

private theorem h866 (c7 : G.1.constType 0 0 e39 0) : Core.Check G.1 G.2 e51 e39 :=
  baseFull (.check_const 0 0 0 [] e39 e39 rfl c7 (by lv) ⟨by decide, by decide⟩)

private theorem h904  : Core.Check G.1 G.2 e2434 e51 :=
  baseFull (.check_fvar 1 e51 ⟨by decide, by decide⟩)

private theorem h909 (c9 : G.1.constType 2 0 e52 0) : Core.Check G.1 G.2 e57 e52 :=
  baseFull (.check_const 2 0 0 [] e52 e52 rfl c9 (by lv) ⟨by decide, by decide⟩)

private theorem h2612  : Core.Check G.1 G.2 e2818 e51 :=
  baseFull (.check_fvar 3 e51 ⟨by decide, by decide⟩)

private theorem h2629 (c9 : G.1.constType 2 0 e52 0) : Core.Check G.1 G.2 e2823 e51 :=
  baseFull (.check_app e57 e2818 e52 e51 e51 e51 e51 (h909 c9) (.inl rfl) (h2612) (fun h => (h rfl).elim) (by exact plugCorrect [e2818] rfl e51 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3295  : Core.Check G.1 G.2 e3013 e51 :=
  baseFull (.check_fvar 2 e51 ⟨by decide, by decide⟩)

private theorem h3297 (c9 : G.1.constType 2 0 e52 0) : Core.Check G.1 G.2 e3028 e51 :=
  baseFull (.check_app e57 e3013 e52 e51 e51 e51 e51 (h909 c9) (.inl rfl) (h3295) (fun h => (h rfl).elim) (by exact plugCorrect [e3013] rfl e51 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3868  : Core.Check G.1 G.2 e2423 e51 :=
  baseFull (.check_fvar 0 e51 ⟨by decide, by decide⟩)

private theorem h9050 (c63 : G.1.constType 65 0 e719 0) : Core.Check G.1 G.2 e720 e719 :=
  baseFull (.check_const 65 0 0 [] e719 e719 rfl c63 (by lv) ⟨by decide, by decide⟩)

private theorem h9051 (c63 : G.1.constType 65 0 e719 0) : Core.Check G.1 G.2 e4765 e718 :=
  baseFull (.check_app e720 e2423 e719 e51 e718 e51 e718 (h9050 c63) (.inl rfl) (h3868) (fun h => (h rfl).elim) (by exact plugCorrect [e2423] rfl e718 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9093 (c63 : G.1.constType 65 0 e719 0) : Core.Check G.1 G.2 e4775 e3 :=
  baseFull (.check_app e4765 e2434 e718 e51 e3 e51 e3 (h9051 c63) (.inl rfl) (h904) (fun h => (h rfl).elim) (by exact plugCorrect [e2434] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9497 (c63 : G.1.constType 65 0 e719 0) : Core.Check G.1 G.2 e4920 e39 :=
  baseFull (.check_pi e4775 e3 e3 e3 e39 2 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4778] rfl e3 0 (by decide)) (h9093 c63) (.inl rfl) (h17) (.inl rfl) (by first | exact .limax_same _ | exact .limax_zero_r _ | exact .limax_zero_l _ | exact .limax_one _ _ rfl) ⟨by decide, by decide⟩)

private theorem h9498 (c7 : G.1.constType 0 0 e39 0) (c63 : G.1.constType 65 0 e719 0) : Core.Check G.1 G.2 e4904 e39 :=
  baseFull (.check_pi e51 e4903 e4920 e39 e39 1 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e2434] rfl e4903 0 (by decide)) (h866 c7) (.inl rfl) (h9497 c63) (.inl rfl) (by first | exact .limax_same _ | exact .limax_zero_r _ | exact .limax_zero_l _ | exact .limax_one _ _ rfl) ⟨by decide, by decide⟩)

private theorem h9530  : Core.Check G.1 G.2 e4921 e4904 :=
  baseFull (.check_fvar 1 e4904 ⟨by decide, by decide⟩)

private theorem h9537 (c64 : G.1.constType 66 0 e723 0) : Core.Check G.1 G.2 e733 e723 :=
  baseFull (.check_const 66 0 0 [] e723 e723 rfl c64 (by lv) ⟨by decide, by decide⟩)

private theorem h9538 (c64 : G.1.constType 66 0 e723 0) : Core.Check G.1 G.2 e4906 e4766 :=
  baseFull (.check_app e733 e2423 e723 e51 e722 e51 e4766 (h9537 c64) (.inl rfl) (h3868) (fun h => (h rfl).elim) (by exact plugCorrect [e2423] rfl e722 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9561 (c63 : G.1.constType 65 0 e719 0) : Core.Check G.1 G.2 e4937 e3 :=
  baseFull (.check_app e4765 e3013 e718 e51 e3 e51 e3 (h9051 c63) (.inl rfl) (h3295) (fun h => (h rfl).elim) (by exact plugCorrect [e3013] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9574  : Core.Check G.1 G.2 e4938 e4951 :=
  baseFull (.check_app e4921 e3013 e4904 e51 e4903 e51 e4951 (h9530) (.inl rfl) (h3295) (fun h => (h rfl).elim) (by exact plugCorrect [e3013] rfl e4903 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9575  : Core.Check G.1 G.2 e4946 e4937 :=
  baseFull (.check_fvar 3 e4937 ⟨by decide, by decide⟩)

private theorem h9577  : Core.Check G.1 G.2 e4947 e3 :=
  baseFull (.check_app e4938 e4946 e4951 e4937 e3 e4937 e3 (h9574) (.inl rfl) (h9575) (fun h => (h rfl).elim) (by exact plugCorrect [e4946] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9585 (c65 : G.1.constType 67 0 e730 0) : Core.Check G.1 G.2 e740 e730 :=
  baseFull (.check_const 67 0 0 [] e730 e730 rfl c65 (by lv) ⟨by decide, by decide⟩)

private theorem h9586 (c65 : G.1.constType 67 0 e730 0) : Core.Check G.1 G.2 e4908 e4774 :=
  baseFull (.check_app e740 e2423 e730 e51 e729 e51 e4774 (h9585 c65) (.inl rfl) (h3868) (fun h => (h rfl).elim) (by exact plugCorrect [e2423] rfl e729 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9592 (c65 : G.1.constType 67 0 e730 0) : Core.Check G.1 G.2 e4941 e4955 :=
  baseFull (.check_app e4908 e3013 e4774 e51 e4773 e51 e4955 (h9586 c65) (.inl rfl) (h3295) (fun h => (h rfl).elim) (by exact plugCorrect [e3013] rfl e4773 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9594 (c65 : G.1.constType 67 0 e730 0) : Core.Check G.1 G.2 e4948 e4953 :=
  baseFull (.check_app e4941 e4946 e4955 e4937 e4953 e4937 e4953 (h9592 c65) (.inl rfl) (h9575) (fun h => (h rfl).elim) (by exact plugCorrect [e4946] rfl e4953 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17624 (c7 : G.1.constType 0 0 e39 0) (c63 : G.1.constType 65 0 e719 0) : Core.Check G.1 G.2 e7673 e39 :=
  baseFull (.check_pi e4904 e4904 e4904 e39 e39 1 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4921] rfl e4904 0 (by decide)) (h9498 c7 c63) (.inl rfl) (h9498 c7 c63) (.inl rfl) (by first | exact .limax_same _ | exact .limax_zero_r _ | exact .limax_zero_l _ | exact .limax_one _ _ rfl) ⟨by decide, by decide⟩)

private theorem h17625 (c7 : G.1.constType 0 0 e39 0) (c63 : G.1.constType 65 0 e719 0) : Core.Check G.1 G.2 e1294 e39 :=
  baseFull (.check_pi e51 e1293 e7673 e39 e39 0 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e2423] rfl e1293 0 (by decide)) (h866 c7) (.inl rfl) (h17624 c7 c63) (.inl rfl) (by first | exact .limax_same _ | exact .limax_zero_r _ | exact .limax_zero_l _ | exact .limax_one _ _ rfl) ⟨by decide, by decide⟩)

private theorem h17714 (c96 : G.1.constType 959 0 e1294 0) : Core.Check G.1 G.2 e1295 e1294 :=
  baseFull (.check_const 959 0 0 [] e1294 e1294 rfl c96 (by lv) ⟨by decide, by decide⟩)

private theorem h17715 (c96 : G.1.constType 959 0 e1294 0) : Core.Check G.1 G.2 e7699 e7673 :=
  baseFull (.check_app e1295 e2423 e1294 e51 e1293 e51 e7673 (h17714 c96) (.inl rfl) (h3868) (fun h => (h rfl).elim) (by exact plugCorrect [e2423] rfl e1293 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17716 (c96 : G.1.constType 959 0 e1294 0) : Core.Check G.1 G.2 e7704 e4904 :=
  baseFull (.check_app e7699 e4921 e7673 e4904 e4904 e4904 e4904 (h17715 c96) (.inl rfl) (h9530) (fun h => (h rfl).elim) (by exact plugCorrect [e4921] rfl e4904 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17717 (c96 : G.1.constType 959 0 e1294 0) : Core.Check G.1 G.2 e7705 e4935 :=
  baseFull (.check_app e7704 e2423 e4904 e51 e4903 e51 e4935 (h17716 c96) (.inl rfl) (h3868) (fun h => (h rfl).elim) (by exact plugCorrect [e2423] rfl e4903 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17718 (c64 : G.1.constType 66 0 e723 0) (c96 : G.1.constType 959 0 e1294 0) : Core.Check G.1 G.2 e7706 e3 :=
  baseFull (.check_app e7705 e4906 e4935 e4766 e3 e4766 e3 (h17717 c96) (.inl rfl) (h9538 c64) (fun h => (h rfl).elim) (by exact plugCorrect [e4906] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17719 (c7 : G.1.constType 0 0 e39 0) (c63 : G.1.constType 65 0 e719 0) (c64 : G.1.constType 66 0 e723 0) (c96 : G.1.constType 959 0 e1294 0) : Core.Check G.1 G.2 e7703 e3 :=
  baseFull (.check_pi e4904 e7702 e7706 e39 e3 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4921] rfl e7702 0 (by decide)) (h9498 c7 c63) (.inl rfl) (h17718 c64 c96) (.inl rfl) (by first | exact .limax_same _ | exact .limax_zero_r _ | exact .limax_zero_l _ | exact .limax_one _ _ rfl) ⟨by decide, by decide⟩)

private theorem h17720 (c7 : G.1.constType 0 0 e39 0) (c63 : G.1.constType 65 0 e719 0) (c64 : G.1.constType 66 0 e723 0) (c96 : G.1.constType 959 0 e1294 0) : Core.Check G.1 G.2 e1301 e3 :=
  baseFull (.check_pi e51 e1300 e7703 e39 e3 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e2423] rfl e1300 0 (by decide)) (h866 c7) (.inl rfl) (h17719 c7 c63 c64 c96) (.inl rfl) (by first | exact .limax_same _ | exact .limax_zero_r _ | exact .limax_zero_l _ | exact .limax_one _ _ rfl) ⟨by decide, by decide⟩)

private theorem h17845 (c96 : G.1.constType 959 0 e1294 0) : Core.Check G.1 G.2 e7742 e4951 :=
  baseFull (.check_app e7704 e3013 e4904 e51 e4903 e51 e4951 (h17716 c96) (.inl rfl) (h3295) (fun h => (h rfl).elim) (by exact plugCorrect [e3013] rfl e4903 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17846 (c96 : G.1.constType 959 0 e1294 0) : Core.Check G.1 G.2 e7751 e3 :=
  baseFull (.check_app e7742 e4946 e4951 e4937 e3 e4937 e3 (h17845 c96) (.inl rfl) (h9575) (fun h => (h rfl).elim) (by exact plugCorrect [e4946] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17849 (c9 : G.1.constType 2 0 e52 0) (c96 : G.1.constType 959 0 e1294 0) : Core.Check G.1 G.2 e7745 e4954 :=
  baseFull (.check_app e7704 e3028 e4904 e51 e4903 e51 e4954 (h17716 c96) (.inl rfl) (h3297 c9) (fun h => (h rfl).elim) (by exact plugCorrect [e3028] rfl e4903 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17850 (c9 : G.1.constType 2 0 e52 0) (c65 : G.1.constType 67 0 e730 0) (c96 : G.1.constType 959 0 e1294 0) : Core.Check G.1 G.2 e7752 e3 :=
  baseFull (.check_app e7745 e4948 e4954 e4953 e3 e4953 e3 (h17849 c9 c96) (.inl rfl) (h9594 c65) (fun h => (h rfl).elim) (by exact plugCorrect [e4948] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17851 (c9 : G.1.constType 2 0 e52 0) (c65 : G.1.constType 67 0 e730 0) (c96 : G.1.constType 959 0 e1294 0) : Core.Check G.1 G.2 e7753 e3 :=
  baseFull (.check_pi e4947 e7752 e7752 e3 e3 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e4952] rfl e7752 0 (by decide)) (h9577) (.inl rfl) (h17850 c9 c65 c96) (.inl rfl) (by first | exact .limax_same _ | exact .limax_zero_r _ | exact .limax_zero_l _ | exact .limax_one _ _ rfl) ⟨by decide, by decide⟩)

private theorem h17852 (c9 : G.1.constType 2 0 e52 0) (c65 : G.1.constType 67 0 e730 0) (c96 : G.1.constType 959 0 e1294 0) : Core.Check G.1 G.2 e7754 e3 :=
  baseFull (.check_pi e7751 e7753 e7753 e3 e3 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e7755] rfl e7753 0 (by decide)) (h17846 c96) (.inl rfl) (h17851 c9 c65 c96) (.inl rfl) (by first | exact .limax_same _ | exact .limax_zero_r _ | exact .limax_zero_l _ | exact .limax_one _ _ rfl) ⟨by decide, by decide⟩)

private theorem h17853 (c9 : G.1.constType 2 0 e52 0) (c63 : G.1.constType 65 0 e719 0) (c65 : G.1.constType 67 0 e730 0) (c96 : G.1.constType 959 0 e1294 0) : Core.Check G.1 G.2 e7750 e3 :=
  baseFull (.check_pi e4937 e7749 e7754 e3 e3 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e4946] rfl e7749 0 (by decide)) (h9561 c63) (.inl rfl) (h17852 c9 c65 c96) (.inl rfl) (by first | exact .limax_same _ | exact .limax_zero_r _ | exact .limax_zero_l _ | exact .limax_one _ _ rfl) ⟨by decide, by decide⟩)

private theorem h17854 (c7 : G.1.constType 0 0 e39 0) (c9 : G.1.constType 2 0 e52 0) (c63 : G.1.constType 65 0 e719 0) (c65 : G.1.constType 67 0 e730 0) (c96 : G.1.constType 959 0 e1294 0) : Core.Check G.1 G.2 e7741 e3 :=
  baseFull (.check_pi e51 e7740 e7750 e39 e3 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e3013] rfl e7740 0 (by decide)) (h866 c7) (.inl rfl) (h17853 c9 c63 c65 c96) (.inl rfl) (by first | exact .limax_same _ | exact .limax_zero_r _ | exact .limax_zero_l _ | exact .limax_one _ _ rfl) ⟨by decide, by decide⟩)

private theorem h17855 (c7 : G.1.constType 0 0 e39 0) (c9 : G.1.constType 2 0 e52 0) (c63 : G.1.constType 65 0 e719 0) (c65 : G.1.constType 67 0 e730 0) (c96 : G.1.constType 959 0 e1294 0) : Core.Check G.1 G.2 e7731 e3 :=
  baseFull (.check_pi e4904 e7730 e7741 e39 e3 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4921] rfl e7730 0 (by decide)) (h9498 c7 c63) (.inl rfl) (h17854 c7 c9 c63 c65 c96) (.inl rfl) (by first | exact .limax_same _ | exact .limax_zero_r _ | exact .limax_zero_l _ | exact .limax_one _ _ rfl) ⟨by decide, by decide⟩)

private theorem h17856 (c7 : G.1.constType 0 0 e39 0) (c9 : G.1.constType 2 0 e52 0) (c63 : G.1.constType 65 0 e719 0) (c65 : G.1.constType 67 0 e730 0) (c96 : G.1.constType 959 0 e1294 0) : Core.Check G.1 G.2 e1317 e3 :=
  baseFull (.check_pi e51 e1316 e7731 e39 e3 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e2423] rfl e1316 0 (by decide)) (h866 c7) (.inl rfl) (h17855 c7 c9 c63 c65 c96) (.inl rfl) (by first | exact .limax_same _ | exact .limax_zero_r _ | exact .limax_zero_l _ | exact .limax_one _ _ rfl) ⟨by decide, by decide⟩)

private theorem h18770 (c96 : G.1.constType 959 0 e1294 0) : Core.Check G.1 G.2 e8109 e39 :=
  baseFull (.check_pi e7751 e3 e3 e3 e39 4 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e7755] rfl e3 0 (by decide)) (h17846 c96) (.inl rfl) (h17) (.inl rfl) (by first | exact .limax_same _ | exact .limax_zero_r _ | exact .limax_zero_l _ | exact .limax_one _ _ rfl) ⟨by decide, by decide⟩)

private theorem h18771 (c63 : G.1.constType 65 0 e719 0) (c96 : G.1.constType 959 0 e1294 0) : Core.Check G.1 G.2 e8108 e39 :=
  baseFull (.check_pi e4937 e8107 e8109 e3 e39 3 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4946] rfl e8107 0 (by decide)) (h9561 c63) (.inl rfl) (h18770 c96) (.inl rfl) (by first | exact .limax_same _ | exact .limax_zero_r _ | exact .limax_zero_l _ | exact .limax_one _ _ rfl) ⟨by decide, by decide⟩)

private theorem h18772 (c7 : G.1.constType 0 0 e39 0) (c63 : G.1.constType 65 0 e719 0) (c96 : G.1.constType 959 0 e1294 0) : Core.Check G.1 G.2 e8087 e39 :=
  baseFull (.check_pi e51 e8086 e8108 e39 e39 2 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e3013] rfl e8086 0 (by decide)) (h866 c7) (.inl rfl) (h18771 c63 c96) (.inl rfl) (by first | exact .limax_same _ | exact .limax_zero_r _ | exact .limax_zero_l _ | exact .limax_one _ _ rfl) ⟨by decide, by decide⟩)

private theorem h18816  : Core.Check G.1 G.2 e8110 e8087 :=
  baseFull (.check_fvar 2 e8087 ⟨by decide, by decide⟩)

private theorem h18822  : Core.Check G.1 G.2 e8111 e8135 :=
  baseFull (.check_app e8110 e2423 e8087 e51 e8086 e51 e8135 (h18816) (.inl rfl) (h3868) (fun h => (h rfl).elim) (by exact plugCorrect [e2423] rfl e8086 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18829 (c64 : G.1.constType 66 0 e723 0) : Core.Check G.1 G.2 e8112 e8136 :=
  baseFull (.check_app e8111 e4906 e8135 e4766 e8134 e4766 e8136 (h18822) (.inl rfl) (h9538 c64) (fun h => (h rfl).elim) (by exact plugCorrect [e4906] rfl e8134 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18831 (c97 : G.1.constType 960 0 e1301 0) : Core.Check G.1 G.2 e1323 e1301 :=
  baseFull (.check_const 960 0 0 [] e1301 e1301 rfl c97 (by lv) ⟨by decide, by decide⟩)

private theorem h18832 (c97 : G.1.constType 960 0 e1301 0) : Core.Check G.1 G.2 e8055 e7703 :=
  baseFull (.check_app e1323 e2423 e1301 e51 e1300 e51 e7703 (h18831 c97) (.inl rfl) (h3868) (fun h => (h rfl).elim) (by exact plugCorrect [e2423] rfl e1300 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18833 (c97 : G.1.constType 960 0 e1301 0) : Core.Check G.1 G.2 e8088 e7706 :=
  baseFull (.check_app e8055 e4921 e7703 e4904 e7702 e4904 e7706 (h18832 c97) (.inl rfl) (h9530) (fun h => (h rfl).elim) (by exact plugCorrect [e4921] rfl e7702 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18835 (c64 : G.1.constType 66 0 e723 0) (c97 : G.1.constType 960 0 e1301 0) : Core.Check G.1 G.2 e8113 e3 :=
  baseFull (.check_app e8112 e8088 e8136 e7706 e3 e7706 e3 (h18829 c64) (.inl rfl) (h18833 c97) (fun h => (h rfl).elim) (by exact plugCorrect [e8088] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18876 (c63 : G.1.constType 65 0 e719 0) : Core.Check G.1 G.2 e8138 e3 :=
  baseFull (.check_app e4765 e2818 e718 e51 e3 e51 e3 (h9051 c63) (.inl rfl) (h2612) (fun h => (h rfl).elim) (by exact plugCorrect [e2818] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18905 (c96 : G.1.constType 959 0 e1294 0) : Core.Check G.1 G.2 e8139 e8173 :=
  baseFull (.check_app e7704 e2818 e4904 e51 e4903 e51 e8173 (h17716 c96) (.inl rfl) (h2612) (fun h => (h rfl).elim) (by exact plugCorrect [e2818] rfl e4903 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18906  : Core.Check G.1 G.2 e8159 e8138 :=
  baseFull (.check_fvar 4 e8138 ⟨by decide, by decide⟩)

private theorem h18908 (c96 : G.1.constType 959 0 e1294 0) : Core.Check G.1 G.2 e8160 e3 :=
  baseFull (.check_app e8139 e8159 e8173 e8138 e3 e8138 e3 (h18905 c96) (.inl rfl) (h18906) (fun h => (h rfl).elim) (by exact plugCorrect [e8159] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18923  : Core.Check G.1 G.2 e8141 e8173 :=
  baseFull (.check_app e4921 e2818 e4904 e51 e4903 e51 e8173 (h9530) (.inl rfl) (h2612) (fun h => (h rfl).elim) (by exact plugCorrect [e2818] rfl e4903 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18924  : Core.Check G.1 G.2 e8161 e3 :=
  baseFull (.check_app e8141 e8159 e8173 e8138 e3 e8138 e3 (h18923) (.inl rfl) (h18906) (fun h => (h rfl).elim) (by exact plugCorrect [e8159] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18935  : Core.Check G.1 G.2 e8143 e8186 :=
  baseFull (.check_app e8110 e2818 e8087 e51 e8086 e51 e8186 (h18816) (.inl rfl) (h2612) (fun h => (h rfl).elim) (by exact plugCorrect [e2818] rfl e8086 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18938  : Core.Check G.1 G.2 e8162 e8187 :=
  baseFull (.check_app e8143 e8159 e8186 e8138 e8185 e8138 e8187 (h18935) (.inl rfl) (h18906) (fun h => (h rfl).elim) (by exact plugCorrect [e8159] rfl e8185 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18939  : Core.Check G.1 G.2 e8174 e8160 :=
  baseFull (.check_fvar 5 e8160 ⟨by decide, by decide⟩)

private theorem h18941  : Core.Check G.1 G.2 e8175 e3 :=
  baseFull (.check_app e8162 e8174 e8187 e8160 e3 e8160 e3 (h18938) (.inl rfl) (h18939) (fun h => (h rfl).elim) (by exact plugCorrect [e8174] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18951 (c9 : G.1.constType 2 0 e52 0) : Core.Check G.1 G.2 e8146 e8193 :=
  baseFull (.check_app e8110 e2823 e8087 e51 e8086 e51 e8193 (h18816) (.inl rfl) (h2629 c9) (fun h => (h rfl).elim) (by exact plugCorrect [e2823] rfl e8086 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18955 (c65 : G.1.constType 67 0 e730 0) : Core.Check G.1 G.2 e8147 e8194 :=
  baseFull (.check_app e4908 e2818 e4774 e51 e4773 e51 e8194 (h9586 c65) (.inl rfl) (h2612) (fun h => (h rfl).elim) (by exact plugCorrect [e2818] rfl e4773 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18957 (c65 : G.1.constType 67 0 e730 0) : Core.Check G.1 G.2 e8164 e8189 :=
  baseFull (.check_app e8147 e8159 e8194 e8138 e8189 e8138 e8189 (h18955 c65) (.inl rfl) (h18906) (fun h => (h rfl).elim) (by exact plugCorrect [e8159] rfl e8189 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18964 (c9 : G.1.constType 2 0 e52 0) (c65 : G.1.constType 67 0 e730 0) : Core.Check G.1 G.2 e8165 e8196 :=
  baseFull (.check_app e8146 e8164 e8193 e8189 e8192 e8189 e8196 (h18951 c9) (.inl rfl) (h18957 c65) (fun h => (h rfl).elim) (by exact plugCorrect [e8164] rfl e8192 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18966 (c98 : G.1.constType 961 0 e1317 0) : Core.Check G.1 G.2 e1340 e1317 :=
  baseFull (.check_const 961 0 0 [] e1317 e1317 rfl c98 (by lv) ⟨by decide, by decide⟩)

private theorem h18967 (c98 : G.1.constType 961 0 e1317 0) : Core.Check G.1 G.2 e8063 e7731 :=
  baseFull (.check_app e1340 e2423 e1317 e51 e1316 e51 e7731 (h18966 c98) (.inl rfl) (h3868) (fun h => (h rfl).elim) (by exact plugCorrect [e2423] rfl e1316 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18968 (c98 : G.1.constType 961 0 e1317 0) : Core.Check G.1 G.2 e8090 e7741 :=
  baseFull (.check_app e8063 e4921 e7731 e4904 e7730 e4904 e7741 (h18967 c98) (.inl rfl) (h9530) (fun h => (h rfl).elim) (by exact plugCorrect [e4921] rfl e7730 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18980 (c98 : G.1.constType 961 0 e1317 0) : Core.Check G.1 G.2 e8150 e8201 :=
  baseFull (.check_app e8090 e2818 e7741 e51 e7740 e51 e8201 (h18968 c98) (.inl rfl) (h2612) (fun h => (h rfl).elim) (by exact plugCorrect [e2818] rfl e7740 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18987 (c98 : G.1.constType 961 0 e1317 0) : Core.Check G.1 G.2 e8166 e8203 :=
  baseFull (.check_app e8150 e8159 e8201 e8138 e8200 e8138 e8203 (h18980 c98) (.inl rfl) (h18906) (fun h => (h rfl).elim) (by exact plugCorrect [e8159] rfl e8200 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18989 (c98 : G.1.constType 961 0 e1317 0) : Core.Check G.1 G.2 e8176 e8202 :=
  baseFull (.check_app e8166 e8174 e8203 e8160 e8202 e8160 e8202 (h18987 c98) (.inl rfl) (h18939) (fun h => (h rfl).elim) (by exact plugCorrect [e8174] rfl e8202 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18990  : Core.Check G.1 G.2 e8181 e8161 :=
  baseFull (.check_fvar 6 e8161 ⟨by decide, by decide⟩)

private theorem h18992 (c98 : G.1.constType 961 0 e1317 0) : Core.Check G.1 G.2 e8182 e8195 :=
  baseFull (.check_app e8176 e8181 e8202 e8161 e8195 e8161 e8195 (h18989 c98) (.inl rfl) (h18990) (fun h => (h rfl).elim) (by exact plugCorrect [e8181] rfl e8195 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18994 (c9 : G.1.constType 2 0 e52 0) (c65 : G.1.constType 67 0 e730 0) (c98 : G.1.constType 961 0 e1317 0) : Core.Check G.1 G.2 e8183 e3 :=
  baseFull (.check_app e8165 e8182 e8196 e8195 e3 e8195 e3 (h18964 c9 c65) (.inl rfl) (h18992 c98) (fun h => (h rfl).elim) (by exact plugCorrect [e8182] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18995 (c9 : G.1.constType 2 0 e52 0) (c65 : G.1.constType 67 0 e730 0) (c98 : G.1.constType 961 0 e1317 0) : Core.Check G.1 G.2 e8184 e3 :=
  baseFull (.check_pi e8175 e8183 e8183 e3 e3 7 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8188] rfl e8183 0 (by decide)) (h18941) (.inl rfl) (h18994 c9 c65 c98) (.inl rfl) (by first | exact .limax_same _ | exact .limax_zero_r _ | exact .limax_zero_l _ | exact .limax_one _ _ rfl) ⟨by decide, by decide⟩)

private theorem h18996 (c9 : G.1.constType 2 0 e52 0) (c65 : G.1.constType 67 0 e730 0) (c98 : G.1.constType 961 0 e1317 0) : Core.Check G.1 G.2 e8180 e3 :=
  baseFull (.check_pi e8161 e8179 e8184 e3 e3 6 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8181] rfl e8179 0 (by decide)) (h18924) (.inl rfl) (h18995 c9 c65 c98) (.inl rfl) (by first | exact .limax_same _ | exact .limax_zero_r _ | exact .limax_zero_l _ | exact .limax_one _ _ rfl) ⟨by decide, by decide⟩)

private theorem h18997 (c9 : G.1.constType 2 0 e52 0) (c65 : G.1.constType 67 0 e730 0) (c96 : G.1.constType 959 0 e1294 0) (c98 : G.1.constType 961 0 e1317 0) : Core.Check G.1 G.2 e8172 e3 :=
  baseFull (.check_pi e8160 e8171 e8180 e3 e3 5 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8174] rfl e8171 0 (by decide)) (h18908 c96) (.inl rfl) (h18996 c9 c65 c98) (.inl rfl) (by first | exact .limax_same _ | exact .limax_zero_r _ | exact .limax_zero_l _ | exact .limax_one _ _ rfl) ⟨by decide, by decide⟩)

private theorem h18998 (c9 : G.1.constType 2 0 e52 0) (c63 : G.1.constType 65 0 e719 0) (c65 : G.1.constType 67 0 e730 0) (c96 : G.1.constType 959 0 e1294 0) (c98 : G.1.constType 961 0 e1317 0) : Core.Check G.1 G.2 e8158 e3 :=
  baseFull (.check_pi e8138 e8157 e8172 e3 e3 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8159] rfl e8157 0 (by decide)) (h18876 c63) (.inl rfl) (h18997 c9 c65 c96 c98) (.inl rfl) (by first | exact .limax_same _ | exact .limax_zero_r _ | exact .limax_zero_l _ | exact .limax_one _ _ rfl) ⟨by decide, by decide⟩)

private theorem h18999 (c7 : G.1.constType 0 0 e39 0) (c9 : G.1.constType 2 0 e52 0) (c63 : G.1.constType 65 0 e719 0) (c65 : G.1.constType 67 0 e730 0) (c96 : G.1.constType 959 0 e1294 0) (c98 : G.1.constType 961 0 e1317 0) : Core.Check G.1 G.2 e8124 e3 :=
  baseFull (.check_pi e51 e8123 e8158 e39 e3 3 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e2818] rfl e8123 0 (by decide)) (h866 c7) (.inl rfl) (h18998 c9 c63 c65 c96 c98) (.inl rfl) (by first | exact .limax_same _ | exact .limax_zero_r _ | exact .limax_zero_l _ | exact .limax_one _ _ rfl) ⟨by decide, by decide⟩)

private theorem h19016 (c96 : G.1.constType 959 0 e1294 0) : Core.Check G.1 G.2 e8210 e3 :=
  baseFull (.check_pi e8160 e8209 e8175 e3 e3 5 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8174] rfl e8209 0 (by decide)) (h18908 c96) (.inl rfl) (h18941) (.inl rfl) (by first | exact .limax_same _ | exact .limax_zero_r _ | exact .limax_zero_l _ | exact .limax_one _ _ rfl) ⟨by decide, by decide⟩)

private theorem h19017 (c63 : G.1.constType 65 0 e719 0) (c96 : G.1.constType 959 0 e1294 0) : Core.Check G.1 G.2 e8208 e3 :=
  baseFull (.check_pi e8138 e8207 e8210 e3 e3 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8159] rfl e8207 0 (by decide)) (h18876 c63) (.inl rfl) (h19016 c96) (.inl rfl) (by first | exact .limax_same _ | exact .limax_zero_r _ | exact .limax_zero_l _ | exact .limax_one _ _ rfl) ⟨by decide, by decide⟩)

private theorem h19018 (c7 : G.1.constType 0 0 e39 0) (c63 : G.1.constType 65 0 e719 0) (c96 : G.1.constType 959 0 e1294 0) : Core.Check G.1 G.2 e8130 e3 :=
  baseFull (.check_pi e51 e8129 e8208 e39 e3 3 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e2818] rfl e8129 0 (by decide)) (h866 c7) (.inl rfl) (h19017 c63 c96) (.inl rfl) (by first | exact .limax_same _ | exact .limax_zero_r _ | exact .limax_zero_l _ | exact .limax_one _ _ rfl) ⟨by decide, by decide⟩)

private theorem h19019 (c7 : G.1.constType 0 0 e39 0) (c9 : G.1.constType 2 0 e52 0) (c63 : G.1.constType 65 0 e719 0) (c65 : G.1.constType 67 0 e730 0) (c96 : G.1.constType 959 0 e1294 0) (c98 : G.1.constType 961 0 e1317 0) : Core.Check G.1 G.2 e8131 e3 :=
  baseFull (.check_pi e8124 e8130 e8130 e3 e3 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8204] rfl e8130 0 (by decide)) (h18999 c7 c9 c63 c65 c96 c98) (.inl rfl) (h19018 c7 c63 c96) (.inl rfl) (by first | exact .limax_same _ | exact .limax_zero_r _ | exact .limax_zero_l _ | exact .limax_one _ _ rfl) ⟨by decide, by decide⟩)

private theorem h19020 (c7 : G.1.constType 0 0 e39 0) (c9 : G.1.constType 2 0 e52 0) (c63 : G.1.constType 65 0 e719 0) (c64 : G.1.constType 66 0 e723 0) (c65 : G.1.constType 67 0 e730 0) (c96 : G.1.constType 959 0 e1294 0) (c97 : G.1.constType 960 0 e1301 0) (c98 : G.1.constType 961 0 e1317 0) : Core.Check G.1 G.2 e8132 e3 :=
  baseFull (.check_pi e8113 e8131 e8131 e3 e3 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8137] rfl e8131 0 (by decide)) (h18835 c64 c97) (.inl rfl) (h19019 c7 c9 c63 c65 c96 c98) (.inl rfl) (by first | exact .limax_same _ | exact .limax_zero_r _ | exact .limax_zero_l _ | exact .limax_one _ _ rfl) ⟨by decide, by decide⟩)

private theorem h19021 (c7 : G.1.constType 0 0 e39 0) (c9 : G.1.constType 2 0 e52 0) (c63 : G.1.constType 65 0 e719 0) (c64 : G.1.constType 66 0 e723 0) (c65 : G.1.constType 67 0 e730 0) (c96 : G.1.constType 959 0 e1294 0) (c97 : G.1.constType 960 0 e1301 0) (c98 : G.1.constType 961 0 e1317 0) : Core.Check G.1 G.2 e8106 e3 :=
  baseFull (.check_pi e8087 e8105 e8132 e39 e3 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e8110] rfl e8105 0 (by decide)) (h18772 c7 c63 c96) (.inl rfl) (h19020 c7 c9 c63 c64 c65 c96 c97 c98) (.inl rfl) (by first | exact .limax_same _ | exact .limax_zero_r _ | exact .limax_zero_l _ | exact .limax_one _ _ rfl) ⟨by decide, by decide⟩)

private theorem h19022 (c7 : G.1.constType 0 0 e39 0) (c9 : G.1.constType 2 0 e52 0) (c63 : G.1.constType 65 0 e719 0) (c64 : G.1.constType 66 0 e723 0) (c65 : G.1.constType 67 0 e730 0) (c96 : G.1.constType 959 0 e1294 0) (c97 : G.1.constType 960 0 e1301 0) (c98 : G.1.constType 961 0 e1317 0) : Core.Check G.1 G.2 e8084 e3 :=
  baseFull (.check_pi e4904 e8083 e8106 e39 e3 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4921] rfl e8083 0 (by decide)) (h9498 c7 c63) (.inl rfl) (h19021 c7 c9 c63 c64 c65 c96 c97 c98) (.inl rfl) (by first | exact .limax_same _ | exact .limax_zero_r _ | exact .limax_zero_l _ | exact .limax_one _ _ rfl) ⟨by decide, by decide⟩)

private theorem h19023 (c7 : G.1.constType 0 0 e39 0) (c9 : G.1.constType 2 0 e52 0) (c63 : G.1.constType 65 0 e719 0) (c64 : G.1.constType 66 0 e723 0) (c65 : G.1.constType 67 0 e730 0) (c96 : G.1.constType 959 0 e1294 0) (c97 : G.1.constType 960 0 e1301 0) (c98 : G.1.constType 961 0 e1317 0) : Core.Check G.1 G.2 e1367 e3 :=
  baseFull (.check_pi e51 e1366 e8084 e39 e3 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e2423] rfl e1366 0 (by decide)) (h866 c7) (.inl rfl) (h19022 c7 c9 c63 c64 c65 c96 c97 c98) (.inl rfl) (by first | exact .limax_same _ | exact .limax_zero_r _ | exact .limax_zero_l _ | exact .limax_one _ _ rfl) ⟨by decide, by decide⟩)

def formerType : Expr := e1294
theorem formerFormed (c7 : G.1.constType 0 0 e39 0) (c63 : G.1.constType 65 0 e719 0) : HasSort G formerType (Level.succ Level.zero) := ⟨_,h17625 c7 c63,.inl rfl⟩
def reflType : Expr := e1301
theorem reflFormed (c7 : G.1.constType 0 0 e39 0) (c63 : G.1.constType 65 0 e719 0) (c64 : G.1.constType 66 0 e723 0) (c96 : G.1.constType 959 0 e1294 0) : HasSort G reflType Level.zero := ⟨_,h17720 c7 c63 c64 c96,.inl rfl⟩
def nextType : Expr := e1317
theorem nextFormed (c7 : G.1.constType 0 0 e39 0) (c9 : G.1.constType 2 0 e52 0) (c63 : G.1.constType 65 0 e719 0) (c65 : G.1.constType 67 0 e730 0) (c96 : G.1.constType 959 0 e1294 0) : HasSort G nextType Level.zero := ⟨_,h17856 c7 c9 c63 c65 c96,.inl rfl⟩
def recursorType : Expr := e1367
theorem recursorFormed (c7 : G.1.constType 0 0 e39 0) (c9 : G.1.constType 2 0 e52 0) (c63 : G.1.constType 65 0 e719 0) (c64 : G.1.constType 66 0 e723 0) (c65 : G.1.constType 67 0 e730 0) (c96 : G.1.constType 959 0 e1294 0) (c97 : G.1.constType 960 0 e1301 0) (c98 : G.1.constType 961 0 e1317 0) : HasSort G recursorType Level.zero := ⟨_,h19023 c7 c9 c63 c64 c65 c96 c97 c98,.inl rfl⟩
def reflRhs : Expr := e7939
def nextRhs : Expr := e8051
def parameters : List Expr := [e7674,e7682]
def indices : List Expr := [e7679,e7684]
def paramDomains : List Expr := [e51,e7678]
def allDomains : List Expr := [e51,e7678,e51,e7680]
def minors : List Expr := [e7856,e7857]
def prefixVars : List Expr := [e7674,e7682,e7698,e7856,e7857]
def motive : Expr := e7698
def motiveType : Expr := e7697
def major : Expr := e7865
def majorType : Expr := e7688
def atMajor : Expr := e7866
def reflMinorType : Expr := e7718
def nextMinorType : Expr := e7855
def reflResult : Expr := e7709
def nextResult : Expr := e7768
def reflLhs : Expr := e7717
def nextLhs : Expr := e7809
def reflBody : Expr := e7856
def nextBody : Expr := e7946
def reflOpen : Expr := e7856
def nextTail : Expr := e7947
def reflCtorApp : Expr := e7715
def nextCtorApp : Expr := e7807
def reflMinor : Expr := e7856
def nextMinor : Expr := e7857
def reflAtMotive : Expr := e7718
def nextAtMotive : Expr := e7814
def reflIndices : List Expr := [e7674,e7708]
def nextIndices : List Expr := [e7763,e7767]
def nextDomains : List Expr := [e51,e7757,e7760,e7762]
def nextFields : List Expr := [e7756,e7759,e7769,e7770]
def nextHyps : List Expr := [e7813]
def nextCalls : List Expr := [e7942]
end VLean.TermAdmission.NatLeBelowTyping

namespace VLean.TermAdmission.NatLeBelow
open Core Core.Admission Core.Families Core.Families.Example CoreSoundness
open Core.Recursive (baseFull)
open NatLeBelowTyping
open NatLeFamily (P leAt)
open Core.Families.Example.Natural (N L S)

def root : ConLeche.Name := ConLeche.natName.str "le" |>.str "below"
def reflCtor : Constructor := ⟨⟨960,root.str "refl",reflType⟩,0,reflRhs⟩
def nextCtor : Constructor := ⟨⟨961,root.str "step",nextType⟩,4,nextRhs⟩
def member : Member := ⟨⟨959,root,formerType⟩,2,[reflCtor,nextCtor],⟨966,root.str "rec",recursorType⟩,false⟩
def block : Block := ⟨0,2,[member],true,false⟩

private abbrev F := Expr.const 959 []
private abbrev R := Expr.const 966 []
private abbrev p := parameters[0]?.getD P
private abbrev mp := parameters[1]?.getD P
private abbrev idx := indices[0]?.getD P
private abbrev H := indices[1]?.getD P
private abbrev x := nextFields[0]?.getD P
private abbrev h := nextFields[1]?.getD P
private abbrev ih := nextFields[2]?.getD P
private abbrev aih := nextFields[3]?.getD P
private abbrev mf := nextHyps[0]?.getD P
private abbrev w := nextDomains[2]?.getD P
private abbrev ah := nextDomains[3]?.getD P
private abbrev xh := nextDomains[1]?.getD P

variable {G : Context} {roles : Roles} {ann : Nat → Option Nat}

abbrev ΓF (G : Context) (roles : Roles) := withTypes G block roles block.formers
abbrev ΓR (G : Context) (roles : Roles) := withTypes G block roles block.entries

structure Reads (G : Context) : Prop where
  nat : G.1.constType 0 0 (.sort L) 0
  succ : G.1.constType 2 0 (.pi N N) 0
  le : G.1.constType 65 0 NatLeFamily.formerType 0
  refl : G.1.constType 66 0 NatLeFamily.reflType 0
  next : G.1.constType 67 0 NatLeFamily.stepType 0

theorem Reads.staged (s : Reads G) {es : List Entry} :
    Reads (withTypes G block roles es) := ⟨.inl s.nat,.inl s.succ,.inl s.le,.inl s.refl,.inl s.next⟩

private theorem typeF : (ΓF G roles).1.constType 959 0 formerType 0 :=
  .inr ⟨_,.head _,rfl,rfl,rfl⟩
private theorem typeFR : (ΓR G roles).1.constType 959 0 formerType 0 :=
  .inr ⟨_,.head _,rfl,rfl,rfl⟩
private theorem typeRefl : (ΓR G roles).1.constType 960 0 reflType 0 :=
  .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩
private theorem typeNext : (ΓR G roles).1.constType 961 0 nextType 0 :=
  .inr ⟨_,.tail _ (.tail _ (.head _)),rfl,rfl,rfl⟩
private theorem typeR : (ΓR G roles).1.constType 966 0 recursorType 0 :=
  .inr ⟨_,.tail _ (.tail _ (.tail _ (.head _))),rfl,rfl,rfl⟩

private theorem formFormer (s : Reads G) : HasSort G formerType L :=
  NatLeBelowTyping.formerFormed s.nat s.le
private theorem formRefl (s : Reads G) : HasSort (ΓF G roles) reflType .zero :=
  NatLeBelowTyping.reflFormed (.inl s.nat) (.inl s.le) (.inl s.refl) typeF
private theorem formNext (s : Reads G) : HasSort (ΓF G roles) nextType .zero :=
  NatLeBelowTyping.nextFormed (.inl s.nat) (.inl s.succ) (.inl s.le) (.inl s.next) typeF
private theorem formRec (s : Reads G) : HasSort (ΓR G roles) recursorType .zero :=
  NatLeBelowTyping.recursorFormed (.inl s.nat) (.inl s.succ) (.inl s.le) (.inl s.refl)
    (.inl s.next) typeFR typeRefl typeNext

private def peel : Expr → Expr × List Expr
  | .app f a => ((peel f).1,(peel f).2 ++ [a])
  | e => (e,[])

private theorem computedSpine (e : Expr) : Spine e (peel e).1 (peel e).2 := by
  induction e <;> first | exact .spine_head _ (fun _ _ h => nomatch h) | exact .spine_app _ _ _ _ (by assumption)

local macro "stripBinder" : tactic => `(tactic|(
  intro need
  first
  | exact False.elim (by omega)
  | refine .keep (computedSpine _) ?_
    intro c us eq
    cases eq <;> simp_all [peel]))
local macro "openBinder" : tactic => `(tactic|(
  refine .pi (.inl rfl) ?_ (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
      (by simp [Core.TermScoped,Expr.lbr,Expr.fvb]) rfl (plugCorrect _ rfl _ 0 (by decide)) ?_
  · stripBinder))

private theorem formerOpens (h0 : ann 0 = none) (h65 : ann 65 = none) :
    Opens ann (ΓF G roles) false 0 formerType (parameters ++ indices) allDomains P := by
  openBinder
  openBinder
  openBinder
  openBinder
  exact .nil _ rfl

private theorem reflOpens (h0 : ann 0 = none) :
    Opens ann (ΓF G roles) true 2 reflType parameters paramDomains reflResult := by
  openBinder
  openBinder
  exact .nil _ rfl

private theorem nextOpens (h0 : ann 0 = none) (h65 : ann 65 = none) (hf : ann 959 = none) :
    Opens ann (ΓF G roles) true 2 nextType (parameters ++ nextFields) (paramDomains ++ nextDomains) nextResult := by
  openBinder
  openBinder
  openBinder
  openBinder
  openBinder
  openBinder
  exact .nil _ rfl


-- Both rule equations are application spines over a typed recursor or
-- a typed local. They use inference, so the arguments need no premises here.
private def spineInfer (read : Nat → Option Expr) : Expr → Option Expr
  | .const c [] => read c
  | .fvar _ t => if t.lbr = 0 then some t else none
  | .app f x => do
      let .pi _ bt ← spineInfer read f | none
      let T := plug [x] 0 bt
      if bt.lbr ≤ 1 ∧ x.lbr = 0 ∧ T.lbr = 0 then some T else none
  | _ => none

private theorem spineInferSound {read : Nat → Option Expr}
    (stored : ∀ c t, read c = some t → G.1.constType c 0 t 0 ∧
      t.lbr = 0 ∧ t.fvb = 0 ∧ exprLpb t = 0) :
    ∀ e T, e.lbr = 0 → spineInfer read e = some T → Core.Infer G.1 G.2 e T := by
  intro e
  induction e with
  | const c us =>
    intro T lc hit
    cases us with
    | nil =>
      obtain ⟨cf,lbr,fvb,lpb⟩ := stored c T hit
      exact baseFull (.infer_const c 0 0 [] T T rfl cf (.linsts_skip _ _ fvb lpb) ⟨rfl,lbr⟩)
    | cons _ _ => cases hit
  | fvar d t =>
    intro T lc hit
    simp only [spineInfer] at hit
    split at hit
    · obtain rfl := Option.some.inj hit
      exact baseFull (.infer_fvar _ _ ⟨rfl,by assumption⟩)
    · contradiction
  | app f x ih _ =>
    intro T lc hit
    simp only [spineInfer,Bind.bind,Option.bind] at hit
    cases seen : spineInfer read f with
    | none => simp [seen] at hit
    | some ft =>
      cases ft <;> simp [seen] at hit
      case pi A B =>
        obtain ⟨guard,rfl⟩ := hit
        have lf : f.lbr = 0 := (Nat.max_eq_zero_iff.mp lc).1
        exact appInfer (Γ := G) (A := A) (B := B) (ih _ lf seen) guard.2.1 guard.1
          ⟨lc,guard.2.2⟩
  | _ => intro T lc hit; cases hit

private def readsRec (i : Nat) : Option Expr := if i = 966 then some recursorType else none

private theorem inferRecApp {e T : Expr} (run : spineInfer readsRec e = some T)
    (lc : e.lbr = 0) : Infer (ΓR G roles).1 (ΓR G roles).2 e T := by
  apply spineInferSound (read := readsRec) ?_ e T lc run
  intro c t hit
  unfold readsRec at hit
  split at hit
  · rename_i eq
    subst c
    obtain rfl := Option.some.inj hit
    exact ⟨typeR,rfl,rfl,rfl⟩
  · contradiction

private def lamBody : Nat → Expr → Expr
  | k+1, .lam _ b => lamBody k b
  | _, e => e

private theorem eqRefl :
    IndexedEquation (ΓR G roles) 0 prefixVars [] reflIndices R reflCtorApp reflRhs := by
  constructor
  refine ⟨reflRhs,lamBody 5 reflRhs,reflBody,reflAtMotive,reflAtMotive,.linsts_skip _ _ rfl rfl,?_,?_,?_,?_,.inl rfl⟩
  · repeat' first | exact .lam_tail_nil _ | apply LamTail.lam_tail_step
  · exact plugCorrect _ rfl _ 0 (by decide)
  · exact inferRecApp rfl rfl
  · exact inferRecApp rfl rfl

private theorem eqNext :
    IndexedEquation (ΓR G roles) 0 prefixVars nextFields nextIndices R nextCtorApp nextRhs := by
  constructor
  refine ⟨nextRhs,lamBody 9 nextRhs,nextTail,nextAtMotive,nextAtMotive,.linsts_skip _ _ rfl rfl,?_,?_,?_,?_,.inl rfl⟩
  · repeat' first | exact .lam_tail_nil _ | apply LamTail.lam_tail_step
  · exact plugCorrect _ rfl _ 0 (by decide)
  · exact inferRecApp rfl rfl
  · exact inferRecApp rfl rfl


local macro "occursFalse" : tactic => `(tactic|
  repeat' first
  | exact .occurs_leaf _ _ rfl
  | exact .occurs_const _ _ _ _ (.ind_member_snoc _ _ _ [] false (.ind_member_nil _))
  | refine .occurs_app _ _ _ false false ?_ ?_
  | refine .occurs_pi _ _ _ false false ?_ ?_)

local macro "localsOrdered" : tactic => `(tactic|
  repeat' first | exact .locals_after_nil _ | refine .locals_after_snoc _ _ _ _ (by decide) (by decide) ?_)

private theorem nextInd : IndApp w [F] 0 [] parameters 2 :=
  .ind_app _ _ _ (parameters ++ [x,h]) _ 959 _ [] [] (IotaWitness.spine 959 [] (parameters ++ [x,h]))
    (.get_last [] _ 0 rfl)
    (.ind_args_snoc (parameters ++ [x]) _ _ h
      (.ind_args_snoc parameters _ _ x (.ind_args_base _ _) (by occursFalse)) (by occursFalse)) rfl

private theorem wOccurs : Occurs w [F] true := by
  repeat' first
  | exact .occurs_const _ _ _ _ (.ind_member_snoc _ _ _ [] false (.ind_member_nil _))
  | exact .occurs_leaf _ _ rfl
  | refine .occurs_app _ _ _ true false ?_ ?_

private theorem wUniform : Uniform w [F] parameters [] := by
  refine .uniform_app _ _ _ _ _ ?_ (.uniform_plain _ _ _ _ (by occursFalse))
  refine .uniform_app _ _ _ _ _ ?_ (.uniform_plain _ _ _ _ (by occursFalse))
  exact .uniform_target _ _ _ _ 0 (.ind_app _ _ _ parameters _ 959 _ [] []
    (IotaWitness.spine 959 [] parameters) (.get_last [] _ 0 rfl) (.ind_args_base _ _) rfl)

private theorem recursiveFields :
    RecursiveFields ann (ΓF G roles) block member parameters (max (arrayFvb nextFields) (arrayFvb prefixVars))
      motive (apps R prefixVars) nextFields nextDomains nextHyps nextCalls nextDomains [ih] true := by
  refine .plain [x,h,ih] [N,xh,w] nextHyps nextCalls [N,xh,w] [ih] aih ah true ?_ (by occursFalse)
  refine .recursive [x,h] [N,xh] [] [] [N,xh] [] [] [] [x,h] ih w w w
    (.app (apps motive [x,h]) ih) (apps R (prefixVars ++ [x,h,ih])) 12 false
    ?_ ?_ rfl nextInd (.close_pi_nil _ rfl) (.close_lam_nil _ rfl)
  · exact .plain [x] [N] [] [] [N] [] h xh false
      (.plain [] [] [] [] [] [] x N false .nil (by occursFalse)) (by occursFalse)
  · exact ⟨wOccurs,wUniform,.locals_after_nil _,.nil _ rfl,.inl rfl,by simp⟩

private theorem fieldsSeparated : RecursiveSeparation nextFields nextDomains [ih] nextIndices := by
  constructor
  · intro i j d T D hi hr lt hj
    have hi' : i < 4 := (List.getElem?_eq_some_iff.mp hi).1
    have hj' : j < 4 := (List.getElem?_eq_some_iff.mp hj).1
    have split : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases split with rfl | rfl | rfl
    · have eq : Expr.fvar d T = x := (Option.some.inj hi).symm
      rw [eq] at hr
      have ne : x ≠ ih := fun z => nomatch z
      exact (ne (List.mem_singleton.mp hr)).elim
    · have eq : Expr.fvar d T = h := (Option.some.inj hi).symm
      rw [eq] at hr
      have ne : h ≠ ih := fun z => nomatch z
      exact (ne (List.mem_singleton.mp hr)).elim
    · have eqW := Option.some.inj hi
      cases eqW
      have j3 : j = 3 := by omega
      subst j
      obtain rfl := Option.some.inj hj
      rfl
  · intro d T mem idx' hi
    have eq := List.mem_singleton.mp mem
    cases eq
    simp [nextIndices] at hi
    rcases hi with rfl | rfl <;> rfl

private theorem sortX (s : Reads G) : Core.Check (ΓF G roles).1 (ΓF G roles).2 N (.sort L) :=
  NatAddWitnessCases.fixedConst (.inl s.nat) rfl rfl rfl
private theorem sortLH (s : Reads G) {z : Expr} (cz : Core.Check (ΓF G roles).1 (ΓF G roles).2 z N)
    (cl : z.lbr = 0) : Core.Check (ΓF G roles).1 (ΓF G roles).2 (leAt p z) P :=
  NatLeFamily.leChecked (G := ΓF G roles) (.inl s.le) (NatLeFamily.fvarChecked 0 N rfl) cz rfl cl

private theorem sortW (s : Reads G) : Core.Check (ΓF G roles).1 (ΓF G roles).2 w P := by
  have f : Core.Check (ΓF G roles).1 (ΓF G roles).2 F formerType :=
    NatAddWitnessCases.fixedConst typeF rfl rfl rfl
  have a : Core.Check (ΓF G roles).1 (ΓF G roles).2 (.app F p)
      (.pi e7678 (.pi N (.pi (leAt p (.bvar 0)) P))) :=
    appCheck (Γ := ΓF G roles) (A := N) (B := e1293)
    f (NatLeFamily.fvarChecked 0 N rfl) rfl (by decide) ⟨rfl,rfl⟩
  have b : Core.Check (ΓF G roles).1 (ΓF G roles).2 (apps F [p,mp]) (.pi N (.pi (leAt p (.bvar 0)) P)) :=
    appCheck (Γ := ΓF G roles) (A := e7678) (B := .pi N (.pi (leAt p (.bvar 0)) P))
    a (NatLeFamily.fvarChecked 1 e7678 rfl) rfl (by decide) ⟨rfl,rfl⟩
  have c : Core.Check (ΓF G roles).1 (ΓF G roles).2 (.app (apps F [p,mp]) x) (.pi xh P) :=
    appCheck (Γ := ΓF G roles) (A := N) (B := .pi (leAt p (.bvar 0)) P)
    b (NatLeFamily.fvarChecked 8 N rfl) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := ΓF G roles) (A := xh) (B := P) c
    (NatLeFamily.fvarChecked 9 xh rfl) rfl (by decide) ⟨rfl,rfl⟩

private theorem sortAH : Core.Check (ΓF G roles).1 (ΓF G roles).2 ah P := by
  have a := appCheck (Γ := ΓF G roles) (A := N) (B := .pi (leAt p (.bvar 0)) P)
    (NatLeFamily.fvarChecked 1 e7678 rfl) (NatLeFamily.fvarChecked 8 N rfl) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := ΓF G roles) (A := xh) (B := P)
    a (NatLeFamily.fvarChecked 9 xh rfl) rfl (by decide) ⟨rfl,rfl⟩

private theorem sortFields (s : Reads G) :
    IndexedFieldSorts (ΓF G roles) nextFields nextDomains nextIndices .zero [L,.zero,.zero,.zero] false := by
  refine ⟨rfl,?_,?_⟩
  · intro i d l hd hl
    have small : i < 4 := (List.getElem?_eq_some_iff.mp hd).1
    have c : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases c with rfl | rfl | rfl | rfl <;>
      obtain rfl := Option.some.inj hd <;> obtain rfl := Option.some.inj hl
    · exact ⟨⟨_,sortX s,.inl rfl⟩,.inl .lz_zero⟩
    · exact ⟨⟨_,sortLH s (NatLeFamily.fvarChecked 8 N rfl) rfl,.inl rfl⟩,.inl .lz_zero⟩
    · exact ⟨⟨_,sortW s,.inl rfl⟩,.inl .lz_zero⟩
    · exact ⟨⟨_,sortAH,.inl rfl⟩,.inl .lz_zero⟩
  · simp only [Bool.false_eq_true,false_iff]
    intro all
    have no := all 0 x L rfl rfl
    rcases no with hz | his
    · cases hz
    · simp only [nextIndices,List.mem_cons,List.mem_nil_iff,or_false] at his
      rcases his with hs | hp
      · cases hs
      · cases hp

local macro "closeConcrete" : tactic => `(tactic|
  simp [Example.closable,Example.agrees,Example.close,Example.bind,apps,Expr.lbr,Expr.fvb,
    recursiveFamily,block,member,universes,parameters,indices,prefixVars,nextFields,nextHyps,p,mp,idx,H,
    x,h,ih,aih,mf,motive,motiveType,major,majorType,atMajor,reflMinor,nextMinor,nextIndices,nextCalls,exprLpb] <;>
   repeat' first | exact rfl | decide | constructor)

private theorem paramIndependent : ∀ a ∈ paramDomains, Occurs a [F] false := by
  intro a ha
  simp only [paramDomains,List.mem_cons,List.mem_nil_iff,or_false] at ha
  rcases ha with rfl | rfl <;> occursFalse

private theorem reflCert (s : Reads G) (h0 : ann 0 = none) :
    RecursiveConstructor ann (ΓF G roles) (ΓR G roles) block member reflCtor parameters prefixVars
      motive reflMinor .zero true false := by
  refine ⟨⟨.zero,formRefl s⟩,reflType,[],paramDomains,[],reflIndices,[],[],[],[],3,reflMinorType,[],
    ⟨.linst_skip _ _ rfl rfl,reflOpens h0,rfl,rfl,rfl,?_,.locals_after_nil _,paramIndependent,?_⟩,
    ⟨rfl,?_,?_⟩,.nil,by simp [RecursiveSeparation],⟨rfl,.locals_after_nil _,.close_pi_nil _ rfl,?_⟩,eqRefl⟩
  · exact (.locals_after_snoc [p] _ _ _ (by decide) (by decide) (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil (0))))
  · intro a ha
    simp only [reflIndices,List.mem_cons,List.mem_nil_iff,or_false] at ha
    rcases ha with rfl | rfl <;> occursFalse
  · intro i d l hd; simp at hd
  · simp
  · exact closeLams [nextMinor,reflMinor,motive,mp,p] _ (by closeConcrete)

private theorem nextCert (s : Reads G) (h0 : ann 0 = none) (h65 : ann 65 = none) (hf : ann 959 = none) :
    RecursiveConstructor ann (ΓF G roles) (ΓR G roles) block member nextCtor parameters prefixVars
      motive nextMinor .zero false true := by
  refine ⟨⟨.zero,formNext s⟩,nextType,nextFields,paramDomains,nextDomains,nextIndices,nextHyps,nextCalls,nextDomains,
    [ih],4,nextMinorType,[L,.zero,.zero,.zero],⟨.linst_skip _ _ rfl rfl,nextOpens h0 h65 hf,rfl,rfl,rfl,
    ?_,?_,paramIndependent,?_⟩,sortFields s,recursiveFields,fieldsSeparated,⟨rfl,?_,?_,?_⟩,eqNext⟩
  · exact (.locals_after_snoc [p,mp,x,h,ih] _ _ _ (by decide) (by decide) (.locals_after_snoc [p,mp,x,h] _ _ _ (by decide) (by decide) (.locals_after_snoc [p,mp,x] _ _ _ (by decide) (by decide) (.locals_after_snoc [p,mp] _ _ _ (by decide) (by decide) (.locals_after_snoc [p] _ _ _ (by decide) (by decide) (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil (0))))))))
  · exact (.locals_after_snoc [x,h,ih] _ _ _ (by decide) (by decide) (.locals_after_snoc [x,h] _ _ _ (by decide) (by decide) (.locals_after_snoc [x] _ _ _ (by decide) (by decide) (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil (arrayFvb prefixVars))))))
  · intro a ha
    simp only [nextIndices,List.mem_cons,List.mem_nil_iff,or_false] at ha
    rcases ha with rfl | rfl <;> occursFalse
  · exact (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil (max (arrayFvb nextFields) (arrayFvb prefixVars))))
  · exact closePis [mf,aih,ih,h,x] _ (by closeConcrete)
  · exact closeLams [aih,ih,h,x,nextMinor,reflMinor,motive,mp,p] _ (by closeConcrete)

theorem certificate (s : Reads G) (h0 : ann 0 = none) (h65 : ann 65 = none) (hf : ann 959 = none) :
    RecursiveMember roles ann (withColumns G block roles) block member := by
  let base := withColumns G block roles
  have t : Reads base := ⟨s.nat,s.succ,s.le,s.refl,s.next⟩
  refine ⟨rfl,rfl,⟨L,formFormer t⟩,by occursFalse,.zero,.zero,parameters,indices,paramDomains,[N,e7680],
    minors,2,7,formerType,P,motiveType,[true,false],[false,true],
    ⟨rfl,rfl,rfl,.linst_skip _ _ rfl rfl,formerOpens h0 h65,?_,.inl rfl,.inl rfl⟩,⟨rfl,rfl⟩,
    rfl,rfl,rfl,rfl,?_,⟨?_,?_,?_,?_⟩⟩
  · intro d hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
    rcases hd with rfl | rfl
    · exact ⟨L,_,sortX t,.inl rfl⟩
    · exact ⟨.zero,_,sortLH t (NatLeFamily.fvarChecked 5 N rfl) rfl,.inl rfl⟩
  · intro i c x erased rec hc hm he hr
    match i,hc,hm,he,hr with
    | 0,hc,hm,he,hr =>
      obtain rfl := Option.some.inj hc
      obtain rfl := Option.some.inj hm
      obtain rfl := Option.some.inj he
      obtain rfl := Option.some.inj hr
      exact reflCert t h0
    | 1,hc,hm,he,hr =>
      obtain rfl := Option.some.inj hc
      obtain rfl := Option.some.inj hm
      obtain rfl := Option.some.inj he
      obtain rfl := Option.some.inj hr
      exact nextCert t h0 h65 hf
  · exact (.locals_after_snoc [p,mp,motive,reflMinor,nextMinor,idx,H] _ _ _ (by decide) (by decide) (.locals_after_snoc [p,mp,motive,reflMinor,nextMinor,idx] _ _ _ (by decide) (by decide) (.locals_after_snoc [p,mp,motive,reflMinor,nextMinor] _ _ _ (by decide) (by decide) (.locals_after_snoc [p,mp,motive,reflMinor] _ _ _ (by decide) (by decide) (.locals_after_snoc [p,mp,motive] _ _ _ (by decide) (by decide) (.locals_after_snoc [p,mp] _ _ _ (by decide) (by decide) (.locals_after_snoc [p] _ _ _ (by decide) (by decide) (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil (0))))))))))
  · exact closePis [H,idx] _ (by closeConcrete)
  · exact closePis [major,H,idx,nextMinor,reflMinor,motive,mp,p] _ (by closeConcrete)
  · exact ⟨.zero,NatLeBelowTyping.h19023 (.inl t.nat) (.inl t.succ) (.inl t.le) (.inl t.refl)
      (.inl t.next) typeFR typeRefl typeNext⟩

private theorem typeBounds : ∀ e ∈ block.entries, Closed e.universes e.constant.type := by
  intro e he
  change e ∈ [⟨member.former,.former 0,0⟩,⟨reflCtor.toConstant,.ctor 0 0,0⟩,
    ⟨nextCtor.toConstant,.ctor 0 1,0⟩,⟨member.recursor,.recursor 0,0⟩] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl,by decide⟩

private theorem ruleBounds : ∀ c ∈ member.ctors, Closed 0 c.rhs := by
  intro c hc
  change c ∈ [reflCtor,nextCtor] at hc
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hc
  rcases hc with rfl | rfl <;> exact ⟨rfl,rfl,by decide⟩

theorem familyStep (s : Reads G) (h0 : ann 0 = none) (h65 : ann 65 = none) (hf : ann 959 = none) :
    FamilyStep roles ann G block (published roles G block) :=
  .recursive member (certificate s h0 h65 hf) (by decide) (by decide) rfl typeBounds ruleBounds

private def sourceNames : Names :=
  ⟨fun i => match i with
    | 0 => ConLeche.natName
    | 2 => ConLeche.natName.str "succ"
    | 65 => NatLeFamily.root
    | 66 => NatLeFamily.root.str "refl"
    | 67 => NatLeFamily.root.str "step"
    | 959 => root
    | 960 => reflCtor.name
    | 961 => nextCtor.name
    | 966 => member.recursor.name
    | _ => .num .anonymous i,
   .num .anonymous⟩

example :
    ArithmeticCertificateData.declarations.find? (fun d => d.names.contains root) =
      some (.indDecl
        [.indInfo (member.former.translate sourceNames []) ⟨false,[],0,0,[],false⟩,
         .ctorInfo (reflCtor.toConstant.translate sourceNames []) 2 0 root,
         .ctorInfo (nextCtor.toConstant.translate sourceNames []) 2 4 root,
         indexedRecursorInfo block member sourceNames] 2) := by decide

private theorem namesUnprotected : ∀ e ∈ block.entries, e.constant.name ∉ Reserved.protectedNames := by
  intro e he
  change e ∈ [⟨member.former,.former 0,0⟩,⟨reflCtor.toConstant,.ctor 0 0,0⟩,
    ⟨nextCtor.toConstant,.ctor 0 1,0⟩,⟨member.recursor,.recursor 0,0⟩] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> decide

theorem reached {prior : List Declaration} (earlier : Admits prior G)
    (fresh : ∀ e ∈ block.entries, Fresh G e.constant.index)
    (new : NewNames prior (.family block)) (s : Reads G)
    (h0 : Reserved.annotations (canonical prior) 0 = none)
    (h65 : Reserved.annotations (canonical prior) 65 = none)
    (hf : Reserved.annotations (canonical prior) 959 = none) :
    Admits (.family block :: prior) (published (Reserved.roles (canonical prior)) G block) :=
  .family earlier fresh new (fun e mem pin => (namesUnprotected e mem pin).elim)
    (familyStep s h0 h65 hf)

end VLean.TermAdmission.NatLeBelow
