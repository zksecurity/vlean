import Proof.EndToEnd.Prelude.Certify

/-! Recorded answers for the check of `Nat.shiftRight`. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace VLean.EndToEnd.Prelude

check_facts 357 from 0 "
s 0 PProd
s 1 mk
S 0
M 1 1
c 2 1 2
s 0 Nat
c 3
p 1 1
l 2 1
s 3 succ
c 4
v 2 4
a 2 1
a 4 1
a 8 1
c 1 1 2
a 7 5
a 2 1
s 3 below
c 5 1
a 1 10
a 1 9
a 4 1
a 8 1
a 8 10
a 1 3
p 4 1
p 13 1
T 4 5 1
s 0 OfNat
s 6 ofNat
c 7 0
a 1 21
i 0
a 2 1
s 0 instOfNatNat
c 8
a 1 3
a 3 1
T 8 1 27
s 3 brecOn
c 9 1
a 1 26
b 0
a 2 1
s 3 shiftRight
s 10 _f
c 11
a 2 1
b 1
a 2 1
l 35 1
l 36 1
a 25 8
s 3 shiftLeft
s 12 match_1
c 13 1
p 2 39
l 40 1
l 41 1
a 4 1
a 1 14
b 2
a 2 1
a 34 20
l 1 14
l 48 1
a 4 1
a 47 21
a 39 1
s 0 HDiv
s 14 hDiv
c 15 0 0 0
a 1 53
a 1 54
a 1 55
s 0 instHDiv
c 16 0
a 1 57
s 3 instDiv
c 17
a 2 1
a 5 1
j 1 0 32
a 1 18
a 3 1
i 2
a 44 1
a 42 2
a 2 1
a 5 1
l 18 1
l 70 1
l 71 1
a 23 1
a 1 40
l 74 1
l 38 1
l 76 1
a 47 1
a 1 45
l 79 1
l 80 1
D 0 45 1 1 0 1
v 4 81
a 46 1
T 9 1 82
T 10 1 82
s 0 Eq
c 18 1
a 1 84
v 5 85
a 2 1
s 0 HAdd
s 19 hAdd
c 20 0 0 0
a 1 88
a 1 89
a 1 90
s 0 instHAdd
c 21 0
a 1 92
s 0 instAddNat
c 22
a 2 1
a 5 1
v 7 96
a 2 1
i 1
a 78 1
a 76 2
a 2 1
a 5 1
a 17 1
o 0
T 8 2 1
T 9 3 105
v 9 105
a 24 1
a 23 1
p 108 4
T 11 2 1
T 10 7 109
s 3 rec
c 23 2
a 108 81
a 103 1
a 1 75
l 113 1
a 5 1
s 3 zero
c 24
a 114 1
a 118 1
s 0 PUnit
c 25 2
a 2 1
s 3 add
s 26 _f
c 27
a 1 6
s 25 unit
c 28 2
a 2 1
a 5 1
a 1 3
a 12 1
a 124 94
a 126 1
a 130 1
a 128 97
a 123 1
a 120 99
a 2 1
a 5 1
a 15 8
a 1 107
a 3 1
a 1 109
l 27 1
l 140 1
a 15 1
a 1 120
j 1 0 1
a 1 48
W 10 1 49
a 142 1
W 10 44 1 9
s 3 sub
s 29 _f
c 30
a 1 32
a 1 26
a 30 1
a 1 28
a 37 1
a 6 25
a 1 124
a 20 1
a 1 126
l 44 1
l 157 1
a 7 1
a 1 137
j 1 0 1
a 1 59
W 10 1 17 9
c 29
a 1 61
a 161 49
a 2 1
W 10 1 70 10 11
a 163 70
a 81 1
D 8 65 1 1
s 0 Bool
c 31
a 86 1
s 3 ble
c 32
a 1 7
a 1 143
a 4 1
s 31 true
c 33
a 2 1
s 3 casesOn
c 34 0
a 93 133
a 1 149
b 4
a 144 1
b 3
a 2 1
a 99 1
s 3 div
c 35
a 23 4
a 1 22
a 7 1
a 4 1
a 186 25
a 2 1
a 8 1
p 14 1
l 193 1
a 18 1
a 1 162
a 112 163
a 1 171
s 18 ndrec
c 36 0 1
a 1 199
a 1 174
b 5
a 166 1
a 1 170
a 120 1
a 43 172
a 1 42
a 5 1
a 24 1
a 1 20
a 6 1
p 36 1
l 212 1
a 13 1
a 43 188
a 46 1
a 1 42
s 31 noConfusion
c 37 0
a 38 192
a 135 1
a 58 194
a 1 57
a 42 1
a 39 1
a 1 35
a 6 1
a 9 1
a 1 13
a 1 54
a 1 200
l 14 1
a 18 1
a 1 188
s 18 symm
c 38 1
a 1 234
a 1 191
a 1 210
a 1 208
a 6 1
a 1 206
l 43 1
a 46 1
a 147 213
a 1 142
a 67 1
a 150 212
a 1 145
a 48 1
b 6
a 213 1
a 1 217
a 167 1
a 3 46
a 69 1
a 1 65
a 4 1
p 81 1
l 257 1
a 11 1
a 88 13
a 91 1
a 1 87
s 18 refl
c 39 1
a 1 263
a 169 220
a 1 164
a 64 1
a 4 1
l 7 1
a 11 1
a 1 89
a 37 90
a 1 26
a 1 244
a 4 1
a 1 231
l 32 1
l 277 1
a 37 1
a 16 246
a 2 1
l 106 1
l 282 1
l 283 1
v 0 284
a 2 1
v 1 286
a 2 1
a 117 2
a 120 1
a 1 116
v 2 1
a 5 1
a 257 9
a 1 8
a 211 1
a 134 10
a 1 133
a 5 1
a 115 1
a 1 111
a 6 1
T 4 10 1 1 3 4 5 6 7 8 9 10 11 12 13
s 31 false
c 40
a 130 1
a 121 125
p 127 1
l 306 1
a 131 1
a 1 275
a 105 108
p 7 1
l 311 1
a 112 1
a 98 11
a 51 96
l 2 1
a 4 1
a 1 273
a 1 81
a 1 286
l 123 1
a 13 1
a 71 74
p 20 1
l 324 1
a 78 1
a 66 24
a 243 61
a 1 127
a 112 1
a 159 65
a 2 1
a 1 30
a 1 304
l 8 1
a 10 1
a 1 155
a 1 64
a 1 294
l 95 1
l 340 1
a 20 1
a 1 63
l 40 1
l 344 1
l 345 1
a 1 62
a 1 61
a 59 46
v 2 1
a 3 1
a 56 67
T 4 2 1 1 3 4 5 6 7 8 10 13
= 2 14 15
"

check_step 357 using 2 14 15

end VLean.EndToEnd.Prelude
