set_option genSizeOf false

inductive W (α β : Type) : Type
  | mk : (Nat → W α β) → W α β

def N : Type := Nat

inductive T : Type
  | node : W T Nat → W T N → T

#check T.rec_1
#check T.rec_2
