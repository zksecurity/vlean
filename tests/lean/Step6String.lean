import Init

theorem stringEmptyEq : "" = String.ofList [] := rfl
theorem stringScalarsEq :
    "\u0000é🙂éabc🙂" = String.ofList [Char.ofNat 0, Char.ofNat 233, Char.ofNat 128578, Char.ofNat 233,
        Char.ofNat 97, Char.ofNat 98, Char.ofNat 99, Char.ofNat 128578] := rfl

theorem stringIota : String.rec (motive := fun _ => Nat) (fun _ _ => 7) "" = 7 := Eq.refl 7

theorem stringLength1 : String.ofList [Char.ofNat 120] = "x" := Eq.refl (String.ofList [Char.ofNat 120])

theorem stringLength6 : String.ofList [Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120] = "xxxxxx" := Eq.refl (String.ofList [Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120])

theorem stringLength7 : String.ofList [Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120] = "xxxxxxx" := Eq.refl (String.ofList [Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120])

theorem stringLength14 : String.ofList [Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120] = "xxxxxxxxxxxxxx" := Eq.refl (String.ofList [Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120])

theorem stringLength15 : String.ofList [Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120] = "xxxxxxxxxxxxxxx" := Eq.refl (String.ofList [Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120, Char.ofNat 120])

def stringOtherHead (xs : List Char) : String := String.ofList xs
theorem stringRightAlias : "" = stringOtherHead [] := rfl
