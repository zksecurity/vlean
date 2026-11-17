mutual
  inductive LeftTree where
    | leaf : LeftTree
    | branch : (Nat → RightTree) → LeftTree
  inductive RightTree where
    | branch : LeftTree → RightTree
end

inductive SmallChoice : Prop where
  | left : SmallChoice
  | right : SmallChoice
