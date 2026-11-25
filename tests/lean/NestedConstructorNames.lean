set_option genSizeOf false
set_option genInjectivity false

inductive Box (α : Type) : Type where
  | mk : α → Box α

inductive T : Type where
  | node : Box T → T
