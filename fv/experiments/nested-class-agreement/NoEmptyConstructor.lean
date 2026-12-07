set_option genSizeOf false

inductive Shell (α : Type) : Type
  | wrap : α → Shell α

inductive DoubleShell : Type
  | node : Shell (Shell DoubleShell) → DoubleShell
