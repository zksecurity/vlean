set_option genSizeOf false

inductive D (G : True → True → Type) : Type
  | mk : (x y : True) → G x y → D G

inductive T : True → Type
  | t : D (fun a _ => T a) → D (fun _ b => T b) → T trivial
