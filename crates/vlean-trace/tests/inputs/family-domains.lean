def TypeAlias := Type

axiom Element : TypeAlias
axiom defaultElement : Element

set_option genSizeOf false in
inductive AliasIndex : optParam Element defaultElement → Type where
  | make : AliasIndex defaultElement

set_option genSizeOf false in
inductive FieldOrder : Prop → Type where
  | stop : FieldOrder True
  | step (child : FieldOrder True) (p : Prop) : FieldOrder p

set_option genSizeOf false in
inductive PlainAliasIndex : Element → Type where
  | make : PlainAliasIndex defaultElement
