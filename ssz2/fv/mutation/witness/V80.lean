import FvSsz2.Model.Value

/-! `u.options[128/64] |= 1` panics. The constructors check the selectors before. -/

open FvSsz2.Model

#eval (UnionType.zero.setOption 128).isNone
