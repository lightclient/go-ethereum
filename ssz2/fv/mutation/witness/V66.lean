import FvSsz2.Model.Value

/-! `Append` with 41 bytes used, which no sequence of `Append` leads to: `s.chunk[41:]` panics. -/

open FvSsz2.Model

#eval ({ NewList kindBool 4 with used := 41 }.Append (Bool_ true)).isNone
