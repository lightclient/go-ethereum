import FvSsz2.Model.Avx2

/-! Two pairs in three nodes: `src[3]` panics. The caller slices `nodes[:2*n]` before. -/

open FvSsz2.Model

#eval (x4Load (Array.replicate 3 Root.zero) 0 2).isNone
