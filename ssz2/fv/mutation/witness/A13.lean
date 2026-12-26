import FvSsz2.Model.Avx2

/-! Lane 0 of the four states of a batch of two pairs. `x4Store` reads the first two. -/

open FvSsz2.Model

#eval (x4Load (Array.replicate 4 Root.zero) 0 2).map fun a => a[0].toList
