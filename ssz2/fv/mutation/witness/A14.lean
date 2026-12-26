import FvSsz2.Model.Avx2

/-! Storing a node into an empty array panics. `x4Load` has read past it before. -/

open FvSsz2.Model

#eval (x4Store (Vector.replicate 25 (Vector.replicate 4 0)) 0 1 0 #[]).isNone
