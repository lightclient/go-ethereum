import FvSsz2.Model.Avx2

/-! The kernel on a processor without AVX2. `hashPairs` does not call it there. -/

open FvSsz2.Model

#eval (keccakF1600x4OnCpu false (Vector.replicate 25 (Vector.replicate 4 0)) roundConstants).isNone
