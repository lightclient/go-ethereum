import FvSsz2.Model.Hash

/-! Two pairs in three nodes: `src[3]` panics. The caller slices `nodes[:2*n]` before. -/

open FvSsz2.Model

#eval (hashPairsGeneric rootEnv (Array.replicate 3 Root.zero) 2).isNone
