import FvSsz2.Model.Tree

/-! `binaryRoot(65)` of no chunks panics: `zeroRoots` ends at depth 64. -/

open FvSsz2.Model

#eval ((Tree.new 0 64).binaryRoot (⟨(· + ·), 0, Vector.replicate 65 0⟩ : Env Nat) 65).isNone
