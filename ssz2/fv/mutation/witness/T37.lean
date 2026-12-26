import FvSsz2.Model.Tree

/-! `binaryRoot(66)` of a single chunk pads at level 65, for which the table has no entry: it panics.
No caller asks for a depth above 64. -/

open FvSsz2.Model

def one : Tree Nat :=
  { progressive := false, depth := 0, count := 1, nodes := 1, stack := Array.replicate 64 7 }

#eval (one.binaryRoot ⟨(· + ·), 0, Vector.replicate 65 0⟩ 66).isNone
