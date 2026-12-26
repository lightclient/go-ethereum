import FvSsz2.Model.Tree

/-! `add` for a progressive tree whose last tree, of depth 64, has `2 ^ 64 - 1` chunks. It takes
more than `2 ^ 64` chunks to get there. The depth stays 64. -/

open FvSsz2.Model

def last : Tree Nat :=
  { progressive := true, depth := 64, count := 0xffffffffffffffff, nodes := 95,
    stack := Array.replicate 96 0 }

#eval (last.add ⟨(· + ·), 0, Vector.replicate 65 0⟩ 5 0).map Tree.depth
