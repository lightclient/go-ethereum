import FvSsz2.Model.Tree

/-! `add` of the last chunk of the tree of depth 62 of a progressive tree: the 31 complete trees
below it and `2 ^ 62 - 1` chunks are the state after about `6 * 10 ^ 18` chunks. The next tree has
depth 64. -/

open FvSsz2.Model

def almost : Tree Nat :=
  { progressive := true, depth := 62, count := 0x3fffffffffffffff, nodes := 31 + 62,
    stack := Array.replicate 96 0 }

#eval (almost.add ⟨(· + ·), 0, Vector.replicate 65 0⟩ 5 0).map Tree.depth
