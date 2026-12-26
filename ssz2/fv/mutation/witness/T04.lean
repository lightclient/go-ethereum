import FvSsz2.Model.Tree

/-! `add` for a tree that counts a chunk but has no node, which no sequence of `add` leads to:
`t.nodes` becomes -1, and the index panics. -/

open FvSsz2.Model

#eval ((({ Tree.new 0 64 with count := 1 } : Tree Nat).add ⟨(· + ·), 0, Vector.replicate 65 0⟩ 5 0).map
  Tree.nodes)
