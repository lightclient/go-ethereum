import FvSsz2.Model.Tree

/-! `add` for a stack without a free slot panics. The count is even, so that no merge follows, which
would panic for the same slot. -/

open FvSsz2.Model

def full : Tree Nat :=
  { progressive := true, depth := 44, count := 0x7fffffffffe, nodes := 64,
    stack := Array.replicate 64 0 }

#eval (full.add ⟨(· + ·), 0, Vector.replicate 65 0⟩ 5 0).map Tree.nodes
