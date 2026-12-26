import FvSsz2.Model.Tree

/-! `root` of a progressive tree at depth 4 reads the roots of two trees. A stack of one slot, which the
package does not have, panics. -/

open FvSsz2.Model

def short : Tree Nat :=
  { progressive := true, depth := 4, count := 0, nodes := 1, stack := #[7] }

#eval (short.root ⟨(· + ·), 0, Vector.replicate 65 0⟩ 0).isNone
