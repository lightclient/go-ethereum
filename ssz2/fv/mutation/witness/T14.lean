import FvSsz2.Model.Tree

/-! `root(0)` for three zeroed chunks, which a tree of depth 0 does not hold. No caller passes a
depth that is too small. With a depth that is large enough, the result is the same. -/

open FvSsz2.Model

def env : Env Nat :=
  ⟨fun l r => 2 * l + 3 * r + 1, 0,
    Vector.ofFn fun d => d.val.repeat (fun z => 2 * z + 3 * z + 1) 0⟩

def three : Option (Tree Nat) :=
  [0, 0, 0].foldlM (fun t chunk => t.add env chunk 0) (Tree.new 0 64)

#eval three.bind fun t => t.root env 0
#eval three.bind fun t => t.root env 2
