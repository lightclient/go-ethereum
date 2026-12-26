import FvSsz2.Proofs.Trees.Binary
import FvSsz2.Proofs.Trees.Progressive
import FvSsz2.Proofs.Trees.Frontier

/-!
# `Proofs.Trees`: the streaming Merkleizer `tree[S]` (tree.go:25-118)

`tree[S]` keeps one node for every complete subtree that has no sibling yet. The proofs are generic
in the node type and the hash, as the claims are.

* `Trees/Bits.lean`: the `uint64` operators of `tree.go` as arithmetic on `Nat`.
* `Trees/Blocks.lean`: the nodes of a binary tree (`blockRoot`) and the ones on the stack
  (`stackOf`).
* `Trees/Stack.lean`: what the first slots of the stack hold (`StackIs`).
* `Trees/Add.lean`: the loop of `add` and the invariant of a binary tree (`Frontier`).
* `Trees/Root.lean`: the two loops of `binaryRoot`.
* `Trees/Binary.lean`, `Trees/Progressive.lean`: the invariants and laws of the two kinds of tree.
* `Trees/Frontier.lean`: when a progressive tree of 64 slots is full (tree.go:28-29).
-/

namespace FvSsz2.Proofs

open Trees

/-- `tree[S]` Merkleizes the chunks of a binary tree. -/
theorem binaryTree : Claims.BinaryTree := fun _ _ env law =>
  ⟨BinaryHolds env,
    { new := binaryHolds_new env
      add := fun _ _ block _ h _ aligned short fits =>
        binaryHolds_add env block h aligned short fits
      root := fun _ _ _ h deep fits => binaryHolds_root env law h deep fits }⟩

/-- `tree[S]` Merkleizes the chunks of a progressive tree (EIP-7916). -/
theorem progressiveTree : Claims.ProgressiveTree := fun _ _ env law =>
  ⟨ProgressiveHolds env,
    { new96 := progressiveHolds_new env 96
      new64 := progressiveHolds_new env 64
      add := fun _ _ chunk h sizes => by
        rcases sizes with ⟨size, fits⟩ | ⟨size, fits⟩
        · exact progressiveHolds_add env chunk h (by rw [size]; exact h.nodes_lt_96 fits) fits
        · have few := h.nodes_le_12 (by omega)
          exact progressiveHolds_add env chunk h (by omega) (by omega)
      root := fun _ _ depth h => progressiveHolds_root env law depth h }⟩

end FvSsz2.Proofs
