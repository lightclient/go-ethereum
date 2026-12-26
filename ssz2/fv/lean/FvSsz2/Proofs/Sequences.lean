import FvSsz2.Proofs.Sequences.Basics
import FvSsz2.Proofs.Sequences.Lists

/-!
# `Proofs.Sequences`: basic values, vectors and lists

The claims about the functions for basic values, and about `Vector`, `List` and `ProgressiveList`.
The proofs are in the modules under `Proofs/Sequences`:

* `Bytes`: serialized integers in a chunk;
* `Basics`: the functions for basic values;
* `Pack`: packing values one group at a time;
* `Append`: what a sequence holds after `Append`;
* `Value`: what `Value()` returns after `Append`;
* `Elements`: the elements of a list or vector in the specification;
* `Lists`: vectors, lists and progressive lists.
-/

namespace FvSsz2.Proofs

/-- `Bool`, `Uint8` to `Uint64`, `Uint128` and `Uint256` return the value of their argument. -/
theorem basics : Claims.Basics :=
  Sequences.basics_spec

-- The proof does not need `zeroRoots`.
set_option linter.unusedVariables false in
/-- `List`, `Vector` and `ProgressiveList` return the value of their elements, and the errors that
their documentation says. -/
theorem sequences (hash : Claims.Hash) (zeroRoots : Claims.ZeroRoots)
    (lawful : Claims.EnvLawful Model.rootEnv) (chunkCount : Claims.ChunkCount)
    (treeDepth : Claims.TreeDepth) (mixIn : Claims.MixIn) (binaryTree : Claims.BinaryTree)
    (progressiveTree : Claims.ProgressiveTree) :
    Claims.ListOf ∧ Claims.VectorOf ∧ Claims.ProgressiveListOf ∧ Claims.SequenceErrors :=
  ⟨Sequences.listOf_spec hash lawful chunkCount treeDepth mixIn binaryTree,
    Sequences.vectorOf_spec hash lawful chunkCount treeDepth binaryTree,
    Sequences.progressiveListOf_spec hash lawful chunkCount treeDepth mixIn progressiveTree,
    Sequences.sequenceErrors_spec lawful chunkCount treeDepth binaryTree progressiveTree⟩

end FvSsz2.Proofs
