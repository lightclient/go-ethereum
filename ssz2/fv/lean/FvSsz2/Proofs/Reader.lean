import FvSsz2.Proofs.Reader.Values

/-!
# `Proofs.Reader`: the functions of `value.go` for bytes and bits

`reader` of `tree.go` cuts the bytes of several parts into chunks and Merkleizes them. The modules
under `Proofs/Reader` follow the calls from the bottom up:

* `Numbers`: `uint64` arithmetic, `chunkCount` and `totalLen`;
* `Chunks`: the chunks of a byte string, which are `Spec.pack 1` of all its bytes;
* `Next`, `Block`, `Binary`, `Progressive`: `next`, `blockRoot`, `binaryRoot`, `progressiveRoot`;
* `Bits`: `checkBits`, and the packed bits of the specification;
* `Values`: the six functions.
-/

namespace FvSsz2.Proofs

-- `zeroRoots` is not used: `lawful` says the same of the table, about roots instead of their bytes.
set_option linter.unusedVariables false in
/-- `ByteVector`, `ByteList`, `ProgressiveByteList`, `Bitvector`, `Bitlist` and `ProgressiveBitlist`
return the `hash_tree_root` of the specification or the error of their comments, and do not
panic. -/
theorem bytes (hp : Model.HashPairs) (hhp : Claims.HashPairsCorrect hp)
    (hash : Claims.Hash) (zeroRoots : Claims.ZeroRoots)
    (lawful : Claims.EnvLawful Model.rootEnv) (chunkCount : Claims.ChunkCount)
    (treeDepth : Claims.TreeDepth) (mixIn : Claims.MixIn) (binaryTree : Claims.BinaryTree) :
    Claims.ByteVector hp ∧ Claims.ByteList hp ∧ Claims.ProgressiveByteList hp ∧
      Claims.Bitvector hp ∧ Claims.Bitlist hp ∧ Claims.ProgressiveBitlist hp :=
  ⟨Reader.byteVector hash lawful chunkCount treeDepth binaryTree hhp,
    Reader.byteList hash lawful chunkCount treeDepth mixIn binaryTree hhp,
    Reader.progressiveByteList hash lawful chunkCount mixIn binaryTree hhp,
    Reader.bitvector hash lawful chunkCount treeDepth binaryTree hhp,
    Reader.bitlist hash lawful chunkCount treeDepth mixIn binaryTree hhp,
    Reader.progressiveBitlist hash lawful chunkCount mixIn binaryTree hhp⟩

end FvSsz2.Proofs
