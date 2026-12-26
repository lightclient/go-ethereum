import FvSsz2.Proofs.Hash.Count
import FvSsz2.Proofs.Hash.MixIn
import FvSsz2.Proofs.Hash.OneBlock
import FvSsz2.Proofs.Hash.Pairs

/-!
# `Proofs.Hash`: the hash function and the helpers of package `ssz2`

The claims about `hash.go`, `hash_generic.go` and the functions `chunkCount`, `treeDepth` and
`mixIn` of `tree.go`.
-/

namespace FvSsz2.Proofs

/-- `hash` computes SHAKE256/320 of the 80 bytes of both nodes. -/
theorem hash : Claims.Hash :=
  Hash.hash_correct

/-- `shake256` computes SHAKE256/320 of less than a block of data, and panics for more. -/
theorem shake256 : Claims.Shake256 :=
  Hash.shake256_correct

/-- The table `zeroRoots` goes with the function `hash`. -/
theorem rootEnvLawful : Claims.EnvLawful Model.rootEnv :=
  Hash.rootEnvLawful_correct

/-- `zeroRoots[d]` is the root of the zeroed tree of depth `d` of the specification. -/
theorem zeroRoots : Claims.ZeroRoots :=
  Hash.zeroRoots_correct hash

/-- `hashPairs` of `hash_generic.go` is correct. -/
theorem hashPairsGeneric : Claims.HashPairsGeneric :=
  Hash.hashPairsGeneric_correct

/-- `chunkCount` is the quotient rounded up, and panics for a divisor of zero. -/
theorem chunkCount : Claims.ChunkCount :=
  Hash.chunkCount_correct

/-- `treeDepth` is the depth of the tree of the next power of two of leaves. -/
theorem treeDepth : Claims.TreeDepth :=
  Hash.treeDepth_correct

/-- `mixIn` is `mix_in_length`, and `mix_in_selector` for a selector of one byte. -/
theorem mixIn : Claims.MixIn :=
  Hash.mixIn_correct hash

end FvSsz2.Proofs
