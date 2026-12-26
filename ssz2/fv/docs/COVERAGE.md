# Coverage

Every function of package `ssz2` (go-ethereum `hegota-devnet-2`, commit `5a467b0c0`), its model,
and the statement of `lean/FvSsz2/Claims.lean` that covers it. "Proved" means: for the model, by
`FvSsz2.Proofs.verified`. The last column says whether the compiled machine code is covered by a
theorem that `janus verify` accepted (`docs/MACHINE.md`); where it is not, the link from the Go
function to its model is the transcription, the reviews and the tests of `docs/CONFORMANCE.md`.

## `hash.go`, `hash_generic.go`, `hash_amd64.go`, `hash_amd64.s`

| Go | Model | Statement | Proved | Machine code |
|---|---|---|---|---|
| `hash` | `Model.hash` | `Hash`: SHAKE256/320 of both nodes | yes | no |
| `shake256` | `Model.shake256` | `Shake256`: SHAKE256/320 below 136 bytes, panic above | yes | no |
| `zeroRoots` | `Model.zeroRoots` | `ZeroRoots`, `EnvLawful rootEnv`: roots of zeroed trees, depths 0 to 64 | yes | no |
| `hashPairs` (generic) | `Model.hashPairs` | `HashPairsGeneric`: every parent, in place | yes | no |
| `hashPairs` (amd64) | `Model.hashPairsAvx2` | `HashPairsAvx2`: the same, with and without AVX2, and the kernel runs only on a processor with AVX2 | yes | no |
| `keccakF1600x4` | `Model.keccakF1600x4` | `KeccakF1600x4`: four Keccak-f[1600] permutations | yes | **yes**: `Kernel.correctness` (the bytes compute the model) and `Kernel.permutes` (they compute Keccak-f[1600] on each state) |
| `roundConstants` | `Model.roundConstants` | part of `KeccakF1600x4` | yes | no |
| `keccak.F1600` (`crypto/keccak`) | `Model.f1600` | none: assumed to be Keccak-f[1600] | assumed | no |

## `tree.go`

| Go | Model | Statement | Proved | Machine code |
|---|---|---|---|---|
| `tree.add`, `tree.root`, `tree.binaryRoot` | `Model.Tree.add`, `.root`, `.binaryRoot` | `BinaryTree`: `merkleize(chunks, limit=1<<depth)` for subtrees of any depth, no panic below `2^64` chunks with 64 slots | yes | no |
| the same, `progressive` | the same | `ProgressiveTree`: `merkleize_progressive(chunks)`, no panic up to `2^64 - 1` chunks with 96 slots, up to 320 with 64 | yes | no |
| comment at `tree.go:25-29` | | `Proofs.Trees.frontier`: 64 slots take exactly 10,262,108,525,908 chunks; `liveSlots_eq_95`: 96 slots are needed | yes | |
| `reader.next`, `.blockRoot`, `.binaryRoot`, `.progressiveRoot` | `Model.Reader.*` | no statement of their own; through the six statements for bytes and bits | yes | no |
| `chunkCount` | `Model.chunkCount` | `ChunkCount`: the quotient rounded up, panic for 0 | yes | the out-of-line copy only, not the inlined ones: `ChunkCount.correctness`, `.panics` |
| `treeDepth` | `Model.treeDepth` | `TreeDepth`: depth of `next_pow_of_two(chunks)` leaves | yes | the out-of-line copy only: `TreeDepth.correctness` |
| `mixIn` | `Model.mixIn` | `MixIn`: `mix_in_length`, and `mix_in_selector` below 256 | yes | no |

## `value.go`

| Go | Model | Statement | Proved | Machine code |
|---|---|---|---|---|
| `Bool`, `Uint8`, `Uint16`, `Uint32`, `Uint64`, `basic`, `Uint128`, `Uint256` | `Model.Bool_`, `Model.Uint8` … | `Basics`: the value, or `ErrRange` | yes | no |
| `ByteVector` | `Model.ByteVector` | `ByteVector` | yes | no |
| `ByteList`, `totalLen` | `Model.ByteList`, `Model.totalLen` | `ByteList` | yes | no |
| `ProgressiveByteList` | `Model.ProgressiveByteList` | `ProgressiveByteList` | yes | no |
| `Bitvector`, `checkBits` | `Model.Bitvector`, `Model.checkBits` | `Bitvector` | yes | no |
| `Bitlist` | `Model.Bitlist` | `Bitlist` | yes | no |
| `ProgressiveBitlist` | `Model.ProgressiveBitlist` | `ProgressiveBitlist` | yes | no |
| `Container` | `Model.Container` | `ContainerOf`, `ContainerErrors` | yes | no |
| `NewProgressiveContainer` | `Model.NewProgressiveContainer` | `NewProgressiveContainerLegal`, `NewProgressiveContainerPanics` | yes | no |
| `ProgressiveContainer.Value` | `Model.ProgressiveContainer.Value` | `ProgressiveContainerOf`, `ProgressiveContainerErrors` | yes | no |
| `NewUnion` | `Model.NewUnion` | `NewUnion` | yes | no |
| `NewCompatibleUnion` | `Model.NewCompatibleUnion` | `NewCompatibleUnion` | yes | no |
| `Union.has`, `Union.Value`, `Union.None` | `Model.UnionType.*` | `UnionOf`, `CompatibleUnionOf`, `UnionErrors`; `ZeroUnion` for `Union{}` | yes | no |
| `Kind`, the eight `Kind…` constants, `Kind.size` | `Model.Kind`, `Model.kindBool` …, `Model.Kind.size` | `Kinds`: the numbers 1 to 8. `KindSizes`: the size of each, and 0 for an unknown kind | yes | `Kind.size`: the out-of-line copy only: `KindSize.correctness` |
| `Value.Root`, `Value.Err`, `fail`, `composite`, the zero `Value` | of the same names | `ValueMethods`: the root and no error, or a zero root and the error | yes | no |
| `firstError` | `Model.firstError` | `FirstError`: the error of the first value that has one | yes | no |
| `FromRoot` | `Model.FromRoot` | `FromRootOf`: the composite value of that root, which is the value of every object with that root | yes | no |

## `list.go`

| Go | Model | Statement | Proved | Machine code |
|---|---|---|---|---|
| `NewList`, `Append`, `append`, `Value` | `Model.NewList`, `Model.Sequence.*` | `ListOf` | yes | no |
| `NewVector`, … | `Model.NewVector`, … | `VectorOf` | yes | no |
| `NewProgressiveList`, … | `Model.NewProgressiveList`, … | `ProgressiveListOf` | yes | no |
| all three, with any values | | `SequenceErrors`: no panic, and which error comes first. `SequenceNew`: the kind, the length or limit and the stack size that each is declared with | yes | no |
| `Vector{}`, `List{}`, `ProgressiveList{}` | `Claims.zeroSequence` | `ZeroSequences`: no panic, `ErrIllegalType` | yes | no |
| `noCopy.Lock`, `noCopy.Unlock` | none | none: they do nothing | | |

## `signing.go`, `errors.go`

| Go | Model | Statement | Proved | Machine code |
|---|---|---|---|---|
| `SigningHash` | `Model.SigningHash` | `SigningHash`: `compute_signing_hash` of EIP-6493 | yes | no |
| `SigHash` | `Model.SigHash` | `SigHash`: `compute_ssz_sig_hash` of EIP-6493 | yes | no |
| the seven errors | `Model.Err` | they are told apart in every statement about errors | | |
| `valueError.Error` | none | none: a string | | |

## The package as a whole

| Statement | Says | Proved |
|---|---|---|
| `Build`, `BuildRoot` | for every legal type within `uint64` sizes and every value of it, hashing with the exported functions gives the `hash_tree_root` of the specification, with no panic and no error. `BuildRoot` says it of what `Root()` returns | yes |
| `BuildSound`, `BuildRootSound` | for a legal type, a root that `build` returns without an error is the root of the specification | yes |
| `Verified` | all of the above, with `hashPairs` of `hash_generic.go` and of `hash_amd64.go`, with and without AVX2 | yes |
