# What a person has to read

Lean checks every proof of this repository. It cannot check that the statements say what is
wanted, nor that the pieces outside the proofs are right. This file lists those pieces, in the
order in which they matter.

No person has reviewed any of it yet. Everything here was written by language models, and so
were the six reviews that this file cites (two each of the specification, the models and the
statements, by two different models; their reports are in `docs/reviews/`). What the reviews
found is fixed or listed below.

## 1. The specification: `lean/FvSsz2/Spec/` (about 440 lines)

| File | What to compare it with (`texts/`) |
|---|---|
| `Spec/Hash.lean` | EIP-8526, "Hash functions" and `hash(a, b)` under "Merkleization" |
| `Spec/Merkle.lean` | `merkleize` of the SSZ specification, `merkleize_progressive` and `mix_in_length` of EIP-7916, `mix_in_selector` of EIP-8016 |
| `Spec/Ssz.lean` | `pack`, `pack_bits`, `chunk_count` of EIP-8526; `hash_tree_root` of the SSZ specification with EIP-7495, EIP-7916 and EIP-8016; "Illegal types"; `compute_signing_hash` of EIP-6493 |

The definitions quote the sentences that they transcribe. `scripts/spec-diff.sh` checks that
every quotation is in a text, word for word.

SHAKE256 and the trees are not defined here. They are EthLib's, unchanged
(`ethlibspec/UPSTREAM.md`): `shake256`, which EthLib proves equal to a bit-level model of
FIPS 202 (that proof is not vendored here), and `subtreeRoot`, `depthFor`, `padded`,
`progressiveRoot`. `lean/FvSsz2/Proofs/Spec/Text.lean` proves that `Spec.merkleize` and
`Spec.merkleizeProgressive`, which are built from them, are what the texts say step by step:
pad to the next power of two and hash level by level, and the recursion of EIP-7916.

**Where the texts disagree with each other**, and what the specification does:

| Question | SSZ specification (`simple-serialize.md`) | EIP | Here |
|---|---|---|---|
| Most `active_fields` of a `ProgressiveContainer` | 256 ("more than 256 entries are illegal", "restricted to ≤ 256 bits") | EIP-7495: `8 * BYTES_PER_CHUNK`, which is 320 with the chunks of EIP-8526 | 320. The Go package does the same |
| The leaves of a `ProgressiveContainer` | by the letter of its `hash_tree_root` line, the roots of the fields only; its comment on `Square` says "Merkleized at field index #2" | EIP-7495: "a zeroed chunk for each inactive position" | EIP-7495. The vector `Square` of EIP-8526 confirms it |
| `mix_in_active_fields` | `hash(root, pack_bits(active_fields))` | EIP-7495: `hash(root, merkleize(pack_bits(active_fields), limit=1))` | the same value for up to one chunk |

EIP-8526 mentions none of these. The first one changes which types are legal, and the second one
changes roots if the line is read by its letter, so both should be settled in the texts.

**Where the specification is not the texts**, on purpose:

- **Compatibility of the type options of a `CompatibleUnion`.** EIP-8016 makes a union with
  incompatible options illegal. `SszType.legal` accepts it, and so does the Go package, which
  sees selectors only. The rule cannot be stated here: it needs the names of the fields of
  containers, which `SszType` does not have. No root of a value of a legal type is affected.
- **A `Union` has at most 128 type options.** The SSZ specification says "Should not use
  selectors above 127". The Go package panics for more.

**Readings that the texts leave open:**

- A list, bitlist or vector that is longer than its type allows is not a value of the type
  (`merkleRoot` gives `none`). `merkleize` alone would accept some of them, because its limit
  counts chunks.
- A type is legal only if the types inside it are legal. An empty list of an illegal element type
  has no root.
- `mix_in_length` hashes the length as 32 little-endian bytes, right-padded to the chunk of 40.
  A length of `2 ^ 256` or more wraps; the package takes lengths below `2 ^ 64`.
- `SszType` has only types that are hashed with SHAKE256/320 throughout. The two illegal types of
  EIP-8526 that mix hash functions cannot be written.

Checks that were run (`docs/CONFORMANCE.md`): every vector of EIP-8526 and EIP-6493; the
reference corpus of 46,872 cases; a second transcription of the texts in Python, on about
75,000 values and non-values and 127,000 types per run; SHAKE256 against 1,619 NIST vectors.

## 2. The statements: `lean/FvSsz2/Claims.lean` (about 700 lines) and `lean/FvSsz2/Driver.lean`

`Claims.Verified` is the top statement; `Proofs.verified` proves it. Read `Claims.All` field by
field: 46 statements. The ones that say the most:

- `Build`: for every legal type whose lengths and limits fit `uint64`, and every value of the
  type, hashing the value with the functions of the package (`build`, in `Driver.lean`) gives the
  `hash_tree_root` of the specification, without a panic and without an error. `BuildRoot` says
  the same of what `Value.Root()` returns.
- `BuildSound` and `BuildRootSound`: a root that `build` returns without an error is the root of
  the specification.
- The statements for each exported function (`ByteList`, `ListOf`, `ContainerOf`, `UnionOf`, …)
  cover more inputs than `Build`: every split of bytes into parts, values of any origin, every
  error and which one comes first.

`build` is the reading of "the way a user of the package hashes an object of this type". It sends
vectors and lists of `uint8` through the functions for bytes, and everything else through
`NewVector`, `NewList`, `NewProgressiveList` with `Append`.

What a statement does not say:

- **`BuildSound` is about `build`, not about every call.** The package has no types. A
  `Bitvector[10]` of 9 bits, a container with a field missing or a field of another type are
  hashed as what they look like, and get a root. `build` is `none` for them, and `BuildSound` is
  silent. `doc.go` says the same of field types.
- **The size hypotheses** `maxParam t < 2 ^ 64` and `maxLength x < 2 ^ 64`. The first also
  excludes a type that has a limit of `2 ^ 64` or more in a place that the value does not use,
  such as `List[ByteList[2**64], 4]` of `[]`, which the package can hash. `ListOf` and
  `BuildSound` cover such a call; `Build` does not.
- **`∃ Holds`** in `BinaryTree` and `ProgressiveTree` hides the invariant of a tree. The laws pin
  it down: it holds for the empty tree, `add` keeps it, and under it `root` is the root of the
  specification.
- **`∃ root, v = composite root`** in the three statements about errors leaves a root open. It is
  fixed all the same: `Proofs.composite_represents` shows that every composite value is a value
  of a legal type, so that the typed statements apply to it.

What was done to find statements that say less than they seem to:

- Two reviews of the statements changed the models and proved `Claims.Verified` again. That
  worked for a `Root()` that returns zero, an `Err()` that returns one error for all, a
  `firstError` that returns the last, a `FromRoot` that drops its root, and more. The section
  "What leaves the package" of `Claims.lean` is the answer: ten statements, with which the
  statements fail for each of those models.
- `docs/MUTATION.md`: 231 single faults in the models. A statement is false for 200 of them, the
  tests notice 23 more, and 7 pass both: those change a model in a way that no caller can see.
- `lean/tests/Closure.lean` fails if a definition of the models is not reachable from
  `Claims.Verified`. `lean/tests/Instances.lean` has an instance of every statement with
  hypotheses.

## 3. The models: `lean/FvSsz2/Model/` (about 1,400 lines) against the Go source

This is the weakest link. A model is a transcription by hand of a Go function
(`docs/MODELS.md`), and the proofs are about the models. Nothing in Lean ties a model to the
compiled package, except for the one function of `docs/MACHINE.md`.

A statement of the form "the function does not panic" is "the model does not return `none`". If
a model leaves out a panic that the Go function has, the statement gets easier to prove, and no
statement can notice. So every `none` of a model has to be compared with the Go source, and every
index, slice and division of the Go source with the model.

What there is instead of a proof:

- each model cites the Go lines that it transcribes and quotes the loops;
- two reviews compared every model with its Go function line by line. They found five places
  where a model differs for inputs that no caller passes (`docs/MODELS.md`, items 7 to 11, and
  the 32-bit case of item 2), and no difference that an exported function can reach;
- `scripts/trace.sh`: 389,182 calls of 65 Go functions, internal ones included, replayed on the
  models with a panic of Go against `none`; and `scripts/conformance.sh`, a second harness of
  2,700 traces (`docs/CONFORMANCE.md`);
- `scripts/go-props.sh`: Go tests for what a model cannot say, such as that `Value()` and
  `Container` do not write to their arguments.

## 4. What is assumed

- **`keccak.F1600` is Keccak-f[1600].** `Model.f1600` is the permutation of the specification by
  definition. On amd64, `crypto/keccak` implements it in assembly. The tests compare the two on
  random states. It is used by `hash`, `shake256` and the scalar path of `hashPairs`.
- **Lean.** The kernel of Lean 4.34.1 and the axioms `propext`, `Classical.choice` and
  `Quot.sound`. `scripts/lint.sh` rejects `sorry`, `axiom`, `native_decide`, `bv_decide`,
  `implemented_by`, `@[extern]` and `unsafe`; `scripts/check.sh` prints the axioms of the final
  theorems and replays every module with `leanchecker`.
- **Go.** The compiler, the runtime and the standard library (`encoding/binary`, `math/bits`,
  `copy`, slices) do what the models take them to do. A single thread: a list or vector must not
  be shared while elements are added, as the package says.
- **The pinned source.** The models are of commit `5a467b0c0`. A later change of `ssz2/` is not
  covered until the models and proofs follow it.
- **For the machine code:** see `docs/MACHINE.md`.

## 5. What is not covered at all

- Serialization, which the package does not have.
- `core/types/tx_frame_ssz.go` and every other caller: whether they pass the right types and
  values.
- Writes to arguments, concurrency, the text and identity of errors, `go vet`'s copy check
  (`docs/MODELS.md`, "What a model cannot say"). Some of it is tested in `go/props`.
- Timing, memory use and allocation ("Hashing needs no heap allocation" is not a statement here).
- Merkle proofs and generalized indices.
