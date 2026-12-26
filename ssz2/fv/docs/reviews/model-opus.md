# Review model-opus: the models against the Go source

Reviewed: every definition under `lean/FvSsz2/Model/` against `ssz2/` at commit `5a467b0c0`.

**Result.** With a 64-bit `int`, I found no input for which a Go function and its model differ, in
result, error or panic. That includes internal states that no caller can produce, as far as the model
can express them (it has no negative `depth` or `nodes`). There is one low finding: with a 32-bit
`int`, one internal function differs for arguments that no caller passes. No exported function is
affected on any build I ran.

## Findings

| id | severity | where | the difference | confirmed how |
|---|---|---|---|---|
| M1 | low | `docs/MODELS.md`, list item 2; `Model/Reader.lean:146-155`; `tree.go:170` | `reader.binaryRoot(n, depth)` with `n = 2^32`, `depth = 1` and a 32-bit `int`: **Go returns the zero root, the model gives `none`**. With `n = 2^32 + 2`, Go returns the root of 2 chunks and the model gives `none`. The same happens for depth 1 to 6 and every `n ≥ 2^32` whose low 32 bits are at most 64. Item 2 describes a different case (`n ≥ 2^63` is negative), and that case is not a difference in the result: with a 64-bit `int`, Go panics there and the model gives `none`. | Go run with `GOARCH=386` and `amd64` (`lean/scratch/go/int32_test.go`), `#eval` in Lean (`lean/scratch/IntN.lean`) |

M1 cannot be reached. Every caller passes `n ≤ 2^depth`: `depth` is `treeDepth` of `n` or of a limit
that is at least `n`, or `n` was cut to `1 << depth`. So `n ≤ 64` wherever `int(n)` is taken. I
counted 1,480,260 calls of `binaryRoot` made through the exported functions, and none had
`n > 2^depth`. It is worth a line in the document because geth releases 386 builds, and
`build/ci.go` has a `mipsle` target. Proposed text for item 2:

> `int(n)` in `reader.binaryRoot` (`tree.go:170`) is `n.toNat`. With a 64-bit `int` the result is the
> same: for `n ≥ 2^63` Go panics and the model gives `none`. A 32-bit `int` keeps the low 32 bits
> of `n`, so Go returns a root for some `n ≥ 2^32` where the model gives `none`. Every caller passes
> `n ≤ 2^depth`, which is at most 64 there.

## Notes (not differences, not counted)

1. **"The statements of `Claims.lean` about those functions cover every input"** (`MODELS.md`, above
   the list) is not quite so. Any caller can write `ssz2.ProgressiveList{}` or `ssz2.Union{}`. No
   statement covers the first: `SequenceErrors` admits only `NewVector`, `NewList` and
   `NewProgressiveList`. For the second there is only `UnionErrors`, about values that have an error;
   `UnionOf` and `CompatibleUnionOf` start from a constructor. Model and Go agree on both:
   `ErrIllegalType` for the list, `ErrSelector` for the union.
   `lean/scratch/ZeroValues.lean` proves this for the models, so the two statements could be added.
   (`List{}` and `Vector{}` equal `NewList(0, 0)` in the model and are covered.)
2. A method on a nil `*List`, `*Vector` or `*ProgressiveList` panics in Go, as `doc.go` says. The
   models have no nil receiver, so the claim that a list "never panics" does not speak about it.
3. Some of the evidence that the documents cite is not in this checkout: `go/` and
   `docs/COVERAGE.md` (`MODELS.md`), `docs/CONFORMANCE.md` and `docs/MACHINE.md`
   (`HUMAN-REVIEW.md`). This review does not rely on it and says nothing about it.
4. Some line numbers in comments are off by one or two: `tree.go:168` is 170, `tree.go:197` is 198,
   `tree.go:87-89` is 86-88, `value.go:332-339` is 333-340. All 19 quoted loops are in the pinned
   source, and the commit and tree hashes in `MODELS.md` are right.

## What was checked without a finding

### Definitions

Each was read line by line against its Go function. Each was also replayed: the Go function ran on
generated inputs, and the model had to give the same text, with `panic` for `none`. The numbers are
inputs per seed.

| Model | Go | Replayed |
|---|---|---|
| `shl`, `shr` | `<<`, `>>` | 3,000 each, counts 0 to 131 |
| `trailingZeros64`, `len64` | `math/bits` | 3,000 each, and every bit position |
| `le64*`, `Root.lane`, `ofList`, `ofLanes`, `copyAt` | `encoding/binary`, `copy` | 3,000 each way, and through all the others |
| `Err`, `Kind`, `Kind.size` | `errors.go:21`, `value.go:38-72` | all 256 kinds |
| `Value`, `composite`, `fail`, `Err`, `Root`, `firstError`, `FromRoot` | `value.go:30-114` | all kinds with all errors; 400 lists |
| `f1600` (assumed) | `keccak.F1600` | 1,500 random states, against the assembly and the pure Go version |
| `hash` | `hash.go:55` | 3,000, with `dst` equal to `left`, to `right` and to both |
| `shake256` | `hash.go:81` | every length 0 to 299; panics from 136 on |
| `zeroRoots` | `hash.go:46` | all 65 |
| `hashPairsGeneric`, `hashPairsAvx2Loop`, `x4Load`, `x4Store` | `hash_generic.go:23`, `hash_amd64.go:46` | 5,600: arrays of 0 to 69 nodes, `n` 0 to 39, with and without AVX2 |
| `keccakF1600x4`, `x4*`, `vp*`, `roundConstants` | `hash_amd64.s`, `hash_amd64.go:30` | 3,000 random states, most with random round constants; also symbolically, below |
| `Tree.new`, `addLoop`, `add` | `tree.go:46-73` | 21,891 states, 64 and 96 slots |
| `trimLoop`, `foldLoop`, `binaryRoot`, `rootLoop`, `root`, `getInt` | `tree.go:77-118` | 26,211 states |
| `chunkCount`, `treeDepth`, `mixIn` | `tree.go:204-228` | 4,000, 4,000 and 1,509 |
| `nextLoop`, `next` | `tree.go:129` | 6,000 readers |
| `readLoop`, `levelLoop`, `blockRoot`, `blocksLoop`, `binaryRoot`, `progressiveRoot` | `tree.go:149-201` | 36,108 |
| `basic`, `Bool_`, `Uint8` to `Uint64`, `Uint128`, `Uint256` | `value.go:117-166` | 3,856, with nil and every kind for `basic` |
| `totalLen`, `checkBits` | `value.go:249-270` | 6,000, and 3,000 with slices of up to 2^63 - 1 elements (in Lean by their lengths, which is proved to be the same) |
| `ByteVector`, `ByteList`, `ProgressiveByteList`, `Bitvector`, `Bitlist`, `ProgressiveBitlist` | `value.go:170-245` | 14,460, up to 428 kB in up to 5 parts |
| `Container`, `NewProgressiveContainer`, `ProgressiveContainer.Value` | `value.go:274-344` | 3,740, with structs that no constructor returns |
| `NewUnion`, `NewCompatibleUnion`, `has`, `Value`, `None` | `value.go:351-419` | 11,129, every option count from -5 to 139 |
| `NewVector`, `NewList`, `NewProgressiveList`, `append`, `Append`, `Value` | `list.go` | 4,500 runs compared after every `Append`; 12,000 single steps from any state; 120 lists of up to 25,000 elements |
| `SigningHash`, `SigHash` | `signing.go` | 800 |

Go code without a model: `valueError.Error` and the two empty methods of `noCopy`. No claim needs them.

### The points named in the task

- **Types, widths, constants, precedence.** I had `go/types` print every shift, bit operation and
  constant with its type and grouping. `1 << depth` is `uint64` in all three places, so it is 0 from
  64 on. `count>>level - 1` is `(count >> level) - 1`, `x[2]|x[3] != 0` is `(x[2]|x[3]) != 0`, and
  `padLast << 56` is 2^63. The models use the same groupings. They use Lean's own shifts, which
  reduce the count, only where the count is below the width.
- **Panics and short circuits.** Every index and slice expression was compared. Where Go relies on
  `&&` or `||` to protect an index (`tree.go:98`, `value.go:149`, `266`, `302`, `387`, `396`), the
  model tests in the same order.
- **Fuel.** No loop runs out, in any state. `lean/scratch/Fuel.lean` proves for all six loops with
  fuel that more fuel never changes the result. (`trimLoop` uses `bv_decide` for one fact about
  64-bit words; the others need only the usual axioms.) The other loops run as often as in Go.
- **Aliasing and copies.** `hash` reads both nodes before it writes. `hashPairs` has one caller,
  `tree.go:198`. `t := s.tree` copies the stack, and `Value` and `root` leave their receiver as it is.
- **Receivers.** The methods with a pointer receiver that only read are `root`, `binaryRoot` of a
  tree, `has` and `Value` of a sequence. All others return the new state in the model.
- **Stack sizes.** `Vector`, `List`, `Container`, `ProgressiveContainer.Value` and
  `reader.binaryRoot` have 64 slots, `ProgressiveList` 96, on both sides.
- **Assembly.** I disassembled the compiled function and ran its instructions symbolically, in Intel
  operand order, so the Go operand order was not assumed. After each of the 12 iterations the state,
  the frame and the five parities equal the terms of the model, for any state and any round
  constants. The script reads `x4Round` from the Lean file; the five small definitions below it
  (`x4Parity`, `x4Theta`, `x4Lane`, `x4Chi`, `x4Row`) I copied into it by hand. The replayed states
  run the Lean definitions themselves. A second script compared all 24 `LANE` calls, the `THETA`,
  `CHI` and `ROW` operands and the 24 round constants of the two source texts.

### The list in `MODELS.md`

1. **Aliasing:** holds.
2. **`int(n)`:** cannot be reached, but the description is wrong; see M1.
3. **Lengths of 2^64 or more:** holds; `len` is below 2^63.
4. **`int` does not overflow:** holds, for 32 bits as well.
5. **The frame of `keccakF1600x4`:** holds. The machine code reads no lane of the frame before it
   writes it, and the model gives the same result for 20 other initial frames.
6. **Kinds and errors of a `Value`:** holds. The five places that build a `Value` use kinds 0 to 8.

## How far the tests reach

- **Replay.** Four traces of 196,011 lines each (65 functions, about 17,800 panics each) agree with
  the models on every line, the AVX2 path included. A fifth, of 181,071 lines, was replayed with the
  generic `hashPairs` alone and agrees too.
- **Builds.** The trace of the `purego` build is identical to that of `amd64`, apart from the
  assembly, which it does not have. On `386`, 190,011 lines were compared, and only 59 differ, all
  of them M1.
- **Coverage.** The trace runs 99.4% of the statements of the package. The one statement with a claim
  that it misses, the error of `ProgressiveByteList` for 2^64 bytes, was run separately and gives
  `ErrLimit`.
- **Sensitivity.** I made 41 single changes to the Go code, such as a wrong rotation, a swapped
  operand or `>=` for `>`. The replay reported every one. Two were missed at first, one for lack of a
  case and one because of how I sampled lines; I added the case and fixed the sampling.

**Not run:** big-endian machines, `mipsle` and wasm (only type-checked; the code uses
`encoding/binary` throughout), and lists too long to build. For those lists, the trees were tested
from constructed states with counts up to 2^64 - 1.

**To repeat:** `lean/scratch/replay.sh <seed>` builds the harness, makes a trace and replays it, in
about two minutes. The other files are next to it.
