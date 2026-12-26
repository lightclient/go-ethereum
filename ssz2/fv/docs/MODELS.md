# Go-level models

`lean/FvSsz2/Model/` holds a Lean transcription of every function of package `ssz2`
(go-ethereum branch `hegota-devnet-2`, commit `5a467b0c044e568d6edac758db1d6c5ecafbc9c8`, tree
`297e2fc1e82694f93726b616b847d67de146a726`). The proofs are about these models. Nothing in Lean
ties a model to the Go source: that link is the transcription itself, read by a person, and the
differential tests of `go/` and `lean/tests/`. Machine-code proofs with Janus, where they exist,
replace it (`docs/COVERAGE.md`).

| Model file | Go source |
|---|---|
| `Model/Basic.lean` | `errors.go`, the start of `value.go`, `encoding/binary`, `math/bits` |
| `Model/Hash.lean` | `hash.go`, `hash_generic.go` |
| `Model/Tree.lean` | `tree.go`: `tree[S]`, `chunkCount`, `treeDepth`, `mixIn` |
| `Model/Reader.lean` | `tree.go`: `reader` |
| `Model/Value.lean` | `value.go`, `list.go`, `signing.go` |
| `Model/Avx2.lean` | `hash_amd64.go`, `hash_amd64.s` |

## Conventions

- One Lean definition per Go function, with the same name, citing `file:line`. A loop is a
  definition of its own, which quotes the loop.
- `uint64` is `UInt64`, which wraps as in Go. `x << n` and `x >> n` are `Model.shl` and
  `Model.shr`, which give zero for a count of 64 or more, as Go does.
- `int` is `Nat`. Where the Go code lets an `int` go below zero (`top` in `tree.binaryRoot`,
  `options` of `NewUnion`), it is `Int`. A decrement of an `int` that is zero is followed in the
  Go code by an index expression that panics; the model panics at the decrement.
- `[40]byte` is `Vector UInt8 40`. `[]byte` is `List UInt8`. `[25]uint64` is `Vector UInt64 25`.
  A Go array that is used as a buffer with an index that can be out of range (`tree.stack`,
  `nodes` of `blockRoot`) is an `Array` of the size of the Go array.
- A function that can panic returns an `Option`, and `none` is a panic. A function that cannot
  panic returns its result directly. Where such a function has an index expression that a check
  before it keeps in range, the model indexes with a proof (`UnionType.has`), so that it does not
  compile without the check. A crash on an instruction that the processor does not have is a
  `none` as well: `keccakF1600x4OnCpu`.
- A function that writes through a pointer returns the new value. A method with a pointer receiver
  returns the new receiver together with its result. Four methods have a pointer receiver that they
  only read, and return their result alone: `tree.root`, `tree.binaryRoot`, `Union.has` and
  `sequence.Value`, which works on a copy (`t := s.tree`). That they do not write is read from the
  source. `go/props` tests it for `Value()`.
- A loop is structural recursion on the number of iterations that are left, or on a `fuel`
  parameter where that number is not known in advance. A loop out of fuel returns `none`. The
  statements of `Claims.lean` say that the models do not return `none`, so that no loop runs out
  of fuel where they apply.
- `tree[S]` is generic in its stack. The model `Tree α` is generic in the node type as well: it
  takes an `Env α` with the function `hash`, the zero node and the table `zeroRoots`. Package
  `ssz2` is the instance `rootEnv`.
- A variadic argument is a list. An `error` is an `Option Err`, where `nil` is `none`. The only
  errors that a `Value` can hold are the seven of `errors.go`.

## Names that differ

Lean has `Bool` and `Union` already.

| Go | Lean |
|---|---|
| `Bool(b)` | `Model.Bool_` |
| `Union` | `Model.UnionType` |
| field `none` of `Union` | `UnionType.hasNone` |
| `Vector`, `List`, `ProgressiveList` and their `sequence[S]` | `Model.Sequence` (one type; the stack size is that of `tree`) |

## What is assumed, not transcribed

- **`keccak.F1600`** (package `crypto/keccak`). `Model.f1600` is defined as Keccak-f[1600] of the
  specification. That the Go function, an assembly routine on amd64 and Go code elsewhere,
  computes it is an assumption.
- **`uint256.Int`** is its four limbs.
- **`copy`, slicing and indexing** have their Go semantics by transcription: `Root.copyAt`,
  `List.take`, `List.drop`, and the explicit bounds checks before them.
- **`useAVX2`** (`hash_amd64.go:27`) is an argument of `hashPairsAvx2`. The statements hold for
  both values.

## Where a model differs from the Go function

None of these can be reached through the exported functions. The statements of `Claims.lean` about
those functions cover every input that the models can express, the zero value of every type
included. Two reviews of the models found items 7 to 11 and the 32-bit case of item 2.

1. **Aliasing.** `hash(dst, left, right)` is modelled as a function of `left` and `right`. This is
   exact, because the Go function reads both before it writes `dst`. `hashPairs(dst, src)` is
   modelled for the one way it is called, `hashPairs(nodes[:n], nodes[:2*n])`, as a function of
   `nodes` and `n`.
2. **`int(n)` in `reader.binaryRoot`** (`tree.go:170`) is `n.toNat`. With a 64-bit `int` the
   result is the same: for `n ≥ 2^63` Go panics and the model gives `none`. A 32-bit `int` keeps
   the low 32 bits of `n`, so that Go returns a root for some `n ≥ 2^32` where the model gives
   `none`. Every caller passes `n ≤ 2^depth`, which is at most 64 there.
3. **Lengths of `2^64` or more.** `uint64(len(x))` is `x.length.toUInt64`, which wraps for a list
   that no Go slice can be as long as.
4. **`int` does not overflow.** Every `int` of the package is a length, an index, a depth of at
   most 66 or a count of at most 320.
5. **The frame of `keccakF1600x4`** is not initialized in the assembly. The model starts it as
   zero. Every lane of it is written before it is read.
6. **A `Value` of the model** can have any kind and any error. A `Value` of Go has a kind of 0 to
   8, because its fields are not exported. The statements that quantify over all values hold for
   the others too.
7. **A part that overlaps the chunk** in `reader.next(chunk)`. The model reads all parts before it
   writes the chunk. Every caller passes a chunk of its own.
8. **Round constants that overlap the state** in `keccakF1600x4(a, rc)`. The model keeps the
   constants that it is given. The one caller passes the table `roundConstants`.
9. **A nil pointer** for the result of `hash`, and a nil receiver of a method, panic in Go. The
   models have no pointers.
10. **`le64At` and `Root.lane`** give zero bytes past the end of their argument, where
    `binary.LittleEndian.Uint64` panics. Every use has 8 bytes. So the model of `shake256` would
    not show a loop that reads an 18th word of its block (`docs/MUTATION.md`, H10).
11. **`Root.copyAt`** at an offset past the end leaves the root as it is, where the slice
    expression of Go panics. `Sequence.append` returns `none` before it gets there.

## What a model cannot say

A model is a function of its arguments. So the statements say nothing about:

- **writes to an argument or to a variable of the package.** A `Container` that sorted or
  overwrote its `fields` slice would have the same model. `go/props` tests that the arguments and
  the results of repeated calls stay the same;
- **concurrent use**, which the package allows for everything but a list or vector that is being
  filled;
- **the identity and the text of the errors**: `errors.Is` and `Error()`. `go/props` tests that
  the seven errors differ;
- **that `Vector`, `List` and `ProgressiveList` are three types** that cannot be converted into
  each other or copied without a warning of `go vet`;
- **time, memory and allocation.**
