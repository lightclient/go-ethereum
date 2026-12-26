# Review of the statements: `Claims.lean` and `Driver.lean` (claims-opus)

Checkout `aaa1b24`, Go source at `5a467b0c0`.

## Result

I found no statement that is false or vacuous. For integers, bytes, bitfields, lists, containers,
unions and signing hashes, the statements fix the root for every argument that Go can pass.

What is missing is how a root and an error leave the package. `Value.Err()`, `Value.Root()` and
`FromRoot` are fixed by no statement. The statements use the package's own `Err`, `fail`,
`firstError` and `Kind.size` as their vocabulary, so a mistake in one of those changes the statement
together with the code. The caller in `core/types` depends on the first three.

I tested this by changing the package. A *patch* below changes the named function in a copy of the
Lean package, and repairs the proofs that unfold this function. `Claims.lean`, `Driver.lean` and
`Spec/` are the original files, byte for byte. *Proved* means that `lake build FvSsz2.Proofs.All`
succeeds and `Proofs.verified` depends on `propext`, `Classical.choice` and `Quot.sound` only. All 11
patches are proved. For F5 and F6 there is no patch, because the models cannot express the change.

The real package does what its documentation says for every input below; I ran each one in Go. These
are gaps in the statements, not bugs in `ssz2`.

Severity:

- **high**: every root or every error passes through the function, and no statement fixes it. The
  changed package gives a wrong root, or no error for a misfit.
- **medium**: a documented property that the models cannot express, or a text that promises more
  than its statement.
- **low**: a case that only a value reaches which no declaration returns, or a wording.

## Findings

Roots are given by their first 6 bytes.

| Id | Severity | Where | Difference | Confirmed how |
|---|---|---|---|---|
| F1 | high | `Value.Err()`: `Model/Basic.lean:152`, used by nearly every statement, subject of none | `Value{}`, `Container()` and a `List[uint64, 4]` with a `uint32` have `ErrNoValue`, `ErrIllegalType` and `ErrElementType`. In a changed package `Err()` is nil for all three, and `ErrRange` for every other failure. | patches 02, 09, 10 proved; `#eval`; Go |
| F2 | high | `ContainerErrors`, `ProgressiveContainerErrors`: `Claims.lean:355`, `:394` say `match Model.firstError vs` | `Container(Value{}, Uint64(1))` has `ErrNoValue`. In a changed package it has root `154ec11e465c` and no error, while `Err()` is correct. | patches 05, 11 proved; `#eval`; Go |
| F3 | high | `FromRoot`: `Model/Basic.lean:169`, in no statement | `FromRoot(010203…)` has root `010203000000`. In a changed package it has root `000000000000`. | patch 01 proved; `#eval`; Go |
| F4 | high | `Value.Root()`: `Model/Basic.lean:158`, in no statement | `Uint8(7).Root()` is `070000000000`, nil and `Uint8(256).Root()` is zero, `ErrRange`. In a changed package `Root()` is zero, nil for every value. | patches 03, 04 proved; `#eval`; Go |
| F5 | medium | `Sequence.Value`: `Model/Value.lean:459`; `sequenceValue`: `Claims.lean:283` | `List[uint64, 9]`: append 1, 2, call `Value()`, append 3, call `Value()`. The root is `a6c180a04455`. With a `Value()` that changes its receiver it is `2a507a9afbb5`, without an error. | theorem `valueM_snd`; `#eval`; Go |
| F6 | medium | `doc.go:85-87` "values, containers and unions are immutable"; not in `HUMAN-REVIEW.md` section 5 | `Container(fields...)` twice with the same slice gives `2046ddc5c6fd` twice. With a `Container` that hashes in place it gives `2046ddc5c6fd`, then `1e42c73e2661`. | Go; geth's own tests pass too |
| F7 | medium | `BuildSound`: `Claims.lean:549`, `HUMAN-REVIEW.md:50`, `Driver.lean:60-62` | "a value that is not of its type gets an error, never a root". `Bitvector[10]` with 9 bits, a `Container` with a field missing and one with a field of another type all get a root without an error. `build` is `none` there, so `BuildSound` is silent. | `#eval`; unchanged Go |
| F8 | low | zero `Union`: `value.go:350`, `errors.go:43`; no statement | `Union{}.Value(5, Uint64(1))` and `Union{}.None()` have `ErrSelector`. In a changed package both have a root. | patch 07 proved; `#eval`; Go |
| F9 | low | `SequenceErrors`: `Claims.lean:335` says `s.kind.size = 0` for "an unknown kind" | `NewList(Kind(9), 4).Value()` has `ErrIllegalType`. In a changed package it has a root. | patch 06 proved; `#eval`; Go |
| F10 | low | `HUMAN-REVIEW.md:66-67`: the size hypotheses "exclude only what Go cannot hold" | `List[ByteList[2**64], 4]` of `[]` is hashed by `NewList(KindComposite, 4)`, and the root `5aa47a6cc118` is right. `Build` excludes it, because `maxParam` counts the inner limit. `ListOf` and `BuildSound` cover it. | `#eval`; unchanged Go |

Patch 12 has the changes 01 to 07 in one package. It is proved as well.

## Details

**F1, `Err()`.** The statements say `v = fail err`, and both `fail` and `Err` are the package's own.
No statement says `(fail err).Err = some err`. `BuildSound` is the only one that needs an error to be
reported, and only for a misfit that `build` can construct. Those fail with `ErrRange`, `ErrLength`,
`ErrLimit` or `ErrSelector`, never with the other three. With patch 10, `ErrRange` is the only code
that a user ever sees, and three classes of misfits have no error at all.

`core/types/tx_frame_ssz.go` returns `ssz2.Value{}` to report malformed input (lines 181, 187, 203)
and tests `Err()` (lines 114, 123). With patch 02 applied to the Go code, `sszPayloadRoot` accepts a
transaction whose nonce keys are `c1 00`: root `9d0fe0cf6818`, `ok = true`. The real one gives
`ok = false`.

**F2, `firstError`.** This is independent of F1. In patch 11, `Err()` is the original, and
`firstError` passes over the three classes that `build` cannot construct. A container around a list
with a `uint32` in a `List[uint64, 4]` then has a root. The documentation says that an error reaches
"everything that it is a part of". In patch 05, `firstError` returns the last error:
`Container(Uint8(256), ByteVector(1, nil))` gives `ErrLength`, where the documentation says the first
one, `ErrRange`. `SequenceErrors` does not have this problem for the error of an element: it uses
`appendError`, which `Claims.lean` defines itself.

**F3, `FromRoot`.** `Claims.Verified` does not depend on `Model.FromRoot` or on `Model.Value.zero` at
all. I computed the definitions that the statement reaches: these two are the only ones of 167 in
`Model/` that it does not. `sszTxRoot` and `frameTxSigningHash` go through `FromRoot` and drop the
error (lines 159, 229). With patch 01 applied to the Go code, transactions with nonce 1 and nonce 2
have the same signing hash `dc3f48c001c0`. The real ones are `f5bea3978958` and `f785c27e3dcb`.

**F4, `Root()`.** `Build` and all other statements end at the field `root`, which is not exported.
The model of `SigningHash` calls `Root()`, but its statement does not name it, and a `SigningHash`
that reads the fields itself has the same statement (patch 03). In patch 04, `fail` leaves bytes in
the root: `Uint8(256).Root()` is then `ffffffffffff` together with `ErrRange`. `doc.go:69` excludes
that, and so does the comment of `SequenceErrors` ("an error or a root, never both").

**F5, `Value()` and then `Append`.** `list.go:104` says "More elements can follow". The model of
`Value()` returns the result only, so that no statement can speak about the receiver.
`docs/MODELS.md:33` says that such a method "returns the new receiver together with its result".
`Sequence.Value`, `Tree.root`, `Tree.binaryRoot` and `UnionType.has` do not follow that. The changed
`Value()` adds the unfinished chunk to `s.tree` instead of to the copy `t := s.tree`. `valueM_snd`
proves that its result is that of the model for every receiver. geth's `TestValueKeepsList` finds
this change.

**F6, effects.** A model is a function of its arguments, so a write to an argument or to a package
variable is invisible. The changed `Container` hashes level by level in its variadic slice, as
`blockRoot` does in its array. Every single call returns the right root, which is all that
`ContainerOf` asks. The caller's slice is overwritten: `fields[0]` was `Uint64(1)`, and its root is
then `1e42c73e2661`. The complete `ssz2` tests and the frame tests of `core/types` pass with this
change, so today neither a proof nor a test covers it. "Can be used concurrently" has no statement
either, but geth has a test for it (`TestConcurrent`).

**F7, `BuildSound`.** `build` returns `none` for a panic and for "a value of another shape than its
type". The second case is not one that "the Go functions cannot be called with":

| Type | Value | Specification | `build` | Go |
|---|---|---|---|---|
| `Bitvector[10]` | 9 bits, all 1 | not a value | `none` | `ff0100000000`, nil |
| `Container[uint64, uint64]` | one field, 1 | not a value | `none` | `010000000000`, nil |
| `Container[uint64, uint64]` | 1, `true` | not a value | `none` | `b516c8f362fc`, nil |

The package cannot detect these, and `doc.go` says so for field types. The statement is fine. Its
comment and `HUMAN-REVIEW.md` promise more than it says.

**F8, zero values.** `ProgressiveContainerErrors` covers the zero `ProgressiveContainer`. Nothing
covers the zero `Union`, nor the zero `ProgressiveList`. The zero `List` and `Vector` are covered,
because both are `NewList 0 0` in the model.

## What would close them

`lean/scratch/Missing.lean` has five statements, proved for the models as they are:

| Statement | Closes | False for patch |
|---|---|---|
| `ValueMethods`: `Err()` and `Root()` of a value with a kind, of `fail err` and of `Value{}` | F1, F4 | 02, 03, 04, 09, 10 |
| `FirstError`: `firstError vs = vs.findSome? Value.Err` | F2 | 05, 11 |
| `FromRootOf`: `FromRoot root = composite root` | F3 | 01 |
| `ZeroUnion`: every selector and `None()` give `ErrSelector` | F8 | 07 |
| `UnknownKinds`: a size of 0 exactly for what is not one of the eight constants | F9 | 06 |

- F5 needs a model of `Value()` that returns the receiver.
- F6 needs a line in section 5 of `HUMAN-REVIEW.md`, and a Go test. `scratch/go/zz_props_test.go`
  is one.
- F7 and F10 need a change of the text.

## What fixes each exported name

| Exported | Fixed by | Open |
|---|---|---|
| `Bool`, `Uint8` to `Uint64`, `Uint128`, `Uint256` | `Basics`: kind, root and error for every argument, nil included | |
| `ByteVector`, `Bitvector`, `Bitlist`, `ProgressiveBitlist` | the statements of these names, for every length and slice | |
| `ByteList`, `ProgressiveByteList` | the same, for every split into parts, and for totals of `2^64` or more | |
| `NewVector`, `NewList`, `NewProgressiveList`, `Append`, `Value` | `VectorOf`, `ListOf`, `ProgressiveListOf`, `SequenceErrors` | F5, F8, F9 |
| `Container` | `ContainerOf`, `ContainerErrors` | F2, F6 |
| `NewProgressiveContainer` | `…Legal` and `…Panics` together: every string | |
| `ProgressiveContainer.Value` | `ProgressiveContainerOf`, `ProgressiveContainerErrors`, zero value included | F2, F6 |
| `NewUnion`, `NewCompatibleUnion` | the statements of these names, for every argument | |
| `Union.Value`, `Union.None` | `UnionOf`, `CompatibleUnionOf`, `UnionErrors` | F8 |
| `SigningHash`, `SigHash` | the statements of these names, in terms of `v.root` and `v.Err` | F1, for the error |
| `Value.Err` | `Build`: nil for a value of the type. `BuildSound`: not nil for a misfit that `build` can construct | F1 |
| `Value.Root`, `FromRoot` | nothing | F4, F3 |
| `Err…` constants | which one is returned, up to F1 and F2 | that the seven differ: true in Go |
| `Kind…` constants | `kindOf`; the numbers 1 to 8 are the same in Go | |

## Checked without a finding

**Statements**

- *Hypotheses can be met.* `scratch/NonVacuous.lean` has an instance for every statement with
  hypotheses. `build` evaluates to the root of the specification for every constructor of `SszType`
  and all seven basic types, the largest integers included. One above the largest integer it gives
  `ErrRange`, or `none` for `uint64` and `uint256`, where Go cannot hold the number.
- *`∃ Holds`.* `new`, `add` and `root` chain, so that the laws amount to "for every tree that `add`
  can make". No trivial `Holds` satisfies them. I compared the conditions of the laws with every call
  of `add` and `root` in the package: depth 0 or 6, whole blocks before a block, fewer than `2^64`
  chunks, at most 320 with 64 slots. All calls meet them.
- *`∃ root, v = composite root`* in the three `…Errors` statements looks like a gap and is not one.
  `scratch/Determined.lean` proves that every composite value is the value of a `Vector[byte, 40]`.
  So `ListOf`, `ContainerOf` and the others fix the root for elements of any origin.
- *Branches.* All can be reached. Only `ErrLimit` at `2^64` elements or bytes is out of reach in
  practice.
- *Coverage of `All`.* Every statement of `Claims.lean` is a field of `All` or `Verified`, or an
  instance of one (`HashPairsGeneric`, `HashPairsAvx2`). `Verified` covers both versions of
  `hashPairs` and both values of `useAVX2`.
- *Order of errors.* As documented for `ByteVector`, `Bitvector`, `Bitlist`, `Append`, `Value`,
  `ProgressiveContainer.Value` and `Union.Value`, up to F2.
- *Panics.* Every exported function whose model can panic has `∃ v, … = some v` for arbitrary
  arguments, except for the three `New…` functions whose panics are documented and stated. The integers,
  `Err`, `Root`, `FromRoot`, `Union.Value` and `Union.None` cannot panic by the type of their model.
  I read the Go code of these: no index can be out of range, and a nil `*uint256.Int` is handled.
  `UnionType.has` would hide such a panic (`none => false`, `Model/Value.lean:322`), but the selector
  is at most 127 there.

**Sizes**

- Slice lengths, numbers of fields and `UInt64` parameters are below `2^64` in Go. The sum of several
  parts need not be, and the two statements with parts cover that case.
- `ProgressiveListOf` stops at `2^64 - 1` elements. `SequenceErrors` covers the next one (`ErrLimit`).
- `length ≤ 320`: `NewProgressiveContainerPanics` covers longer strings.
- `n < 256` in `MixIn`: selectors are at most 127.
- `maxParam` excludes legal SSZ types with a limit of `2^64` or more. `doc.go` says that the package
  does not have them (but see F10).

**Definitions.** `Represents`, `IsRootOf`, `RepresentAll`, `RepresentFields`, `appendError`,
`bitsError`, `unpackBits`, `limbsValue`, `kindOf`, `firstIsNone`, `activeFieldsString`, `maxParam` and
`maxLength` say what their comments say. I read all of them and evaluated `appendError`, `bitsError`,
`unpackBits`, `limbsValue`, `kindOf`, `maxParam` and `maxLength` at their edges.

**Driver**

- `build` follows every row of the table in `doc.go`.
- I found no legal type and value for which another documented way gives another root. The other ways
  are covered: `uint8` through `NewList` and its siblings (`ListOf` and its siblings), several parts,
  and nil integers.
- `build` never calls `FromRoot`, `Root`, `SigningHash` or `SigHash`, and calls `Value()` only once
  per list. The two signing hashes have their own statements. The others are F3, F4 and F5.

**Documented properties outside the statements**

- The 96 slots follow from `ProgressiveTreeLaws.add` and `ProgressiveListOf`. The number
  10,262,108,525,909 is not in `Claims.All`, but `Proofs.Trees.frontier` proves it for the model.
- In Go: the sizes are 2680, 2680 and 3960 bytes ("about 2.7 kB", "about 4 kB"). The seven errors
  are pairwise different under `errors.Is`. Exactly the kinds 1 to 8 are known. Arguments stay
  unchanged. `Value()` between calls of `Append` agrees with a new list in 9,624 cases, over all kinds
  and the three sequence types. `TestConcurrent` passes with the race detector.
- Linear time and heap allocation have no statement, as `HUMAN-REVIEW.md` says for allocation.

**Not checked.** The specification against the EIPs, and the models against the Go code beyond the
functions named here. A nil receiver ("panics") is not modelled; I did not run it. `HUMAN-REVIEW.md`
and `MODELS.md` refer to `docs/CONFORMANCE.md`, `docs/MACHINE.md`, `docs/COVERAGE.md` and `go/`. None
of them is in this checkout, so I did not look at the evidence that they name.

## How to repeat it

Everything is under `lean/scratch/` of `/root/frames/fv-ssz2-wt/rev-claims-opus`, not committed.

- `run-mutants.sh` applies each patch of `mutants/` to a fresh copy, compares the statements, the
  driver and the specification with the originals, and builds `Proofs.All`. It takes 3 minutes. The
  last run was after the last change of a patch: 11 of 11 build.
- Patches 01 to 04 need no change of a proof. In the others I repaired or added 1 to 5 proof files,
  because their scripts unfold the changed function.
- `cd lean && lake env lean scratch/<file>.lean` for `Missing`, `Reuse`, `Determined`, `NonVacuous`,
  `Closure`, `Gaps` and `MutantEval`.
- `go/`: the changes in Go, for `go test -overlay <file>.json` in the go-ethereum tree. Nothing was
  written there. geth's own tests find every change except that of F6.
