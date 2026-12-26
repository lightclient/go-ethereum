# Is a wrong model noticed?

Every claim of `lean/FvSsz2/Claims.lean` is proved for the models of `lean/FvSsz2/Model/`, and two
test suites compare the models with the Go functions (`docs/CONFORMANCE.md`). Both are worth something
only if they fail for a wrong model. This experiment changes the models, one small fault at a time, and
looks at what the claims and the tests make of it.

**Result.** Of 231 wrong models, the claims reject 200. The tests notice 23 more. Seven pass both, and
one fault can no longer be written, because the model does not compile with it.

| | Mutants | The tests notice |
|---|---:|---:|
| A claim is false | 200 | 197 |
| The model does not compile with the fault (V43) | 1 | |
| Every claim holds, and the tests notice (section 2) | 23 | 23 |
| Every claim holds, and the tests pass (section 3) | 7 | 0 |
| All | 231 | 220 |

- A claim is false for every mutant that changes the result of an exported function. In the first run,
  this was not so for 13 of them (section 1). The experiment shows no statement that is missing.
- One model still hides a fault of the Go code: `shake256` (H10, section 1). `Reader.next` hid one
  too (R23): with that fault, `ByteVector(81, b)` panics in Go, and every claim held for the model.
  This experiment found it, and the model of `next` is stricter since then.
- The 30 mutants that pass every claim make no difference to what an exported function returns. 20 of
  them leave out a panic that no caller reaches. No claim can see that, and this is what the tests are
  for: they notice 16 of the 20. Two of the 16 are noticed only since `go/trace` has fixed lines for
  them (R22, T39).
- The seven of section 3 are what is left for a person who reads the models against the Go source.

The Go code is right in all of these places. No build and no test ran into the time limit of 15 minutes.

## How to read a verdict

**Build.** A mutant is *noticed* if `lake build FvSsz2.Proofs.All` fails with the patch applied, and
*survived* if it succeeds. The module is the first one with an error, in the order of the imports. For
V43 there is *no model*: the changed model does not compile, and there is nothing to prove or to test.

**A failed build does not show that a claim is false.** Five controls are changes that compute the same.
The build fails for four of them, because a proof unfolds the definition that has changed: C01, C03, C04
and C05. A real fault can fail the build in the same way, while every claim is still true. That is so
for 16 of the 30 mutants that pass every claim. So there is a second verdict.

**Claims.** `mutation/Check.lean` evaluates instances of the claims for every mutant, except for claims
that do not depend on the changed file. Each of the 48 claims is false for at least one mutant.

- *false*: an instance of the listed claims is false, or `mutation/refutations/` has a proof that the
  claim is. No proof of it can go through.
- *hold*: every claim is proved for the mutant. Either it survived, or the build succeeds after the
  changes to the proofs in `mutation/repairs/`. These touch nothing but files under `Proofs/`, and
  the claims stay as they are.

A mutant without either would be *open*. There is none.

**Tests.** `difftest` and `trace` are built with the changed model and replay what the Go functions
returned with seed 1: 391,882 lines, the ones of `scripts/trace.sh` and of the part `difftest` of
`scripts/conformance.sh`. They *notice* a mutant if a line differs, and *pass* if none does. For the
controls, they pass. The Go code is the original one, so that the tests say whether a wrong
transcription of it is noticed. The reference corpus is left out: it calls exported functions only, and
a mutant that passes every claim passes it as well.

Every mutant changes the result of a model for some input, except for H10 and V43. A false claim shows
it, or the input in `mutation/witness/`.

## 1. What the first run found

The first run was on commit `aaa1b24`, with 217 of these mutants and without the tests. (New are H17,
T36 to T39, R20 to R24, V90, V91, A27 and A28.) It found 13 mutants that passed every claim, although
an exported function returned something wrong. `Claims.lean` has the section "What leaves the package"
since then. Each of the 13 makes one of its statements false, so that nothing is left of this gap:

| Id | What is wrong | How a caller sees it | Rejected by |
|---|---|---|---|
| B21 | The zero `Value` gives no error | `Container(Uint64(1), Value{})` returns a root for a field that was never set | `ValueMethods` |
| B29 | Containers pass over a field that was never set | The same, although `Value{}.Err()` is right | `FirstError` |
| B18, B22 | Every failure gives the same error | `ByteList(1, []byte{1, 2}).Err()` is not `ErrLimit` | `ValueMethods` |
| B24 | The last error instead of the first | `Container(Uint8(256), Value{}).Err()` is not `ErrRange` | `FirstError` |
| B20 | The zero `Value` gives another error | `Value{}.Err()` is not `ErrNoValue` | `ValueMethods` |
| B19 | A failed value has a root that is not zero | `Uint8(256).Root()` returns it, next to the error | `ValueMethods` |
| B26 | `FromRoot` returns no value | `FromRoot(root).Err()` is not `nil` | `FromRootOf` |
| B12 | `KindBool` and `KindUint8` are one kind | A list of `uint8` takes `Bool(true)`. Not in Go: both are cases of one `switch` in `size`, which would not compile | `Kinds`, `KindSizes` |
| B13 | Two kinds have swapped numbers | Only with a number as a kind: `NewList(Kind(6), n)` is a list of `uint256` | `Kinds`, `KindSizes` |
| B15 | An unknown kind has a size | `NewList(Kind(9), 4).Value()` returns a root instead of `ErrIllegalType` | `KindSizes`, `ZeroSequences` |
| V81 | `NewList` replaces an unknown kind | The same | `SequenceNew` |
| V53 | The zero `Union` gives another error | `Union{}.Value(1, v).Err()` is not `ErrSelector` | `ZeroUnion` |

The new statements decide four more. `SequenceNew` says how many slots the stack of a list has, and
rejects V56, V57 and V58. For these, there was only an argument: they return something wrong for
`2 ^ 63` elements and more. `ValueMethods` rejects B27, a wrong definition of the zero `Value` that no
statement used before.

### Faults in Go that a model hides

A model can have a result where the Go function panics. A fault in the Go code that ends in such a panic
is hidden: the claims hold for a faithful transcription of the wrong code. The first run found four such
faults, and the second run a fifth one, R23. The models are stricter now, and show four of the five:

| Id | The fault in Go | What the model does with it |
|---|---|---|
| A16 | `dst, src = dst[4:], src[8:]` panics when 2 or 3 pairs are left. `ByteVector` reaches this from 81 bytes on | Shown. `hashPairsAvx2Loop` checks the bounds of the slices, and `HashPairsAvx2` and `ByteVector` are false |
| A15 | `keccakF1600x4` runs on a processor without AVX2, and the program crashes | Shown. `keccakF1600x4OnCpu` is `none` without AVX2, and `HashPairsAvx2` and `ByteVector` are false |
| V43 | `has` indexes `options[2]` for a selector from 128 on | The model does not compile. Its index needs a proof that `selector / 64` is below 2 (`UnionType.has_index`). The changed check allows 128, for which there is no such proof |
| R23 | `r.index <= len(r.parts)` in the loop of `next`, with `<=` for `<`, reads one part too many. `ByteVector` panics unless its length is a multiple of 40 | Shown. `r.parts[r.index]` is `none` past the end, and `ByteVector` and seven more claims are false. Until this experiment found it, the model took an empty part there, the root was right, and every claim held |
| H10 | `shake256` reads a word past the end of its block, and panics | **Hidden.** `le64At` is zero past the end, and the hash is right. Every claim holds |

`docs/MODELS.md` says in item 10 that `le64At` is zero past the end. `shake256` would show the fault
if a missing byte were `none`, as a missing part is in `next` now. That takes a change of the proofs
about `hash` and `shake256`, and was not done.

The tests would find the fault in Go. With the fault in the Go code and in the model, 140 of the 1,910
cases of `difftest` for the amd64 build differ for H10, because Go panics there. For R23, with the model
as it was, 135 of them differed.

I went through every index and slice expression of the Go code for this. Two more have a result in the
model where Go would panic: `part[:chunkSize]` in `next` and `elem.root[:size]` in `Append`. The claims
reject the slips that I tried there: R24, and `elem.root[:8*size]`. For R24, this takes `ByteList`, whose
bytes come in several parts. The model of `ByteVector` returns the right root, and Go a wrong one.

`mutation/go/run.sh` makes the changes of both tables and of R24 in the Go package, except for A15, and
shows what a caller sees. The tests of go-ethereum fail for each of them, except for B13, and for B12,
which does not compile.

## 2. What only the tests notice

A claim says that a function does not panic, which means that the model does not return `none`. If a
model forgets a panic, the claim is no harder to prove. These mutants replace a `none` of a model by a
result. Every claim holds, and the tests notice them, because they call the internal functions with
arguments that no exported function passes. `troot` and the like in the last column are the names that
`go/trace` gives to these calls:

| Id | Build | The panic that is left out | Lines that differ |
|---|---|---|---|
| T02 | survived | `t.stack[top]` for a negative `top` | 910 of `troot`, 754 of `tbroot`, 124 of `svalue` |
| T36 | noticed | `t.stack[top]` past the end of the stack | 992 of `troot`, 800 of `tbroot`, 24 of `svalue` |
| T04 | survived | `t.stack[t.nodes]` after `t.nodes--` below zero | 2,652 of `tadd`, 34 of `svalue`, 24 of `sappend` |
| T12 | noticed | `t.stack[t.nodes]` for the slot after the last one | 700 of `tadd`, 2 of `sappend` |
| T37 | survived | `zeroRoots[level]` past the end, in the padding of a tree | 952 of `troot`, 800 of `tbroot`, 170 of `rbin`, 48 of `svalue` |
| T38 | survived | `zeroRoots[depth]` past the end, for a tree of zeroed chunks | 676 of `tbroot`, 360 of `troot`, 142 of `rbin`, 2 of `svalue` |
| T39 | survived | `t.stack[i]` past the end, in `root` of a progressive tree that is deeper than its stack | 22 of `troot`, all of them fixed lines of `go/trace` |
| R04 | survived | `r.parts[r.index][r.offset:]` past the end of the part | 244 of `rprog`, 208 of `block`, 148 of `rbin`, 138 of `next`, 2 of `difftest` |
| R20 | survived | `nodes[i]` for the 65th chunk of `blockRoot` | 44 of `block`, 3 of `difftest` |
| R21 | noticed | `zeroRoots[level]` past the end, in the padding of `blockRoot` | 42 of `block` |
| R22 | noticed | `zeroRoots[depth]` past the end, for a reader without chunks | 6 of `rbin`, all of them fixed lines of `go/trace` |
| V38 | survived | `fields[0]` without a field | 142 of `pcval` |
| V66 | survived | `s.chunk[s.used:]` past the end of the chunk | 60 of `sappend` |
| V91 | noticed | `c.active[i/8]` past the end, in `ProgressiveContainer.Value` | 4 of `pcval` |
| H17 | noticed | `src[2*i+1]` past the end of the slice | 5 of `difftest` |
| A28 | noticed | The same in the AVX2 path | 1 of `difftest` |

These change something else that no caller of the package sees:

| Id | Build | Why it makes no difference to a caller | Lines that differ |
|---|---|---|---|
| B04 | survived | No caller shifts left by 64 or more: `t.depth < 64` is checked before `1 << t.depth` | 3,494 of `tadd`, 2,812 of `shl`, 2 of `rprog` |
| B05 | noticed | No caller asks for the trailing zeros of 0 | 150 of `tz` |
| B11 | noticed | The rest of the chunk that `copy` writes to is always zero | 4,930 of `sappend`, 742 of `next`, 6 of `difftest` |
| B17 | survived | `Err` looks at the kind first, and no function returns the field `err` of a value that has a root | 6,876 of `svalue`, 4,824 of `pbytelist`, 4,460 of `bytelist`, and 29,801 of 16 others |
| T10 | noticed | `1 << 64` is 0, and the count after `add` is not. The guard `t.depth < 64` matters only after `2 ^ 64` chunks in the last tree | 162 of `tadd` |
| T14 | noticed | Trimming saves hashes. The root is the same if it stops early, for every depth that holds the chunks | 2,076 of `tbroot`, 1,620 of `troot`, 94 of `svalue`, 92 of `rbin` |
| V13 | noticed | Every caller drops the number that `totalLen` returns with an error | 4 of `difftest` |

The numbers are small for some of them. V91 differs in 4 of the 391,882 lines, and A28 in one. R22 and T39 are
noticed by lines that were added for them: with the lines of seed 1 alone, both passed. H17, V13 and
A28 are noticed by `difftest` only.

## 3. What neither notices

Every claim holds for these, and no line of the traces differs. A person has to notice them, by comparing
the model with the Go source line by line (`docs/HUMAN-REVIEW.md`, section 3).

| Id | Build | What is wrong with the model | Why nothing shows it | What would notice it |
|---|---|---|---|---|
| H10 | noticed | `shake256` reads 18 words of its block of 17 | `le64At` is zero past the end, and so is the lane | A person who compares the bound of the loop. A model that is `none` past the end. If Go had the fault, the tests (section 1) |
| V80 | survived | `u.options[i/64]` past the end of the array is dropped instead of panicking | `NewUnion` and `NewCompatibleUnion` check the selectors before | A person. An index with a proof, as in `UnionType.has` |
| V90 | noticed | `c.active[i/8]` past the end of the chunk is dropped instead of panicking | `NewProgressiveContainer` checks the length before | A person. An index with a proof |
| A14 | noticed | `dst[i]` past the end of the array is dropped instead of panicking | The loop before it has read `src[2*i+1]`, which is further on | A person. An index with a proof |
| A27 | noticed | The kernel gives a result on a processor without AVX2 | `hashPairs` looks at `useAVX2` before it calls the kernel | A person. The tests ran on a processor with AVX2, and `trace` calls the kernel itself |
| T17 | survived | A loop without fuel returns what it has instead of `none` | The fuel is never used up: 65 checks for the 64 bits of a count | A person who checks that every loop of the models is `none` without fuel. Go has no fuel |
| A13 | survived | The states that a batch does not use are not zero | `hashPairs` stores only the states of the pairs that it has loaded | A person who compares `var a [25][4]uint64`. The result is right with any value there |

None of them makes a claim wrong for the Go code as it is. What they take away is a check of a later
change: with A27 in the model, A15 would pass every claim, as it did in the first run.

Not every panic of the models has a mutant that leaves it out. These have none, because no input of the
function reaches them, so that the mutant would compute the same:

- `Tree.addLoop`: `stack[nodes]`, after the check in `Tree.add`. `Tree.trimLoop`: `zeroRoots` at the
  trailing zeros of a count that is not zero.
- `hashPairsGeneric` and `x4Load`: `src[2*i]`, before `src[2*i+1]`. `hashPairsGeneric`: `dst[i]`, after
  both. `hashPairsAvx2Loop`: the bounds of `dst[n:]`, for the `n` that Go computes. This is the check
  that A16 needs.
- `Reader.levelLoop`: `nodes[n]` and `nodes[:2*n]`, after `Reader.readLoop`. `Reader.blockRoot`:
  `nodes[0]`.
- `checkBits`: `bits[len(bits)-1]`, after the check of the length. `newProgressiveContainerLoop`:
  `activeFields[i]`.
- The other five loops with fuel. T17 stands for all six.

## 4. Claims that are false for inputs that are too large

For four mutants, a claim is false only for more than `2 ^ 62` elements or bytes, which nobody can
evaluate. `mutation/refutations/` has a proof for each that the claim is false:

| Id | The claim that is false | For | The tests |
|---|---|---|---|
| T11 | `ProgressiveTree`: the tree of depth 62 is never complete, and the next chunk goes into a tree that is full | 6,148,914,691,236,517,206 chunks: one more than the trees up to depth 62 hold | They notice. The lines of `tadd` start from any count |
| R17 | `ProgressiveByteList`: no panic | `2 ^ 64 - 1` bytes | They pass |
| V22 | `ProgressiveByteList`: a root | `2 ^ 64 - 1` bytes | They notice. The lines of `seqprog` have the state of a list, with its limit |
| V12 | `ProgressiveByteList`: `ErrLimit` | parts of `2 ^ 64 - 1` and 5 bytes | `difftest` passes, and `trace` does not compile |

In the first run, T11 was open: there was an argument, and no proof.

## 5. What the tests would find without the claims

The tests notice 197 of the 200 mutants that a claim rejects. They miss three. R17 and V12 are wrong only for
inputs that are too large to replay (section 4). B27 changes the definition `Value.zero`, which no model and
no line of the traces uses.

So the tests notice more of these mutants than the claims do, 220 against 200. This says little about the two
in general. The mutants were chosen to find gaps of the claims, and nearly all of the faults show for small
inputs. A claim is about every input. The tests are about 391,882 lines, and R22 and T39 show what a line more
or less can do.

`trace` does not compile with V11, V12, V13, V42, V82 and V89, because it proves that `totalLen` looks at
nothing but the lengths of the parts, or uses the type of `Union.options`. `scripts/trace.sh` fails for these,
without saying on which input. `difftest` compiles, and notices all of them but V12.

## 6. Limits of the experiment

- The mutants were chosen by hand. There is one for every function of the models at least, and more
  where a claim looked as if it might not see a branch. 231 changes do not show that there are no
  other gaps.
- `Check.lean` evaluates the claims on small inputs, and on trees of up to `2 ^ 64 - 1` chunks that are
  built from few blocks. A claim that is not listed for a mutant can be false for it as well.
- The tests ran with seed 1 only, as in `scripts/check.sh`. Before `go/trace` had a fixed line for it,
  R22 was noticed with seed 6 and not with seeds 1 to 5: another seed can notice more.
- The tests compare a changed model with the original Go code. They do not say what would happen if the
  Go code were changed and the model with it, except where section 1 says so.
- Three loops of the Go code have no bound in the models. `zeroRoots` is a table of 65 entries, and the
  loops that store the roots, in `shake256` and in the AVX2 path of `hashPairs`, are written out. With one
  iteration more, all three panic in Go, `zeroRoots` as soon as a program starts. No mutant can show that.
- Some faults need another signature of a model, so that no mutant can express them. `Sequence.Value`
  returns no new sequence, for example. If `Value()` in Go changed the tree that it reads, instead of
  the copy `t := s.tree`, a later `Append` would go wrong, and no claim would say so. The same is true
  of a `Container` that writes to the slice of its caller. `go/props` has Go tests for these two.

## 7. All mutants

The letter of an id stands for the model: B for `Basic`, H `Hash`, T `Tree`, R `Reader`, V `Value` and A
`Avx2`. C are the controls. `mutation/results.tsv` has the complete lists of the false claims, and the
number of lines that differ for every mutant that the tests replayed to the end.

| Id | Model, Go line | Fault | Build | Claims | Tests |
|---|---|---|---|---|---|
| B01 | Basic, `hash.go:27` | Chunks have 32 bytes, as with SHA-256. | noticed in `Surface` | false: ByteVector, ByteList, ProgressiveByteList and 12 more | notice |
| B02 | Basic, `hash.go:28` | A chunk holds 256 bits. | noticed in `Reader.Numbers` | false: Bitvector, Bitlist, ProgressiveBitlist, NewProgressiveContainerLegal | notice |
| B03 | Basic, `value.go:139` | A right shift by 64 or more takes the count modulo 64, as the x86 instruction does and Go does not. | noticed in `Trees.Bits` | false: Basics, Build, BuildRoot | notice |
| B04 | Basic, `tree.go:69` | A left shift by 64 or more takes the count modulo 64, as the x86 instruction does and Go does not. | survived | hold | notice |
| B05 | Basic, `tree.go:98` | `TrailingZeros64(0)` is 63 instead of 64. | noticed in `Trees.Bits` | hold | notice |
| B06 | Basic, `tree.go:216` | `Len64` is at most 63. | noticed in `Hash.Count` | false: TreeDepth, ListOf | notice |
| B07 | Basic, `hash.go:57` | `Uint64` reads its 8 bytes big-endian. | noticed in `Hash.Lane` | false: Hash, Shake256, ZeroRoots and 20 more | notice |
| B08 | Basic, `hash.go:72` | `PutUint64` writes its 8 bytes big-endian. | noticed in `Hash.Lane` | false: Hash, Shake256, ZeroRoots and 21 more | notice |
| B09 | Basic, `tree.go:134` | The bytes of a chunk are taken in reverse order. | noticed in `Hash.Sponge` | false: Hash, Shake256, ZeroRoots and 20 more | notice |
| B10 | Basic, `tree.go:138` | `copy` leaves out the last byte of its source. | noticed in `Sequences.Bytes` | false: MixIn, Basics, ByteVector and 13 more | notice |
| B11 | Basic, `tree.go:138` | `copy` clears what is left of its destination after the bytes that it writes. | noticed in `Reader.Chunks` | hold | notice |
| B12 | Basic, `value.go:42` | `KindBool` is the same number as `KindUint8`. | noticed in `Surface` | false: Kinds, KindSizes | notice |
| B13 | Basic, `value.go:47` | The numbers of `KindUint128` and `KindUint256` are swapped. | noticed in `Surface` | false: Kinds, KindSizes | notice |
| B14 | Basic, `value.go:59` | A `uint16` takes up 4 bytes of a chunk. | noticed in `Surface` | false: Basics, ListOf, VectorOf and 6 more | notice |
| B15 | Basic, `value.go:71` | An unknown kind has the size of a composite value instead of 0. | noticed in `Surface` | false: KindSizes, ZeroSequences | notice |
| B16 | Basic, `value.go:75` | A composite value has the kind `KindUint256`. | noticed in `Surface` | false: Build, FromRootOf, BuildRoot | notice |
| B17 | Basic, `value.go:75` | A composite value has an error besides its root. | survived | hold | notice |
| B18 | Basic, `value.go:79` | Every failed value holds `ErrRange`, whatever went wrong. | noticed in `Surface` | false: ValueMethods | notice |
| B19 | Basic, `value.go:79` | A failed value holds a root that is not zero. | noticed in `Surface` | false: ValueMethods | notice |
| B20 | Basic, `value.go:97` | The zero `Value` gives `ErrIllegalType` instead of `ErrNoValue`. | noticed in `Surface` | false: ValueMethods | notice |
| B21 | Basic, `value.go:97` | The zero `Value` gives no error, so that it counts as a value with a zero root. | noticed in `Surface` | false: ValueMethods | notice |
| B22 | Basic, `value.go:95` | `Err` returns `ErrNoValue` for every failed value. | noticed in `Surface` | false: ValueMethods | notice |
| B23 | Basic, `value.go:84` | `Root` returns the root without the error. | noticed in `Surface` | false: SigningHash, SigHash, ValueMethods, BuildRootSound | notice |
| B24 | Basic, `value.go:104` | `firstError` returns the last error. | noticed in `Surface` | false: FirstError | notice |
| B25 | Basic, `value.go:102` | `firstError` looks at the first value only. | noticed in `Surface` | false: BuildSound, FirstError, BuildRootSound | notice |
| B26 | Basic, `value.go:113` | `FromRoot` returns a value without a kind, which counts as no value. | noticed in `Surface` | false: FromRootOf | notice |
| B27 | Basic, `value.go:30` | The model of the zero `Value` is a composite value. | noticed in `Surface` | false: ValueMethods | pass |
| B28 | Basic, `value.go:103` | `firstError` reads the field `err` instead of calling `Err`, which also fails for an unset value. | noticed in `Surface` | false: ContainerOf, FirstError | notice |
| B29 | Basic, `value.go:103` | `firstError` passes over a value that was never set. | noticed in `Surface` | false: FirstError | notice |
| B30 | Basic, `hash.go:57` | `Uint32` instead of `Uint64` reads 4 bytes of a lane. | noticed in `Hash.Lane` | false: Hash, Shake256, ZeroRoots and 19 more | notice |
| B31 | Basic, `hash.go:58` | Lane `j` of a node is read from byte `4*j`. | noticed in `Hash.OneBlock` | false: Hash, ZeroRoots, MixIn and 16 more | notice |
| B32 | Basic, `hash.go:76` | The last lane of a hash is not written. | noticed in `Hash.Sponge` | false: Hash, Shake256, ZeroRoots and 20 more | notice |
| H01 | Hash, `hash.go:32` | The block size is that of SHAKE128. | noticed in `Hash.Sponge` | false: Shake256, SigningHash, SigHash | notice |
| H02 | Hash, `hash.go:36` | The first padding byte is that of SHA3. | noticed in `Hash.Sponge` | false: Hash, Shake256, ZeroRoots and 21 more | notice |
| H03 | Hash, `hash.go:37` | The last padding byte is 0x01 instead of 0x80. | noticed in `Hash.Sponge` | false: Hash, Shake256, ZeroRoots and 21 more | notice |
| H04 | Hash, `hash.go:55` | `hash` puts the right node first. | noticed in `Hash.OneBlock` | false: Hash, HashPairsAvx2, MixIn and 17 more | notice |
| H05 | Hash, `hash.go:67` | The first padding byte is one word too far. | noticed in `Hash.OneBlock` | false: Hash, ZeroRoots, HashPairsAvx2 and 18 more | notice |
| H06 | Hash, `hash.go:68` | The last padding byte is byte 134 of the block instead of byte 135. | noticed in `Hash.OneBlock` | false: Hash, ZeroRoots, HashPairsAvx2 and 18 more | notice |
| H07 | Hash, `hash.go:61` | The last 8 bytes of the left node are not hashed. | noticed in `Hash.OneBlock` | false: Hash, ZeroRoots, HashPairsAvx2 and 16 more | notice |
| H08 | Hash, `hash.go:86` | `shake256` does not panic for a whole block of data. | noticed in `Hash.OneBlock` | false: Shake256 | notice |
| H09 | Hash, `hash.go:87` | The last padding byte replaces the first one where they share a byte. | noticed in `Hash.OneBlock` | false: Shake256 | notice |
| H10 | Hash, `hash.go:88` | `shake256` reads a word past the end of the block, where Go panics. | noticed in `Hash.OneBlock` | hold | pass |
| H11 | Hash, `hash.go:47` | `zeroRoots[d]` is the root of depth `d+1`. | noticed in `Hash.ZeroRoots` | false: ZeroRoots, EnvLawful, ByteVector and 14 more | notice |
| H12 | Hash, `hash.go:46` | The trees use a table `zeroRoots` that holds only zeroed chunks. | noticed in `Hash.ZeroRoots` | false: EnvLawful, ByteVector, ByteList and 11 more | notice |
| H13 | Hash, `hash_generic.go:25` | `hashPairs` hashes the left node of a pair with itself. | noticed in `Hash.Pairs` | false: HashPairsGeneric, HashPairsAvx2, ByteVector and 9 more | notice |
| H14 | Hash, `crypto/keccak/sha3.go:99` | `F1600` swaps lanes (1, 0) and (0, 1) of its argument. | noticed in `Hash.Sponge` | false: Hash, Shake256, ZeroRoots and 22 more | notice |
| H15 | Hash, `crypto/keccak/sha3.go:99` | `F1600` swaps lanes (1, 0) and (0, 1) of its result. | noticed in `Hash.Sponge` | false: Hash, Shake256, ZeroRoots and 22 more | notice |
| H16 | Hash, `hash.go:70` | The result of the permutation is not used. | noticed in `Hash.Sponge` | false: Hash, Shake256, ZeroRoots and 22 more | notice |
| H17 | Hash, `hash_generic.go:25` | `src[2*i+1]` past the end of the slice is a zeroed node instead of a panic. | noticed in `Hash.Pairs` | hold | notice |
| T01 | Tree, `tree.go:48` | A progressive tree starts with a tree of 4 chunks instead of 1. | noticed in `Trees.Progressive` | false: ProgressiveTree, ProgressiveListOf, ProgressiveContainerOf and 4 more | notice |
| T02 | Tree, `tree.go:98` | A negative index into the stack reads slot 0 instead of panicking. | survived | hold | notice |
| T03 | Tree, `tree.go:62` | The loop of `add` has fuel for 62 merges, where 63 can be needed. | noticed in `Trees.Add` | false: BinaryTree | notice |
| T04 | Tree, `tree.go:64` | `add` stops instead of panicking if there is no node left to merge with. | survived | hold | notice |
| T05 | Tree, `tree.go:64` | `add` merges two nodes with the right one first. | noticed in `Trees.Add` | false: BinaryTree, ProgressiveTree, ByteVector and 11 more | notice |
| T06 | Tree, `tree.go:62` | `add` merges once too seldom. | noticed in `Trees.Add` | false: BinaryTree, ProgressiveTree, ByteVector and 11 more | notice |
| T07 | Tree, `tree.go:62` | `add` merges once too often. | noticed in `Trees.Add` | false: BinaryTree, ProgressiveTree, ByteVector and 14 more | notice |
| T08 | Tree, `tree.go:67` | `add` counts a subtree as a single chunk. | noticed in `Trees.Add` | false: BinaryTree, ByteVector, ByteList and 3 more | notice |
| T09 | Tree, `tree.go:71` | The trees of a progressive tree grow by 2 instead of 4. | noticed in `Trees.Add` | false: ProgressiveTree, ProgressiveListOf, ProgressiveContainerOf and 4 more | notice |
| T10 | Tree, `tree.go:69` | The guard `t.depth < 64` of a progressive tree is missing. | noticed in `Trees.Add` | hold | notice |
| T11 | Tree, `tree.go:69` | The guard is `t.depth < 62`, so that the tree of depth 62 is never complete. | noticed in `Trees.Add` | false: ProgressiveTree | notice |
| T12 | Tree, `tree.go:58` | `add` drops a node for the slot right after the stack instead of panicking. | noticed in `Trees.Frontier` | hold | notice |
| T13 | Tree, `tree.go:98` | The trimming in `binaryRoot` drops one subtree too many. | noticed in `Trees.Root` | false: BinaryTree, ProgressiveTree, ByteVector and 13 more | notice |
| T14 | Tree, `tree.go:98` | The trimming in `binaryRoot` stops after one subtree. | noticed in `Trees.Root` | hold | notice |
| T15 | Tree, `tree.go:98` | The trimming in `binaryRoot` compares every subtree with a zeroed chunk. | noticed in `Trees.Root` | false: BinaryTree, ProgressiveTree | notice |
| T16 | Tree, `tree.go:98` | The trimming in `binaryRoot` has fuel for 63 subtrees, where 64 can be needed. | noticed in `Trees.Root` | false: BinaryTree | notice |
| T17 | Tree, `tree.go:98` | The trimming in `binaryRoot` returns what it has when its fuel is used up. | survived | hold | pass |
| T18 | Tree, `tree.go:111` | `binaryRoot` puts the node to the left of the subtree from the stack. | noticed in `Trees.Root` | false: BinaryTree, ProgressiveTree, ByteVector and 7 more | notice |
| T19 | Tree, `tree.go:110` | `binaryRoot` takes the subtree one slot too high on the stack for the sibling. | noticed in `Trees.Root` | false: BinaryTree, ProgressiveTree, ByteVector and 7 more | notice |
| T20 | Tree, `tree.go:113` | `binaryRoot` pads with a zeroed chunk at every level. | noticed in `Trees.Root` | false: BinaryTree, ProgressiveTree, ByteVector and 12 more | notice |
| T21 | Tree, `tree.go:113` | `binaryRoot` pads on the left. | noticed in `Trees.Root` | false: BinaryTree, ProgressiveTree, ByteVector and 12 more | notice |
| T22 | Tree, `tree.go:108` | `binaryRoot` stops one level below the root. | noticed in `Trees.Root` | false: BinaryTree, ProgressiveTree, ByteVector and 12 more | notice |
| T23 | Tree, `tree.go:103` | `binaryRoot` returns a zeroed chunk for zeroed chunks of any depth. | noticed in `Trees.Root` | false: BinaryTree, ProgressiveTree, ByteVector and 3 more | notice |
| T24 | Tree, `tree.go:87` | `root` swaps the two children of the spine of a progressive tree. | noticed in `Trees.Progressive` | false: ProgressiveTree, ProgressiveListOf, ProgressiveContainerOf and 4 more | notice |
| T25 | Tree, `tree.go:84` | `root` leaves out the zeroed chunk that ends the spine. | noticed in `Trees.Progressive` | false: ProgressiveTree, ProgressiveListOf, ProgressiveContainerOf and 4 more | notice |
| T26 | Tree, `tree.go:206` | `chunkCount` rounds down. | noticed in `Hash.Count` | false: ChunkCount, ByteVector, ByteList and 10 more | notice |
| T27 | Tree, `tree.go:208` | `chunkCount` counts a chunk too many if the last one is full. | noticed in `Hash.Count` | false: ChunkCount, ByteVector, ByteList and 6 more | notice |
| T28 | Tree, `tree.go:205` | `chunkCount` returns 0 instead of panicking for a divisor of 0. | noticed in `Hash.Count` | false: ChunkCount | notice |
| T29 | Tree, `tree.go:216` | `treeDepth` is one too large for a power of two. | noticed in `Hash.Count` | false: TreeDepth, ByteVector, ByteList and 9 more | notice |
| T30 | Tree, `tree.go:214` | `treeDepth` is 1 for no chunks. | noticed in `Hash.Count` | false: TreeDepth, ByteList, Bitlist, ListOf | notice |
| T31 | Tree, `tree.go:225` | `mixIn` writes the number to the end of the chunk. | noticed in `Hash.MixIn` | false: MixIn, ByteList, ProgressiveByteList and 10 more | notice |
| T32 | Tree, `tree.go:226` | `mixIn` puts the number before the root. | noticed in `Hash.MixIn` | false: MixIn, ByteList, ProgressiveByteList and 10 more | notice |
| T33 | Tree, `tree.go:221` | `mixIn` takes its shortcut for every number 0, whatever the root is. | noticed in `Hash.MixIn` | false: MixIn, ByteList, Bitlist and 2 more | notice |
| T34 | Tree, `tree.go:103` | The table `zeroRoots` has 64 entries, and `binaryRoot` panics for no chunks at depth 64. | noticed in `Trees.Root` | false: BinaryTree, ListOf | notice |
| T35 | Tree, `tree.go:216` | `treeDepth` rounds down, which is one too few unless the number is a power of two. | noticed in `Hash.Count` | false: TreeDepth, ByteVector, ByteList and 9 more | notice |
| T36 | Tree, `tree.go:98` | An index past the end of the stack reads slot 0 instead of panicking. | noticed in `Trees.Stack` | hold | notice |
| T37 | Tree, `tree.go:113` | `zeroRoots[level]` past the end of the table is a zeroed chunk instead of a panic. | survived | hold | notice |
| T38 | Tree, `tree.go:103` | `binaryRoot` of a tree returns a zeroed chunk for `zeroRoots[depth]` past the end of the table instead of panicking. | survived | hold | notice |
| T39 | Tree, `tree.go:87` | `root` takes a zeroed chunk for a slot past the end of the stack instead of panicking. | survived | hold | notice |
| R01 | Reader, `tree.go:133` | `next` overwrites a chunk that has bytes already, if the next part has 40 or more. | noticed in `Reader.Next` | false: ByteList, ProgressiveByteList | notice |
| R02 | Reader, `tree.go:138` | `next` copies every part to the start of the chunk. | noticed in `Reader.Next` | false: ByteList, ProgressiveByteList | notice |
| R03 | Reader, `tree.go:141` | `next` drops the rest of a part when the chunk is full. | noticed in `Reader.Next` | false: ByteList, ProgressiveByteList | notice |
| R04 | Reader, `tree.go:132` | `next` returns instead of panicking if the offset is past the end of the part. | survived | hold | notice |
| R05 | Reader, `tree.go:131` | The loop of `next` has fuel for one check of its condition too few. | noticed in `Reader.Next` | false: ByteVector, ByteList, ProgressiveByteList and 5 more | notice |
| R06 | Reader, `tree.go:194` | `blockRoot` pads with a zeroed chunk at every level. | noticed in `Reader.Block` | false: ByteVector, ByteList, ProgressiveByteList and 7 more | notice |
| R07 | Reader, `tree.go:194` | `blockRoot` pads with the zero root of the level above. | noticed in `Reader.Block` | false: ByteVector, ByteList, ProgressiveByteList and 7 more | notice |
| R08 | Reader, `tree.go:193` | `blockRoot` does not pad a level that has a single node. | noticed in `Reader.Block` | false: ByteVector, ByteList, ProgressiveByteList and 7 more | notice |
| R09 | Reader, `tree.go:188` | `blockRoot` has an array of 63 nodes. | noticed in `Reader.Block` | false: ByteVector, ByteList, ProgressiveByteList, Bitvector | notice |
| R10 | Reader, `tree.go:192` | `blockRoot` stops one level below the root. | noticed in `Reader.Block` | false: ByteVector, ByteList, ProgressiveByteList and 7 more | notice |
| R11 | Reader, `tree.go:176` | `binaryRoot` adds a block of 64 chunks as a single chunk. | noticed in `Reader.Binary` | false: ByteVector, ByteList, ProgressiveByteList and 2 more | notice |
| R12 | Reader, `tree.go:173` | The loop of `binaryRoot` has fuel for one check of its condition too few. | noticed in `Reader.Binary` | false: ByteVector, ByteList, ProgressiveByteList and 2 more | notice |
| R13 | Reader, `tree.go:164` | `binaryRoot` returns a zeroed chunk for no chunks, whatever the depth is. | noticed in `Reader.Binary` | false: ByteList, Bitlist | notice |
| R14 | Reader, `tree.go:169` | `binaryRoot` calls `blockRoot` for a depth of 7 as well, for up to 128 chunks. | noticed in `Reader.Binary` | false: ByteVector, ByteList, Bitvector | notice |
| R15 | Reader, `tree.go:155` | The trees of `progressiveRoot` grow by 2 instead of 4. | noticed in `Reader.Progressive` | false: ProgressiveByteList, ProgressiveBitlist, Build and 3 more | notice |
| R16 | Reader, `tree.go:156` | `progressiveRoot` swaps the two children of the spine. | noticed in `Reader.Progressive` | false: ProgressiveByteList, ProgressiveBitlist, Build and 3 more | notice |
| R17 | Reader, `tree.go:149` | `progressiveRoot` has fuel for 31 calls, where 32 can be needed. | noticed in `Reader.Progressive` | false: ProgressiveByteList | pass |
| R18 | Reader, `tree.go:190` | `blockRoot` reads every chunk into the first node. | noticed in `Reader.Next` | false: ByteVector, ByteList, ProgressiveByteList and 7 more | notice |
| R19 | Reader, `hash_generic.go:24` | `hashPairs` leaves the nodes as they are. | noticed in `Hash.Pairs` | false: HashPairsGeneric, ByteVector, ByteList and 8 more | notice |
| R20 | Reader, `tree.go:190` | `blockRoot` stops reading at the 64th chunk instead of panicking. | survived | hold | notice |
| R21 | Reader, `tree.go:194` | `blockRoot` pads with a zeroed chunk for `zeroRoots[level]` past the end of the table instead of panicking. | noticed in `Reader.Block` | hold | notice |
| R22 | Reader, `tree.go:164` | `binaryRoot` of a reader returns a zeroed chunk for `zeroRoots[depth]` past the end of the table instead of panicking. | noticed in `Reader.Binary` | hold | notice |
| R23 | Reader, `tree.go:131` | `next` goes on for one part more than there are, where Go panics. | noticed in `Reader.Next` | false: ByteVector, ByteList, ProgressiveByteList and 5 more | notice |
| R24 | Reader, `tree.go:133` | `next` takes a whole chunk out of a part that has fewer than 40 bytes, so that Go reads past its end or panics. | noticed in `Reader.Next` | false: ByteVector, ByteList, ProgressiveByteList and 5 more | notice |
| V01 | Value, `value.go:139` | An integer may have one bit more than its type. | noticed in `Sequences.Basics` | false: Basics, BuildSound, BuildRootSound | notice |
| V02 | Value, `value.go:140` | An integer that overflows its type gives `ErrLimit`. | noticed in `Sequences.Basics` | false: Basics | notice |
| V03 | Value, `value.go:118` | `Bool` returns the value of the opposite boolean. | noticed in `Sequences.Basics` | false: Basics, Build, BuildSound and 2 more | notice |
| V04 | Value, `value.go:127` | `Uint8` returns a value of `KindBool`. | noticed in `Sequences.Basics` | false: Basics, Build | notice |
| V05 | Value, `value.go:130` | `Uint16` returns a value of `KindUint32`. | noticed in `Sequences.Basics` | false: Basics, Build, BuildSound and 2 more | notice |
| V06 | Value, `value.go:133` | `Uint32` returns a value of `KindUint16`. | noticed in `Sequences.Basics` | false: Basics, Build | notice |
| V07 | Value, `value.go:136` | `Uint64` returns a value of `KindUint32`. | noticed in `Sequences.Basics` | false: Basics, Build, BuildRoot | notice |
| V08 | Value, `value.go:162` | `Uint256` writes the most significant word first. | noticed in `Sequences.Basics` | false: Basics, Build, BuildSound and 2 more | notice |
| V09 | Value, `value.go:149` | `Uint128` does not check the highest word. | noticed in `Sequences.Basics` | false: Basics | notice |
| V10 | Value, `value.go:153` | `Uint128` returns a value of `KindUint256`. | noticed in `Sequences.Basics` | false: Basics, Build, BuildRoot | notice |
| V11 | Value, `value.go:253` | `totalLen` fails if the parts have exactly as many elements as the limit. | noticed in `Reader.Numbers` | false: ByteList | notice |
| V12 | Value, `value.go:253` | `totalLen` checks the sum after adding, when it can have overflowed. | noticed in `Reader.Numbers` | false: ProgressiveByteList | no program |
| V13 | Value, `value.go:254` | `totalLen` returns the count so far together with its error. | noticed in `Reader.Numbers` | hold | notice |
| V14 | Value, `value.go:266` | `checkBits` does not check the first bit past the length. | noticed in `Reader.Bits` | false: Bitvector, Bitlist, ProgressiveBitlist | notice |
| V15 | Value, `value.go:264` | `checkBits` gives `ErrLimit` for the wrong number of bytes. | noticed in `Reader.Bits` | false: Bitvector, Bitlist, ProgressiveBitlist | notice |
| V16 | Value, `value.go:172` | `ByteVector` does not check for a length of zero. | noticed in `Reader.Values` | false: ByteVector | notice |
| V17 | Value, `value.go:172` | `ByteVector` checks the number of bytes before the length of zero. | noticed in `Reader.Values` | false: ByteVector | notice |
| V18 | Value, `value.go:174` | `ByteVector` allows too many bytes. | noticed in `Reader.Values` | false: ByteVector | notice |
| V19 | Value, `value.go:179` | `ByteVector` mixes in the length. | noticed in `Reader.Values` | false: ByteVector, Build, BuildSound and 2 more | notice |
| V20 | Value, `value.go:190` | `ByteList` takes the depth from the number of bytes instead of the limit. | noticed in `Reader.Values` | false: ByteList, Build, BuildSound and 2 more | notice |
| V21 | Value, `value.go:190` | `ByteList` does not mix in the length. | noticed in `Reader.Values` | false: ByteList, Build, BuildSound and 2 more | notice |
| V22 | Value, `value.go:197` | The limit of a progressive list is `2^64 - 2` elements instead of `2^64 - 1`. | noticed in `Sequences.Lists` | false: ProgressiveByteList | notice |
| V23 | Value, `value.go:202` | `ProgressiveByteList` starts with a tree of 4 chunks instead of 1. | noticed in `Reader.Values` | false: ProgressiveByteList, Build, BuildSound and 2 more | notice |
| V24 | Value, `value.go:212` | `Bitvector` does not check for a length of zero. | noticed in `Reader.Values` | false: Bitvector | notice |
| V25 | Value, `value.go:228` | `Bitlist` fails at its limit. | noticed in `Reader.Values` | false: Bitlist | notice |
| V26 | Value, `value.go:228` | `Bitlist` checks the bits before the limit. | noticed in `Reader.Values` | false: Bitlist | notice |
| V27 | Value, `value.go:235` | `Bitlist` mixes in the limit instead of the length. | noticed in `Reader.Values` | false: Bitlist, Build, BuildSound and 2 more | notice |
| V28 | Value, `value.go:244` | `ProgressiveBitlist` mixes in the number of bytes instead of bits. | noticed in `Reader.Values` | false: ProgressiveBitlist, Build, BuildSound and 2 more | notice |
| V29 | Value, `value.go:282` | `Container` leaves out the last field. | noticed in `Composites.Containers` | false: ContainerOf, Build, BuildSound and 2 more | notice |
| V30 | Value, `value.go:278` | `Container` does not check for no fields. | noticed in `Composites.Containers` | false: ContainerErrors | notice |
| V31 | Value, `value.go:285` | `Container` takes the depth for one field more. | noticed in `Composites.Containers` | false: ContainerOf, Build, BuildSound and 2 more | notice |
| V32 | Value, `value.go:276` | `Container` gives `ErrNoValue` for every error of a field. | noticed in `Composites.Containers` | false: ContainerErrors | notice |
| V33 | Value, `value.go:309` | `NewProgressiveContainer` fills a byte from its most significant bit. | noticed in `Composites.ActiveFields` | false: NewProgressiveContainerLegal, ProgressiveContainerOf, Build and 3 more | notice |
| V34 | Value, `value.go:312` | `NewProgressiveContainer` takes every other character for a 0. | noticed in `Composites.ActiveFields` | false: NewProgressiveContainerPanics | notice |
| V35 | Value, `value.go:302` | `NewProgressiveContainer` panics for 320 entries. | noticed in `Composites.ActiveFields` | false: NewProgressiveContainerLegal | notice |
| V36 | Value, `value.go:302` | `NewProgressiveContainer` allows a 0 as the last entry. | noticed in `Composites.ActiveFields` | false: NewProgressiveContainerPanics | notice |
| V37 | Value, `value.go:335` | `ProgressiveContainer.Value` adds no chunk for an inactive position. | noticed in `Composites.Progressive` | false: ProgressiveContainerOf, Build, BuildSound and 2 more | notice |
| V38 | Value, `value.go:338` | `ProgressiveContainer.Value` stops instead of panicking if no field is left. | survived | hold | notice |
| V39 | Value, `value.go:326` | `ProgressiveContainer.Value` checks the number of fields before the zero type. | noticed in `Composites.Progressive` | false: ProgressiveContainerErrors | notice |
| V40 | Value, `value.go:342` | `ProgressiveContainer.Value` puts `active_fields` before the root. | noticed in `Composites.Progressive` | false: ProgressiveContainerOf, Build, BuildSound and 2 more | notice |
| V41 | Value, `value.go:332` | `ProgressiveContainer.Value` has a stack of 11 slots, where 12 can be needed. | noticed in `Composites.Progressive` | false: ProgressiveContainerOf | notice |
| V42 | Value, `value.go:347` | The largest selector is 255. The array of options grows with it. | noticed in `Composites.Selectors` | false: NewUnion, NewCompatibleUnion | notice |
| V43 | Value, `value.go:396` | `has` looks up the selectors 128 to 255, past the end of the array, where Go panics. The index expression needs a proof that `selector / 64` is below 2 (`has_index`), and 128 / 64 is not. | no model | - | - |
| V44 | Value, `value.go:396` | `has` finds a selector if a larger one of the same word is in the union. | noticed in `Composites.Selectors` | false: NewUnion, NewCompatibleUnion, UnionOf, CompatibleUnionOf | notice |
| V45 | Value, `value.go:362` | `NewUnion` panics for 128 options. | noticed in `Composites.Selectors` | false: NewUnion | notice |
| V46 | Value, `value.go:362` | `NewUnion` allows `None` as the only option. | noticed in `Composites.Selectors` | false: NewUnion | notice |
| V47 | Value, `value.go:370` | `NewUnion` keeps selector 0 as a type option besides `None`. | noticed in `Composites.Selectors` | false: NewUnion, UnionOf | notice |
| V48 | Value, `value.go:387` | `NewCompatibleUnion` allows selector 0. | noticed in `Composites.Selectors` | false: NewCompatibleUnion | notice |
| V49 | Value, `value.go:387` | `NewCompatibleUnion` allows a selector twice. | noticed in `Composites.Selectors` | false: NewCompatibleUnion | notice |
| V50 | Value, `value.go:382` | `NewCompatibleUnion` allows no selectors. | noticed in `Composites.Selectors` | false: NewCompatibleUnion | notice |
| V51 | Value, `value.go:403` | `Union.Value` checks the selector before the error of the value. | noticed in `Composites.Unions` | false: UnionErrors | notice |
| V52 | Value, `value.go:409` | `Union.Value` does not mix in the selector. | noticed in `Composites.Unions` | false: UnionOf, CompatibleUnionOf, Build and 3 more | notice |
| V53 | Value, `value.go:407` | `Union.Value` gives `ErrIllegalType` for the zero `Union`. | noticed in `Surface` | false: ZeroUnion | notice |
| V54 | Value, `value.go:415` | `Union.None` does not check that the union has `None`. | noticed in `Surface` | false: UnionOf, CompatibleUnionOf, BuildSound and 2 more | notice |
| V55 | Value, `list.go:27` | `NewVector` returns a list. | noticed in `Surface` | false: VectorOf, Build, BuildSound and 3 more | notice |
| V56 | Value, `tree.go:34` | `NewVector` has a stack of 63 slots. | noticed in `Surface` | false: SequenceNew | notice |
| V57 | Value, `tree.go:30` | `NewList` has a stack of 63 slots. | noticed in `Surface` | false: SequenceNew | notice |
| V58 | Value, `tree.go:31` | `NewProgressiveList` has a stack of 95 slots. | noticed in `Surface` | false: SequenceNew | notice |
| V59 | Value, `list.go:46` | `NewProgressiveList` has a binary tree. | noticed in `Sequences.Lists` | false: ProgressiveListOf, Build, BuildSound and 2 more | notice |
| V60 | Value, `list.go:83` | `Append` checks the kind of an element before its error. | noticed in `Sequences.Append` | false: SequenceErrors | notice |
| V61 | Value, `list.go:87` | `Append` checks for too many elements before the kind. | noticed in `Surface` | false: SequenceErrors | notice |
| V62 | Value, `list.go:90` | `Append` gives `ErrLimit` for too many elements of a vector. | noticed in `Sequences.Append` | false: VectorOf, SequenceErrors | notice |
| V63 | Value, `list.go:97` | `Append` flushes the chunk one element too early. | noticed in `Sequences.Append` | false: ListOf, VectorOf, ProgressiveListOf and 4 more | notice |
| V64 | Value, `list.go:97` | `Append` flushes the chunk only when all of its 40 bytes are used. | noticed in `Sequences.Append` | false: ListOf, VectorOf, ProgressiveListOf and 4 more | notice |
| V65 | Value, `list.go:99` | `Append` does not clear the chunk after it was flushed. | noticed in `Sequences.Append` | false: ListOf, VectorOf, ProgressiveListOf and 4 more | notice |
| V66 | Value, `list.go:96` | `Append` ignores an element instead of panicking if `used` is past the end of the chunk. | survived | hold | notice |
| V67 | Value, `list.go:77` | `Append` goes on after an error, and the next element replaces the error. | noticed in `Surface` | false: SequenceErrors | notice |
| V68 | Value, `list.go:111` | `Value` does not check for an unknown kind. | noticed in `Surface` | false: SequenceErrors, ZeroSequences | notice |
| V69 | Value, `list.go:111` | `Value` does not check for a vector of length zero. | noticed in `Sequences.Value` | false: VectorOf, SequenceErrors | notice |
| V70 | Value, `list.go:111` | `Value` returns the first error of `Append` before `ErrIllegalType`. | noticed in `Surface` | false: VectorOf, SequenceErrors, ZeroSequences | notice |
| V71 | Value, `list.go:115` | `Value` allows a vector with too few elements. | noticed in `Sequences.Value` | false: VectorOf, SequenceErrors, BuildSound, BuildRootSound | notice |
| V72 | Value, `list.go:126` | `Value` leaves out a last chunk that is not full. | noticed in `Sequences.Value` | false: ListOf, VectorOf, ProgressiveListOf and 4 more | notice |
| V73 | Value, `list.go:119` | `Value` takes the depth from the number of elements instead of the limit. | noticed in `Sequences.Value` | false: ListOf, Build, BuildSound and 2 more | notice |
| V74 | Value, `list.go:129` | `Value` mixes in the length of a vector. | noticed in `Sequences.Value` | false: VectorOf, Build, BuildSound and 2 more | notice |
| V75 | Value, `list.go:130` | `Value` does not mix in the length of a list. | noticed in `Sequences.Value` | false: ListOf, ProgressiveListOf, Build and 3 more | notice |
| V76 | Value, `signing.go:21` | The prefix of a signing hash is 0x80. | noticed in `Composites.Signing` | false: SigningHash, SigHash | notice |
| V77 | Value, `signing.go:38` | `SigningHash` puts the domain before the root. | noticed in `Composites.Signing` | false: SigningHash, SigHash | notice |
| V78 | Value, `signing.go:34` | `SigningHash` returns the root of a failed value with its error. | noticed in `Composites.Signing` | false: SigningHash, SigHash | notice |
| V79 | Value, `signing.go:47` | `SigHash` puts the domain type at the end of the domain. | noticed in `Composites.Signing` | false: SigHash | notice |
| V80 | Value, `value.go:367` | An option past the end of the array is dropped instead of panicking. | survived | hold | pass |
| V81 | Value, `list.go:36` | `NewList` takes an unknown kind for a composite one. | noticed in `Surface` | false: SequenceNew | notice |
| V82 | Value, `value.go:251` | `totalLen` leaves out the last part. | noticed in `Reader.Numbers` | false: ByteList, ProgressiveByteList, Build and 3 more | notice |
| V83 | Value, `value.go:367` | `NewUnion` sets the bit of the selector after each option. | noticed in `Composites.Selectors` | false: NewUnion, UnionOf | notice |
| V84 | Value, `list.go:87` | `Append` does not check the kind of an element. | noticed in `Surface` | false: SequenceErrors | notice |
| V85 | Value, `list.go:89` | `Append` does not check for too many elements. | noticed in `Sequences.Append` | false: ListOf, SequenceErrors, BuildSound, BuildRootSound | notice |
| V86 | Value, `value.go:406` | `Union.Value` does not check the selector. | noticed in `Surface` | false: UnionOf, CompatibleUnionOf, ZeroUnion | notice |
| V87 | Value, `value.go:328` | `ProgressiveContainer.Value` does not check the number of fields. | noticed in `Composites.Progressive` | false: ProgressiveContainerOf, ProgressiveContainerErrors | notice |
| V88 | Value, `value.go:228` | `Bitlist` does not check the limit. | noticed in `Reader.Values` | false: Bitlist, BuildSound, BuildRootSound | notice |
| V89 | Value, `value.go:253` | `totalLen` does not check the limit. | noticed in `Reader.Numbers` | false: ByteList, BuildSound, BuildRootSound | notice |
| V90 | Value, `value.go:309` | `NewProgressiveContainer` counts a 1 past the end of the chunk without setting a bit, instead of panicking. | noticed in `Composites.ActiveFields` | hold | pass |
| V91 | Value, `value.go:334` | `ProgressiveContainer.Value` takes a position past the end of the chunk for an inactive one instead of panicking. | noticed in `Composites.Progressive` | hold | notice |
| A01 | Avx2, `hash_amd64.s:70` | The operands of `VPANDN` are swapped. | noticed in `Avx2.Rows` | false: HashPairsAvx2, KeccakF1600x4, ByteVector | notice |
| A02 | Avx2, `hash_amd64.go:36` | A bit of the last round constant is missing. | noticed in `Avx2.Permutation` | false: HashPairsAvx2, KeccakF1600x4, ByteVector | notice |
| A03 | Avx2, `hash_amd64.s:52` | `PARITY` leaves out the last row. | noticed in `Avx2.Round` | false: KeccakF1600x4 | notice |
| A04 | Avx2, `hash_amd64.s:57` | `THETA` shifts right by 62 instead of 63. | noticed in `Avx2.Round` | false: HashPairsAvx2, KeccakF1600x4, ByteVector | notice |
| A05 | Avx2, `hash_amd64.s:71` | `CHI` leaves out the lane itself. | noticed in `Avx2.Rows` | false: HashPairsAvx2, KeccakF1600x4, ByteVector | notice |
| A06 | Avx2, `hash_amd64.s:85` | `ROW` does not add its last lane to the parity. | noticed in `Avx2.Rows` | false: HashPairsAvx2, KeccakF1600x4, ByteVector | notice |
| A07 | Avx2, `hash_amd64.s:96` | Lane 6 is rotated by 43 bits instead of 44. | noticed in `Avx2.Round` | false: HashPairsAvx2, KeccakF1600x4, ByteVector | notice |
| A08 | Avx2, `hash_amd64.s:97` | Lane 13 is used in the place of lane 12. | noticed in `Avx2.Round` | false: HashPairsAvx2, KeccakF1600x4, ByteVector | notice |
| A09 | Avx2, `hash_amd64.s:106` | The parity does not have the round constant. | noticed in `Avx2.Round` | false: HashPairsAvx2, KeccakF1600x4, ByteVector | notice |
| A10 | Avx2, `hash_amd64.s:142` | The permutation has 22 rounds. | noticed in `Avx2.Permutation` | false: HashPairsAvx2, KeccakF1600x4, ByteVector | notice |
| A11 | Avx2, `hash_amd64.go:55` | The AVX2 path swaps the two nodes of a pair. | noticed in `Avx2.Batch` | false: HashPairsAvx2, ByteVector | notice |
| A12 | Avx2, `hash_amd64.go:58` | The first padding byte of the AVX2 path is that of SHA3. | noticed in `Avx2.Batch` | false: HashPairsAvx2, ByteVector | notice |
| A13 | Avx2, `hash_amd64.go:50` | The states that a batch does not use are not zero. | survived | hold | pass |
| A14 | Avx2, `hash_amd64.go:64` | The AVX2 path drops a node for the slot right after the array instead of panicking. | noticed in `Avx2.Pairs` | hold | pass |
| A15 | Avx2, `hash_amd64.go:48` | The AVX2 path is taken on a processor without AVX2, where the program crashes. | noticed in `Avx2.Pairs` | false: HashPairsAvx2, ByteVector | notice |
| A16 | Avx2, `hash_amd64.go:67` | The slices move on by 4 pairs even if fewer are left, where Go panics. | noticed in `Avx2.Pairs` | false: HashPairsAvx2, ByteVector | notice |
| A17 | Avx2, `hash_amd64.go:48` | The loop of `hashPairs` has fuel for one check of its condition too few. | noticed in `Avx2.Pairs` | false: HashPairsAvx2, ByteVector | notice |
| A18 | Avx2, `hash_amd64.go:69` | The loop for the last pair writes to the first node. | noticed in `Avx2.Pairs` | false: HashPairsAvx2 | notice |
| A19 | Avx2, `hash_amd64.s:105` | The round constant goes to the first state only, as with `VMOVQ`. | noticed in `Avx2.Rows` | false: HashPairsAvx2, KeccakF1600x4, ByteVector | notice |
| A20 | Avx2, `hash_amd64.s:56` | `VPADDD` instead of `VPADDQ` loses the carry between the halves of a word. | noticed in `Avx2.Round` | false: HashPairsAvx2, KeccakF1600x4, ByteVector | notice |
| A21 | Avx2, `hash_amd64.s:49` | `VPOR` instead of `VPXOR` loses the bits that both operands have. | noticed in `Avx2.Rows` | false: HashPairsAvx2, KeccakF1600x4, ByteVector | notice |
| A22 | Avx2, `hash_amd64.s:58` | `VPAND` instead of `VPOR` joins the two parts of a rotated lane. | noticed in `Avx2.Round` | false: HashPairsAvx2, KeccakF1600x4, ByteVector | notice |
| A23 | Avx2, `hash_amd64.s:64` | `VPSRLQ` instead of `VPSLLQ` shifts to the right. | noticed in `Avx2.Round` | false: HashPairsAvx2, KeccakF1600x4, ByteVector | notice |
| A24 | Avx2, `hash_amd64.s:65` | `VPSRAQ` instead of `VPSRLQ` fills up with the sign bit. | noticed in `Avx2.Round` | false: HashPairsAvx2, KeccakF1600x4, ByteVector | notice |
| A25 | Avx2, `hash_amd64.s:64` | `LANE` rotates to the right. | noticed in `Avx2.Round` | false: HashPairsAvx2, KeccakF1600x4, ByteVector | notice |
| A26 | Avx2, `hash_amd64.s:152` | The second round of a pair uses the constant of the first one. | noticed in `Avx2.Permutation` | false: HashPairsAvx2, KeccakF1600x4, ByteVector | notice |
| A27 | Avx2, `hash_amd64.s:138` | The model of the kernel gives a result on a processor without AVX2, where the program crashes. | noticed in `Avx2.Pairs` | hold | pass |
| A28 | Avx2, `hash_amd64.go:56` | `src[2*i+1]` past the end of the slice is a zeroed node in the AVX2 path instead of a panic. | noticed in `Avx2.Batch` | hold | notice |
| C01 | Tree, `tree.go:221` | `mixIn` without its shortcut. The table holds the same hash that is computed without it. | noticed in `Hash.MixIn` | hold | pass |
| C02 | Avx2, `hash_amd64.go:48` | The AVX2 path starts at three pairs instead of two. Both paths compute the same. | survived | hold | pass |
| C03 | Basic, `value.go:55` | `size` looks at `KindComposite` first. The kinds are different numbers. | noticed in `Surface` | hold | pass |
| C04 | Value, `value.go:302` | `NewProgressiveContainer` without the check for more than 320 entries. The last entry is a 1, and setting its bit panics. | noticed in `Composites.ActiveFields` | hold | pass |
| C05 | Value, `value.go:387` | `NewCompatibleUnion` without the check for selectors above 127. Setting the bit of such a selector panics. | noticed in `Composites.Selectors` | hold | pass |

## Running it

`mutation/go/run.sh <go-ethereum>` runs the changes in Go for section 1. It writes nothing to that
checkout.

`scripts/mutation.sh` runs everything, the tests included, and prints a line for each mutant and the
totals. `scripts/mutation.sh T05 V21` runs some of them, and puts their rows in the place of the old ones
in `mutation/results.tsv`. `scripts/mutation.sh -m` prints the table of section 7 from that file. The
script needs Go, and makes the traces itself.

A run of all mutants with `-j 4` takes 48 minutes on a machine with 64 cores and other work. The four
workers together use about 3 GB of memory. Every row of `mutation/results.tsv` is from one such run, on
the repository as it is.
