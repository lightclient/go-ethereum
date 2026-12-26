# Tests

Nothing here is a proof. These tests check the two things that the proofs take as given: that the
specification says what the texts say, and that the models do what the Go functions do.

`scripts/check.sh` runs all of them. The numbers below are those of its last run, with Lean
4.34.1 and Go 1.25.0, on the source of go-ethereum commit
`5a467b0c044e568d6edac758db1d6c5ecafbc9c8`.

| Test | Compares | Cases | Differences |
|---|---|---:|---:|
| EIP vectors | the specification with EIP-8526 and EIP-6493 | 19 roots, 24 rows, 2 hashes | 0 |
| Reference corpus | the specification and the models with the corpus | 46,872 | 0 |
| SHAKE256 | the specification with NIST CAVP and Python `hashlib` | 5,715 | 0 |
| Second transcription | the specification with a Python transcription of the texts | 74,486 values and non-values, 126,663 types | 0 |
| Go differential | the Go functions with the models | 2,700 traces | 0 |
| Go traces | the Go functions with the models | 389,182 lines | 0 |
| Go properties | the Go functions with their documentation | 4 tests | 0 |
| AVX2 kernel | the assembly source and the machine code with the model | 475 instructions | 0 |

## The specification against the texts

**EIP vectors.** `lean/tests/Eip8526Vectors.lean` has the 19 roots of the "Test Cases" of
EIP-8526. `lean/tests/Eip8526Rows.lean` has the other rows of its tables, which are chunks and
inner nodes, and the two test cases of EIP-6493.

**Reference corpus** (`lean/tests/Corpus.lean`, `scripts/conformance.sh`). The corpus was made
for the Go package by a Python transcription of the texts (`generate.py` in
`ssz2/testdata/corpus/` of go-ethereum). Every case is a type, a value and the expected root.
There are three sets: the 850 cases that are in go-ethereum, the 3,970 that they were chosen
from, and an extended set of 42,052. The last two are not in this repository. For every case the
test compares the expected root with four results:

- `Spec.hashTreeRoot`, for 44,425 cases. `Spec.hashTreeRoot` computes every leaf of a tree,
  padding included, so a list with a limit of `2^64` cannot be evaluated. The other 2,447 cases
  have such a limit.
- `Proofs.SpecFast.fastHashTreeRoot`, for all cases. It does not compute the padding, and
  `fastHashTreeRoot_eq` proves it equal to `Spec.hashTreeRoot`.
- `build Model.hashPairs`, the models with `hashPairs` of `hash_generic.go`, for all cases.
- `build (Model.hashPairsAvx2 true)`, the models with the AVX2 kernel, for all cases.

**SHAKE256** (`lean/tests/Shake.lean`). EthLib's `shake256` against the NIST CAVP files: 273
short messages, 100 long messages, and 1,246 outputs of 2 to 250 bytes. `Spec.shake256_320`
against `hashlib.shake_256(data).digest(40)` for 4,096 messages of 0 to 300 bytes, every length
included.

**A second transcription** (`tools/specdiff`, `lean/tests/SpecEval.lean`,
`scripts/spec-diff.sh`). A reviewer of the specification wrote `hash_tree_root` again in Python,
from the texts alone (`ref.py`), and compared it with the Lean specification. One run compares:

- the transcription itself with every expected value of EIP-8526 and EIP-6493, read from
  `texts/`;
- 11,715 values of types at the edges of every rule and of random types, and 62,771 things that
  are not values of those types (a wrong length, range, kind or selector), where both sides have
  to refuse;
- `SszType.legal` on 126,663 types, illegal ones nested in every position;
- limits up to `2^256 + 1`, through `fastHashTreeRoot`; the helper functions one by one; every
  number of `active_fields` from 1 to 321;
- that the cases would notice a wrong specification: 18 misreadings of a text, such as swapped
  children, bits in the other order or values that cross chunks, each change at least 175 of
  the results.

With `REMERKLEABLE` set to a checkout of remerkleable 0.1.33, the transcription is also compared
with that library on 8,617 cases, in the SHA-256 profile, which is all that the library has.

The same script checks that each of the 48 quotations in the comments of the specification is in
one of the texts, word for word.

## The models against the Go functions

**Go differential** (`go/difftest`, `lean/tests/Difftest.lean`, `scripts/conformance.sh`). A
driver in the Go package calls its functions, internal ones included, on inputs from fixed seeds,
and writes the results. Lean replays every call on the models. A panic of Go has to be a `none`
of the model, and the other way round. 790 traces are from a `purego` build and 1,910 from an
amd64 build with and without AVX2.

**Go traces** (`go/trace`, `lean/tests/Trace.lean`, `scripts/trace.sh`). A second, larger
harness, written by a reviewer of the models independently of the first: 65 functions, with the
state of a tree, a reader or a list after every step. One seed gives 196,091 lines on amd64 and
193,091 with `purego`, about 17,800 of them panics. The reviewer reports that it covers 99.4% of
the statements of the package, and that it noticed each of 41 single changes to the Go code.
`scripts/trace.sh 1 2 3` runs more seeds.

**Go properties** (`go/props`, `scripts/go-props.sh`). What a model cannot express
(`docs/MODELS.md`): arguments and package variables are not written, a second call returns what
the first did, `Value()` leaves a list as it is, the seven errors differ under `errors.Is`, and
the zero value of every type has an error. The tests fail if `Value()` adds its last chunk to the
list itself, or if `Container` writes to its `fields`. The tests of go-ethereum notice the first
change and not the second.

**AVX2 kernel** (`scripts/x4-symbolic.sh`). `scripts/x4/source_vs_model.py` compares the macro
calls of `hash_amd64.s` and the 24 round constants with the definitions of
`lean/FvSsz2/Model/Avx2.lean`, as texts. `scripts/x4/machine_vs_model.py` runs the 475
instructions of the compiled `keccakF1600x4` on symbolic lanes, in the operand order of the
disassembly, and compares the state, the frame and the five parities with the terms of the model
after each of the 12 iterations. Both are Python programs that nobody has verified.
`docs/MACHINE.md` has the proof.

## What the tests found

No difference between the texts, the specification, the models and the Go package.
