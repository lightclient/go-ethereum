# fv-ssz2

A Lean 4 verification of `ssz2`, the SSZ SHAKE256/320 Merkleization package in the directory
above ([EIP-8526](texts/eip-8526.md)).

It is about the Go code as it is committed here. `scripts/go-source.sh` stops every check unless
`ssz2` without this directory is tree `297e2fc1e82694f93726b616b847d67de146a726`, `crypto/keccak`
is tree `8ee9b353fedd7d4e0f6c9b5e2a1b8b9428519d48`, and the copy of the two packages that the
verified binary is built from (`go/harness/geth`) has their files. The documents name the code
by the commit that the package was written in, `5a467b0c0` of the branch `hegota-devnet-2`, which
has these two trees.

The method is that of Giulio Rebuffo's [fv-modexp](https://github.com/Giulio2002/fv-modexp) and
[Janus](https://github.com/Giulio2002/Janus): a specification anchored in
[EthLib](https://github.com/ethereum/EthLib), Lean models of the Go functions, proofs that the
models meet the specification, and proofs about the compiled machine code where that is in reach.

Everything here was written and reviewed by language models. No person has read it yet.
`docs/HUMAN-REVIEW.md` says what a person has to read for the result to mean something.

## What is proved

**In Lean** (`lean/`), about models of the Go functions:

```lean
theorem FvSsz2.Proofs.verified : FvSsz2.Claims.Verified
```

`Claims.Verified` is 46 statements (`lean/FvSsz2/Claims.lean`), each for `hashPairs` of
`hash_generic.go` and for `hashPairs` of `hash_amd64.go` with and without AVX2. Among them:

- **The package computes `hash_tree_root`.** For every legal SSZ type whose lengths and limits fit
  `uint64` and every value of the type, hashing the value with the exported functions gives the
  `hash_tree_root` of the specification under SHAKE256/320, without a panic and without an error
  (`Build`, `BuildRoot`). A root that comes back without an error is that of the specification
  (`BuildSound`).
- **Every exported function**, for every argument: its root, its error and which error comes
  first, and that it does not panic. The three constructors that panic for an illegal type do so
  for exactly those.
- **The streaming trees.** A list of any length is hashed with 64 node slots, a progressive list
  with 96. The comment in `tree.go` is exact: with 64 slots, chunk 10,262,108,525,909 is the
  first that does not fit (`Proofs.Trees.frontier`).
- **The AVX2 kernel**, as transcribed from the assembly, is four Keccak-f[1600] permutations.
- `signing_hash` of EIP-6493.

The proofs use the axioms `propext`, `Classical.choice` and `Quot.sound` only: no `sorry`, no
`native_decide`, no `bv_decide`.

**About the machine code** (`machine/`, with Janus), for a linux/amd64 binary built from the
pinned source with Go 1.26.10:

```lean
theorem FvSsz2Machine.Kernel.permutes (a rc : BitVec 64) :
    Ensures0 Extracted.program Extracted.entry [a, rc] 0 (PermutesPre a rc) (PermutesPost a)
```

The 2,760 bytes of `ssz2.keccakF1600x4`, the only hand-written assembly of the package, apply
the Keccak-f[1600] of the specification to each of the four states, return, and write nothing
but the state and their own frame, for every call that passes the round constants and meets the
conditions of `docs/MACHINE.md`. `janus verify` accepted this theorem, eleven more (the kernel
against its transcription, three small Go functions, and a witness for each that its hypotheses
can be met).

## What is not proved

```mermaid
flowchart LR
  T[EIP texts] -- "read, tested" --> S[Lean specification]
  S -- "proved" --> M[Lean models of the Go functions]
  M -- "read, tested" --> G[Go source]
  G -- "compiler, trusted" --> B[machine code]
  S -- "proved, kernel only" --> B
```

- **That the models are the Go code.** They are transcriptions by hand. Two reviews compared
  them line by line, and 391,882 recorded calls of the Go functions, internal ones included, give
  what the models give, panics included (`docs/CONFORMANCE.md`). That is evidence, not proof.
  Only the kernel is tied to its machine code by a theorem.
- **That the specification is the EIPs.** It quotes the texts sentence by sentence, passes every
  vector of EIP-8526 and EIP-6493, agrees with a second transcription of the texts on about
  200,000 cases, and with the reference corpus of the Go package on 46,872.
- **`keccak.F1600`**, the scalar Keccak-f[1600] of `crypto/keccak` (assembly on amd64), is assumed
  to be the permutation. `hash` and `shake256` call it.
- **Janus's model of AVX2 instructions**, which is checked against hardware only.
- What a model of this kind cannot say: writes to arguments, concurrency, timing, allocation.

`docs/HUMAN-REVIEW.md` has the full list, `docs/COVERAGE.md` a row for every function of the
package.

## What was found

- **No fault in `ssz2`.** No statement had a counterexample, and no test found a difference
  between the texts, the specification, the models and the Go package.
- **The texts disagree with each other** in three places (`docs/HUMAN-REVIEW.md`, section 1). One
  changes which types are legal: a `ProgressiveContainer` may have 256 `active_fields` by the SSZ
  specification and `8 * BYTES_PER_CHUNK` by EIP-7495, which is 320 with the 40-byte chunks of
  EIP-8526. The package and this specification take 320.
- **The first version of the statements said less than it seemed to.** Two reviews changed the
  models (a `Root()` that returns zero, an `Err()` that never reports, a `FromRoot` that drops
  its root) and proved every statement again. Ten statements were added
  (`docs/reviews/README.md`).
- **How much a wrong model is noticed** (`docs/MUTATION.md`). Of 231 single faults put into the
  models, a statement is false for 200, the tests against the Go code notice 23 more, and 7 pass
  both. Those 7 make no difference to what an exported function returns. The experiment found
  five places where a model would have hidden a fault of the Go code, had there been one. Four
  models are stricter now, and one is listed (`shake256`, `docs/MODELS.md`).

## Layout

| Path | What |
|---|---|
| `texts/` | the EIPs and the SSZ specification, unchanged |
| `ethlibspec/` | SHAKE256 and Merkle trees of EthLib, unchanged (`UPSTREAM.md`) |
| `lean/FvSsz2/Spec/` | the specification: `hash`, `merkleize`, `hash_tree_root`, legal types (440 lines) |
| `lean/FvSsz2/Model/` | a model of every Go function, panics explicit (1,430 lines; `docs/MODELS.md`) |
| `lean/FvSsz2/Claims.lean`, `Driver.lean` | the statements, and how a user hashes a value of a type |
| `lean/FvSsz2/Proofs/` | the proofs (8,800 lines); `All.lean` has `verified` |
| `lean/tests/`, `go/`, `tools/specdiff/` | tests of the two links that are not proved |
| `machine/`, `go/harness/` | the Janus package and the binary it is about (`docs/MACHINE.md`) |
| `mutation/` | faults put into the models, and who notices (`docs/MUTATION.md`) |
| `docs/` | `HUMAN-REVIEW`, `COVERAGE`, `MODELS`, `CONFORMANCE`, `MACHINE`, `MUTATION`, the reviews |

## Checking it

```sh
export ETHLIB=<checkout of ethereum/EthLib>
scripts/check.sh           # everything, about 10 minutes (25 the first time, when Janus builds its framework)
scripts/check.sh --quick   # the build, the axioms and the fast tests, about 2 minutes
```

It needs Lean 4.34.1 (`elan`), Go, Python 3, a checkout of
[EthLib](https://github.com/ethereum/EthLib) that has commit `5ddd0480` (`ETHLIB`), and for the
machine code Janus v0.4.0 (`janus` on the `PATH`, or `JANUS`). The full and the extended corpus
are not in the repository: with `CORPORA` set to a directory that has them, the conformance step
runs them as well. The steps, each of which can be run alone:

| Step | Script |
|---|---|
| build every proof; no `sorry`, no extra axiom; replay with `leanchecker` | `lake build` in `lean/`, `scripts/lint.sh`, `scripts/axioms.sh` |
| the specification against the texts | `scripts/spec-diff.sh`, `lean/tests/Eip8526*.lean` |
| the reference corpus, SHAKE256 vectors, Go against the models | `scripts/conformance.sh`, `scripts/trace.sh`, `scripts/go-props.sh` |
| the machine code | `scripts/verify-machine.sh`, `scripts/x4-symbolic.sh` |
| the mutants | `scripts/mutation.sh` (about an hour, not part of `check.sh`) |
