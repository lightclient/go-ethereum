# Reviews

Six reviews of the three things that Lean cannot check: the specification against the texts, the
models against the Go source, and the statements. Each was done twice, by two different language
models, on commit `aaa1b24`. The reports are as the reviewers wrote them. They refer to scratch
files of the reviewers, most of which are not in this repository.

| Report | Question | Findings |
|---|---|---|
| `spec-opus.md`, `spec-astra.md` | Is there a type and a value for which the specification gives another root, or another legality, than the texts? | No other root. Three differences in which types are legal |
| `model-opus.md`, `model-astra.md` | Is there an input for which a Go function and its model differ? | None that an exported function reaches. Six for internal functions |
| `claims-opus.md`, `claims-astra.md` | What could be wrong in the package while every statement still holds? | 10 and 16 gaps: `Root()`, `Err()`, `FromRoot`, the order of errors, the kinds, zero values, and what a model cannot say |

What became of the findings:

| Finding | Now |
|---|---|
| `Value.Root()`, `Value.Err()`, `FromRoot`, `firstError`, the kinds, the zero `Union`, zero lists, the kind and stack size of a new list: no statement fixed them | `Claims.lean`, "What leaves the package": ten statements, proved in `Proofs/Surface.lean`. The changed models of both reviews no longer pass |
| "A value that is not of its type gets an error" promised more than `BuildSound` says | The comment of `BuildSound` and `docs/HUMAN-REVIEW.md` say what it does not cover |
| `Value()` could change its receiver, and `Container` its arguments, with every statement true | `go/props`: Go tests that fail for both changes. Not a proof: `docs/MODELS.md`, "What a model cannot say" |
| Differences between a model and its Go function for inputs that no caller passes | `docs/MODELS.md`, items 2 and 7 to 11 |
| The specification accepts a `CompatibleUnion` with incompatible options, 257 to 320 `active_fields`, and refuses a `Union` of more than 128 options | Stated in `Spec/Ssz.lean` and in `docs/HUMAN-REVIEW.md`, with the places where the texts disagree with each other |
| The test file lacked 22 rows of the tables of EIP-8526 and the vectors of EIP-6493 | `lean/tests/Eip8526Rows.lean` |
| Line numbers in comments off by one or two | Corrected |

What the reviewers wrote that is in the repository now:

- `lean/FvSsz2/Proofs/Spec/`: `merkleize` and `merkleize_progressive` as the texts say them, the
  rules of `SszType.legal`, and an evaluator without padding that is proved equal to the
  specification (spec-opus).
- `tools/specdiff/`, `scripts/spec-diff.sh`: a second transcription of the texts in Python, and
  the comparison with the Lean specification (spec-opus).
- `go/trace/`, `lean/tests/Trace.lean`, `scripts/trace.sh`: traces of every Go function replayed on
  the models (model-opus). `scripts/x4/`: the AVX2 source and machine code against the model
  (model-opus).
- `lean/FvSsz2/Proofs/Determined.lean`, `lean/tests/Instances.lean`, `lean/tests/Closure.lean`
  (claims-opus).
