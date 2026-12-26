# Review of the specification against the texts (spec-opus)

Checkout `aaa1b24`. The five EIPs are identical to ethereum/EIPs `ac34b0a5` on GitHub, and
`simple-serialize.md` is identical to consensus-specs `e762dd6e`, the commit that EIP-8526 links.

**Result.** I found no value for which the Lean specification and the texts give two different roots.
There are three sets of types where one side gives a root and the other says that the type is illegal.
Two of them are on the list of readings in `docs/HUMAN-REVIEW.md`. The first one, S1 below, is not.
No type of the reference corpus of the Go package is in one of the three sets, and the corpus includes
the transactions and receipts of EIP-8141.

## Findings

| id | severity | where | the difference | confirmed how |
|---|---|---|---|---|
| S1 | low, not on the list | `Spec/Ssz.lean:148`; `simple-serialize.md:154` and `:397`; `eip-7495.md:59` | **A `ProgressiveContainer` with 257 to 320 `active_fields`.** Input: `active_fields=[1]*257`, 257 fields of `uint8`, all 7. Lean: legal, root `ef1c75c4…75c5`. `simple-serialize.md`: "more than 256 entries are illegal". | `#eval` in Lean. The Go package returns the same root. The reference library remerkleable refuses the type. |
| S2 | low, on the list | `Spec/Ssz.lean:168-170`, `:184`; `simple-serialize.md:165`; `eip-8016.md:49` | **A `CompatibleUnion` with incompatible type options.** Input: `CompatibleUnion({1: uint64, 2: uint32})(selector=1, data=5)`. Lean: legal, root `5b3f1734…35f0`. The texts: the type is illegal, so there is no root. | `#eval` in Lean. The Go package returns the same root. remerkleable refuses the type. |
| S3 | low, on the list | `Spec/Ssz.lean:183`; `simple-serialize.md:263` | **A `Union` with 129 to 256 type options.** Input: a `Union` of 129 times `uint8`, selector 0, value 5. Lean: illegal, no root. The text says "Should not use selectors above 127" and does not list such a type as illegal. Read by the letter, the root is `a58d71c4…707b`. | `#eval` in Lean. The Go package panics in `NewUnion(129, false)`. remerkleable refuses the type. |

**S1.** The texts contradict each other. EIP-7495 has the bound `8 * BYTES_PER_CHUNK`, which is 320
with the 40 bytes of EIP-8526. The SSZ specification has 256 in two places. EIP-8526 does not mention
the bound. I think 320 is what is meant: EIP-7495 gives "1 chunk" as the reason for the bound. But it
is a choice, so it belongs on the list. No published vector decides it: the test cases of EIP-8526
have 3 entries, and the reference corpus has at most 256. remerkleable does not decide it either: it has
only 32-byte chunks, for which both bounds are 256.

**S2.** The list puts this under "Readings that the texts leave open". The texts do not leave it open.
The rule could not be stated in full either, because `SszType` has no field names and the
compatibility of containers depends on them. The comment of `hashTreeRoot` ("It is `none` if the type
is illegal", `Ssz.lean:307`) is not true for these types.

## The readings of HUMAN-REVIEW section 1

| Reading | Do the texts allow it? | Would another reading change a root? |
|---|---|---|
| A sequence longer than its type allows is not a value | They require it: "limited to `N` values", "limited to `N` bits", "with `N` values". Lean also refuses a vector that is too short. | No. `merkleize` alone would add roots, for example `f126b02e…` for `List[uint64, 6]` with 7 elements, where Lean has none. |
| A type is legal only if the types inside it are | Yes. No text says so in general. The rule of EIP-8526 on mixed hash functions names only the direct parts of a type, and needs this reading to reach deeper ones. | No. Otherwise `List[Vector[uint8, 0], 4]([])` would have the root `5aa47a6c…`. |
| Compatibility of type options is not checked | No, see S2. | No. Checking it would remove the roots of illegal types. |
| A `Union` has at most 128 options | It is stricter than the letter, see S3. The reference library has the same bound. | No. The other reading adds roots for types with 129 to 256 options. |
| The length is 32 little-endian bytes, padded to 40 | They require it: `"uint256"` and the padding of `hash(a, b)`. | No. An integer of 40 bytes, as in the tables of EIP-8526, has the same bytes for every length below `2^256`. From there on `mixInLength` wraps, and the texts define nothing. |

Two more places where the texts differ or leave something out:

- **Fields of a progressive container.** `simple-serialize.md:420` merkleizes only the roots of the
  fields. `eip-7495.md:88` puts a zeroed chunk at each inactive position. This changes roots:
  `Square(side=1, color=2)` is `cdc2e519…` with EIP-7495, and `5c37fffd…` with the other formula. Lean
  follows EIP-7495, and the vector of EIP-8526 confirms it.
- **A basic value on its own.** `hashTreeRoot` gives `hash_tree_root(value, hash=Hasher.shake256_320)`,
  40 bytes. Without the argument, EIP-8526 gives 32 bytes. The comments of `Spec/Ssz.lean` say which
  one is meant.

## Checked without a finding

I wrote a second `hash_tree_root` in Python from the texts alone. It gives every expected root of
EIP-8526 and both signing hashes of EIP-6493. With SHA-256 and 32-byte chunks it equals remerkleable on
11,617 cases. "Compared" below means the Lean specification against this program, with no difference.
"Proved" means a theorem in `lean/scratch/`, for all inputs, with the usual axioms only.

| Item | What was checked |
|---|---|
| SHAKE256/320 | Compared with OpenSSL: messages of 0 to 419 bytes and six longer ones, several output lengths. EthLib's 13 files are identical to upstream `5ddd0480` (`check-upstream.sh`). |
| `hash(a, b)`, padding | Compared for every pair of lengths of 0 to 40 bytes. |
| `next_pow_of_two` | Proved. The seven examples of the text hold. |
| `merkleize` | Proved equal to the text: pad, then hash level by level, or an error if the limit is too small. This includes empty input and limits of 0 and 1. Also compared for 0 to 40 chunks with 50 limits each. |
| `merkleize_progressive` | Proved equal to the recursion of EIP-7916, which fixes orientation, sizes 1, 4, 16, … and the empty tree. Also compared for 0 to 399 and 1364 to 1366 chunks, so at the boundaries 1, 5, 21, 85, 341 and 1365. |
| `pack` | Proved: the grouping and the little-endian bytes. Compared for every basic type from 0 elements to 3 chunks and 1 element, including `uint128` (2 per chunk) and `uint256` (1 per chunk). |
| `pack_bits` | Proved: bit `i` of a byte is `bits[i]`, least significant first. Compared for 0 to 999 bits. No delimiter. |
| `chunk_count` | Both definitions unfold to the formulas of EIP-8526. Vectors of composite objects and containers use no limit, which gives the same tree. |
| `hash_tree_root`, every line | Compared on 321,549 pairs of a type and a value: boundary cases, random types up to four levels deep, and values that are not of the type (wrong length, range, kind or selector). |
| Large limits | Compared for 272 limits up to `2^256 + 1`, with an evaluator that is proved equal to `hashTreeRoot`. |
| Overlapping patterns of `merkleRoot` | Proved for vectors, lists and progressive lists: basic elements take the packing line, all others take the line for composite objects. |
| `mix_in_length`, `mix_in_selector`, `mix_in_active_fields` | Compared for lengths up to `2^256 - 1`, all 256 selectors, and 0 to 329 active fields (an error above 320). |
| Placement of fields | Proved: the `n`-th field is at the `n`-th `1`, and every `0` is a zeroed chunk. Compared for 1 to 321 entries. |
| `Union`, `CompatibleUnion` | Compared for up to 128 options with and without `None`, and for `None` or a value where the option does not allow it. |
| Illegal types | Proved: what `legal` accepts, as a list of rules for each kind of type. The rules are those of the texts except S1, S2 and S3. Also compared on 126,663 types, illegal ones nested in every position. `List[T, 0]` and `Bitlist[0]` are legal, as in the texts. |
| `compute_signing_hash`, `compute_ssz_sig_hash` | Both vectors of EIP-6493 hold, and 600 random cases. No file under `lean/tests/` has these two vectors. |
| Vectors of EIP-8526 | The test file has all 19 SHAKE256/320 roots. It lacks 22 rows of the tables, all chunks or inner nodes. They hold too. |
| Reference corpus | All 850 cases of `ssz2/testdata/corpus` hold on the Lean specification. `docs/CONFORMANCE.md`, which HUMAN-REVIEW cites for this, is not in this checkout. |
| Summaries | Replacing a nested value by its root in a `Bytes40` keeps the root: 4,000 pairs. |
| Quotations in the comments | All are word for word, except "only as the first option" (`Ssz.lean:163`). The text has "only legal as the first option". The meaning is the same. |

To see whether these cases would notice a mistake, I put 18 plausible misreadings into the Python
program, one at a time, such as swapped children, bits in the other order, or values that cross chunks.
Each one gave at least 175 differences.

## Limits of this review

- SHAKE256 is compared on samples, not proved. EthLib's proof against FIPS 202 is not part of this
  repository, and I did not build it.
- `SszType` cannot express a type with another hash function. So the two illegal types that EIP-8526
  lists, and its 32-byte root of `uint64(1)`, cannot be evaluated.
- `computeSigningHash` and `computeSszSigHash` do not check that they get 40, 40 and 4 bytes. The
  statements in `Claims.lean` only pass those lengths.

## Files

In `lean/scratch/` of `/root/frames/fv-ssz2-wt/rev-spec-opus`, not committed:

- `Readings.lean`: the inputs of S1 to S3 and of the readings.
- `SpecLaws.lean`, `SpecLegal.lean`: the proofs.
- `MissingVectors.lean`: the vectors that the test file lacks.
- `SpecEval.lean`, `spec-diff/`: the comparison. Run `build.sh` first, then for example `diff.py 6000`.
