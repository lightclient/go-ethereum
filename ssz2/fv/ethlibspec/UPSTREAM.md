# EthLib SHAKE256 and Merkle tree specification, Lean v4.34.1 build

This directory holds the SHAKE256 specification and the hash-generic Merkle tree definitions of
[ethereum/EthLib](https://github.com/ethereum/EthLib), and the modules they import, **byte-for-byte
identical** to upstream commit `5ddd0480f31d8ddd6d9caf9eb05446004152f3ed`. It follows the layout of the `ethlibspec` package that
[fv-modexp](https://github.com/Giulio2002/fv-modexp) uses for the MODEXP specification.

Upstream EthLib builds with Lean `v4.36.0` and Mathlib. These 13 modules import nothing outside the
Lean toolchain and build unchanged on Lean `v4.34.1`, the version of Janus.

Only `lakefile.toml`, `lean-toolchain`, `UPSTREAM.md` and `scripts/check-upstream.sh` are new.
`scripts/check-upstream.sh <ethlib-checkout>` compares every `EthLib/**/*.lean` file here with that
checkout at the commit above.

## Definitions: part of the specification

`lean/FvSsz2/Spec` uses `shake256`, `subtreeRoot`, `padded`, `depthFor`, `zeroRoot` and
`progressiveRoot` of these modules.

| Module | What it defines |
|---|---|
| `EthLib.Base.Bytes` | byte strings of a fixed length |
| `EthLib.Base.Nat` | `Nat.ceilDiv`, the quotient rounded up |
| `EthLib.Cryptography.Hash.Keccak.State` | the state of Keccak-f[1600] by lane and by bit |
| `EthLib.Cryptography.Hash.Keccak` | the permutation `keccakF` of FIPS 202, Keccak-256 and Keccak-512 |
| `EthLib.Cryptography.Hash.Keccak.Shake` | `shake256` of FIPS 202 §6.2 |
| `EthLib.Cryptography.Merkle.Tree` | perfect binary Merkle trees over any hash, in any monad |
| `EthLib.Serialization.Ssz.Merkle.Chunk` | the width of a node of EthLib's own SSZ, 32 bytes; not used here |
| `EthLib.Serialization.Ssz.Merkle.Merkleize` | `subtreeRoot`, `zeroRoot`, `depthFor`, `padded`, `progressiveRoot` |

## Lemmas: used by proofs only

No statement of `lean/FvSsz2/Claims.lean` uses a definition of these modules.

| Module | What it proves |
|---|---|
| `EthLib.Cryptography.Proofs.Merkle.Completeness` | climbing from a leaf reaches the root; moving a tree between hashes and monads |
| `EthLib.Cryptography.Proofs.Merkle.Position` | the index arithmetic of parents, siblings and children |
| `EthLib.Serialization.Proofs.Ssz.Merkle.Merkleize` | padding depth, congruence, and roots past the data |
| `EthLib.Serialization.Proofs.Ssz.Flat.Fold` | a tree built from its leaves upward |
| `EthLib.Serialization.Proofs.Ssz.Flat.Walk` | `merkleizeFlat`, a bounded tree without its padding, equal to `subtreeRoot` |
