import EthLib.Cryptography.Hash.Keccak.Shake

/-!
# `Spec.Hash`: the hash function `Hasher.shake256_320` of EIP-8526

EIP-8526, "Hash functions": SHAKE256/320 is "the SHAKE256 function of FIPS 202 with an output of 40
bytes, `hashlib.shake_256(data).digest(40)` in Python", and its `BYTES_PER_CHUNK` is 40.

SHAKE256 itself is not defined here. It is `EthLib.Cryptography.Hash.Keccak.shake256`, taken
unchanged from ethereum/EthLib (see `ethlibspec/UPSTREAM.md`), which EthLib proves equal to a
bit-level model of FIPS 202 and tests against the NIST CAVP vectors.
-/

namespace FvSsz2.Spec

/-- A byte string. Chunks, nodes and roots are byte strings of `bytesPerChunk` bytes. -/
abbrev Bytes := List UInt8

/-- `BYTES_PER_CHUNK` of `Hasher.shake256_320` (EIP-8526, "Hash functions"). -/
def bytesPerChunk : Nat := 40

/-- `Hasher.shake256_320(data)`: SHAKE256 of FIPS 202 with an output of 40 bytes. -/
def shake256_320 (data : Bytes) : Bytes :=
  (EthLib.Cryptography.Hash.Keccak.shake256 ⟨data.toArray⟩ bytesPerChunk).data.toList

/-- `b`, right-padded with zero bytes to `n` bytes. A string of `n` bytes or more is unchanged. -/
def padRight (n : Nat) (b : Bytes) : Bytes :=
  b ++ List.replicate (n - b.length) 0

/-- `hash(a, b)` of EIP-8526, "Merkleization": "Given `a` and `b` of at most `BYTES_PER_CHUNK`
bytes each, right-pad each with zeroes to `BYTES_PER_CHUNK` bytes and return `H(a + b)`." -/
def hash (a b : Bytes) : Bytes :=
  shake256_320 (padRight bytesPerChunk a ++ padRight bytesPerChunk b)

/-- A zeroed chunk. -/
def zeroChunk : Bytes :=
  List.replicate bytesPerChunk 0

end FvSsz2.Spec
