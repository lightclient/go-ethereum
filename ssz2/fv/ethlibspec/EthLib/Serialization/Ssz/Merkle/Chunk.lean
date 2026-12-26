module

/-! The width of a tree node. -/

@[expose] public section

namespace EthLib.Serialization.Ssz

/--
Width of a tree node in bytes.

It is `BYTES_PER_CHUNK = 32` of [`chunks.py`][chunks] in the SSZ specification.

That is the width of the hash output.

[chunks]: https://github.com/ethereum/ssz-specs/blob/ce349963b90f029d510a28279b5042ed199c3bc6/src/ssz/chunks.py#L10
-/
abbrev bytesPerChunk : Nat :=
  32

/-- Width of a tree node in bits, `BITS_PER_CHUNK = BYTES_PER_CHUNK * 8` of [`chunks.py`][chunks].

[chunks]: https://github.com/ethereum/ssz-specs/blob/ce349963b90f029d510a28279b5042ed199c3bc6/src/ssz/chunks.py#L14 -/
abbrev bitsPerChunk : Nat :=
  8 * bytesPerChunk

end EthLib.Serialization.Ssz
