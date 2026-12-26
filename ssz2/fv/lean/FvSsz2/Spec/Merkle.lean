import EthLib.Serialization.Ssz.Merkle.Merkleize
import FvSsz2.Spec.Hash

/-!
# `Spec.Merkle`: `merkleize`, `merkleize_progressive` and the mix-ins

The trees are those of ethereum/EthLib, which are generic in the node type and in the hash
(`ethlibspec/EthLib/Serialization/Ssz/Merkle/Merkleize.lean`):

* `subtreeRoot combine depth leaves` is the root of the perfect binary tree of the given depth,
  whose leaf `i` is `leaves i` and whose parent nodes are `combine left right`;
* `depthFor n` is the least `d` with `n ≤ 2 ^ d`, the depth of a tree of `next_pow_of_two(n)` leaves;
* `padded zero chunks` reads leaf `i` from the chunks, and `zero` past their end;
* `progressiveRoot combine zero chunks` is the progressive tree of EIP-7916.

They are instantiated here with nodes of 40 bytes and `hash` of EIP-8526.
-/

namespace FvSsz2.Spec

open EthLib.Serialization.Ssz (subtreeRoot depthFor padded progressiveRoot)

/-- `merkleize(chunks, limit=None)` of the SSZ specification, as extended by EIP-8526:

* "if no limit: pad the `chunks` with zeroed chunks to `next_pow_of_two(len(chunks))`";
* "if `limit >= len(chunks)`, pad the `chunks` with zeroed chunks to `next_pow_of_two(limit)`";
* "if `limit < len(chunks)`: do not merkleize, input exceeds limit. Raise an error instead";
* "Then, merkleize the chunks (empty input is padded to 1 zero chunk): If `1` chunk: the root is
  the chunk itself. If `> 1` chunks: merkleize as binary tree", where each parent node is
  `hash(left, right)` of its two child nodes, "including every node above zeroed chunks".

The error is `none`. -/
def merkleize (chunks : List Bytes) (limit : Option Nat := none) : Option Bytes :=
  let capacity := limit.getD chunks.length
  if capacity < chunks.length then none
  else some (subtreeRoot hash (depthFor capacity) (padded zeroChunk chunks.toArray))

/-- `merkleize_progressive(chunks, num_leaves=1)` of EIP-7916:

* "If `len(chunks) == 0`: the root is a zeroed chunk."
* "Otherwise: compute the root using `hash(a, b)`", with `a` the binary tree
  `merkleize(chunks[:num_leaves], num_leaves)` and `b` the progressive tree
  `merkleize_progressive(chunks[num_leaves:], num_leaves * 4)`. -/
def merkleizeProgressive (chunks : List Bytes) : Bytes :=
  progressiveRoot hash zeroChunk chunks

/-- The little-endian serialization of `n` as an unsigned integer of `size` bytes: byte `i` is
`n / 256 ^ i mod 256`. -/
def uintBytes (size n : Nat) : Bytes :=
  (List.range size).map fun i => UInt8.ofNat (n / 256 ^ i % 256)

/-- `mix_in_length` of EIP-7916: "Given a Merkle root `root` and a length `length` (`"uint256"`
little-endian serialization) return `hash(root, length)`." -/
def mixInLength (root : Bytes) (length : Nat) : Bytes :=
  hash root (uintBytes 32 length)

/-- `mix_in_selector` of EIP-8016: "Given a Merkle root `root` and a type selector `selector`
(`"uint8"` serialization) return `hash(root, selector)`." -/
def mixInSelector (root : Bytes) (selector : Nat) : Bytes :=
  hash root (uintBytes 1 selector)

end FvSsz2.Spec
