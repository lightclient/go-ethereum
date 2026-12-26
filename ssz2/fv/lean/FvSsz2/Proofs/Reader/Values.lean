import FvSsz2.Proofs.Reader.Bits
import FvSsz2.Proofs.Reader.Progressive

/-!
# `Proofs.Reader.Values`: the functions of `value.go` for bytes and bits

The first part says what `hash_tree_root` of the specification is for bytes and for packed bits, in
terms of `pack` of the bytes. The second part says that `binaryRoot` and `progressiveRoot` compute
it for a reader that holds the bytes. The third part is about the six functions.
-/

namespace FvSsz2.Proofs.Reader

open EthLib.Serialization.Ssz
open Model (Root Reader HashPairs)

/-! ## `hash_tree_root` of bytes and bits -/

/-- The numbers that the elements of a byte string serialize as are its bytes. -/
theorem basicValues_bytes (b : List UInt8) :
    Spec.basicValues .uint8 (b.map fun x => .uint x.toNat) = some (b.map UInt8.toNat) := by
  have hbyte : Spec.basicValue .uint8 ∘ (fun x : UInt8 => Spec.SszValue.uint x.toNat) =
      fun x => pure x.toNat := by
    funext x
    exact ite_eq_left (show x.toNat < 256 ^ Spec.BasicType.uint8.size from x.toNat_lt)
  rw [Spec.basicValues, List.mapM_map, hbyte, List.mapM_pure]
  rfl

/-- `hash_tree_root` of a `ByteVector`. -/
theorem hashTreeRoot_byteVector {length : Nat} {b : List UInt8} (hpos : length ≠ 0)
    (h : b.length = length) :
    Spec.hashTreeRoot (.vector Claims.byteType length) (Claims.bytesValue b) =
      Spec.merkleize (Spec.pack 1 (b.map UInt8.toNat)) (some (b.length.ceilDiv 40)) := by
  rw [Spec.hashTreeRoot, ite_eq_left (by simp [Claims.byteType, Spec.SszType.legal, hpos]),
    Claims.byteType, Claims.bytesValue, Spec.merkleRoot, List.length_map,
    ite_eq_right (Decidable.not_not.mpr h), basicValues_bytes, Option.bind_some,
    ← pack_bytes_length b]
  rfl

/-- `hash_tree_root` of a `ByteList`. -/
theorem hashTreeRoot_byteList {limit : Nat} {b : List UInt8} (h : b.length ≤ limit) :
    Spec.hashTreeRoot (.list Claims.byteType limit) (Claims.bytesValue b) =
      (Spec.merkleize (Spec.pack 1 (b.map UInt8.toNat)) (some (limit.ceilDiv 40))).map
        fun root => Spec.mixInLength root b.length := by
  rw [Spec.hashTreeRoot, ite_eq_left (by simp [Claims.byteType, Spec.SszType.legal]),
    Claims.byteType, Claims.bytesValue, Spec.merkleRoot, List.length_map,
    ite_eq_right (Nat.not_lt.mpr h), basicValues_bytes, Option.bind_some]
  rfl

/-- `hash_tree_root` of a `ProgressiveByteList`. -/
theorem hashTreeRoot_progressiveByteList (b : List UInt8) :
    Spec.hashTreeRoot (.progressiveList Claims.byteType) (Claims.bytesValue b) =
      some (Spec.mixInLength (Spec.merkleizeProgressive (Spec.pack 1 (b.map UInt8.toNat)))
        b.length) := by
  rw [Spec.hashTreeRoot, ite_eq_left (by simp [Claims.byteType, Spec.SszType.legal]),
    Claims.byteType, Claims.bytesValue, Spec.merkleRoot, List.length_map, basicValues_bytes]
  rfl

/-- `hash_tree_root` of a `Bitvector`, for packed bits without an error. -/
theorem hashTreeRoot_bitvector {length : Nat} {bytes : List UInt8} (hpos : length ≠ 0)
    (h : Claims.bitsError length bytes = none) :
    Spec.hashTreeRoot (.bitvector length) (.bits (Claims.unpackBits length bytes)) =
      Spec.merkleize (Spec.pack 1 (bytes.map UInt8.toNat)) (some (length.ceilDiv 320)) := by
  rw [Spec.hashTreeRoot, ite_eq_left (by simp [Spec.SszType.legal, hpos]), Spec.merkleRoot,
    unpackBits_length, ite_eq_right (Decidable.not_not.mpr rfl), packBits_unpackBits h]
  rfl

/-- `hash_tree_root` of a `Bitlist`, for packed bits without an error. -/
theorem hashTreeRoot_bitlist {limit length : Nat} {bytes : List UInt8} (hlimit : length ≤ limit)
    (h : Claims.bitsError length bytes = none) :
    Spec.hashTreeRoot (.bitlist limit) (.bits (Claims.unpackBits length bytes)) =
      (Spec.merkleize (Spec.pack 1 (bytes.map UInt8.toNat)) (some (limit.ceilDiv 320))).map
        fun root => Spec.mixInLength root length := by
  rw [Spec.hashTreeRoot, ite_eq_left (by simp [Spec.SszType.legal]), Spec.merkleRoot,
    unpackBits_length, ite_eq_right (Nat.not_lt.mpr hlimit), packBits_unpackBits h]
  rfl

/-- `hash_tree_root` of a `ProgressiveBitlist`, for packed bits without an error. -/
theorem hashTreeRoot_progressiveBitlist {length : Nat} {bytes : List UInt8}
    (h : Claims.bitsError length bytes = none) :
    Spec.hashTreeRoot .progressiveBitlist (.bits (Claims.unpackBits length bytes)) =
      some (Spec.mixInLength (Spec.merkleizeProgressive (Spec.pack 1 (bytes.map UInt8.toNat)))
        length) := by
  rw [Spec.hashTreeRoot, ite_eq_left (by simp [Spec.SszType.legal]), Spec.merkleRoot,
    unpackBits_length, packBits_unpackBits h]

/-! ## The roots of the bytes of a reader -/

/-- `binaryRoot(n, treeDepth(limit))` returns `merkleize(pack(bytes), limit)` for all `n` chunks of
the bytes of a reader, and does not panic. -/
theorem binaryRoot_bytes (hash : Claims.Hash) (lawful : Claims.EnvLawful Model.rootEnv)
    (treeDepth : Claims.TreeDepth) (binaryTree : Claims.BinaryTree) {hp : HashPairs}
    (hhp : Claims.HashPairsCorrect hp) {r : Reader} {b : List UInt8} (h : Holds r b)
    (hb : b.length < 2 ^ 64) {n limit : UInt64} (hn : n.toNat = b.length.ceilDiv 40)
    (hlimit : n.toNat ≤ limit.toNat) :
    ∃ r' root, r.binaryRoot hp n (Model.treeDepth limit) = some (r', root) ∧
      Spec.merkleize (Spec.pack 1 (b.map UInt8.toNat)) (some limit.toNat) = some root.toList := by
  have hdepth : depthFor limit.toNat ≤ 64 :=
    depthFor_le_of_le_two_pow (Nat.le_of_lt limit.toNat_lt)
  have hbound : n.toNat + 64 ≤ 2 ^ 64 := by rw [hn, Nat.ceilDiv]; omega
  obtain ⟨r', hroot, -⟩ := binaryRoot_eq lawful hhp binaryTree h hdepth
    (Nat.le_trans hlimit (le_two_pow_depthFor _)) hbound
  refine ⟨r', _, by rw [treeDepth, hroot], ?_⟩
  rw [subtreeRoot_toList hash, hn, ← pack_bytes, merkleize_some]
  rwa [pack_bytes_length, ← hn]

/-- `progressiveRoot(n, 0)` returns `merkleize_progressive(pack(bytes))` for all `n` chunks of the
bytes of a reader, and does not panic. -/
theorem progressiveRoot_bytes (hash : Claims.Hash) (lawful : Claims.EnvLawful Model.rootEnv)
    (binaryTree : Claims.BinaryTree) {hp : HashPairs} (hhp : Claims.HashPairsCorrect hp)
    {r : Reader} {b : List UInt8} (h : Holds r b) (hb : b.length < 2 ^ 64) {n : UInt64}
    (hn : n.toNat = b.length.ceilDiv 40) :
    ∃ r' root, r.progressiveRoot hp n 0 = some (r', root) ∧
      root.toList = Spec.merkleizeProgressive (Spec.pack 1 (b.map UInt8.toNat)) := by
  obtain ⟨r', hroot, -⟩ := progressiveRoot_eq lawful hhp binaryTree h (n := n)
    (by rw [hn, Nat.ceilDiv]; omega)
  refine ⟨r', _, hroot, ?_⟩
  rw [progressiveRoot_toList hash, hn, ← pack_bytes]

/-! ## The functions of `value.go` -/

/-- `ByteVector` returns the value of its bytes, or the error of another length. -/
theorem byteVector (hash : Claims.Hash) (lawful : Claims.EnvLawful Model.rootEnv)
    (chunkCount : Claims.ChunkCount) (treeDepth : Claims.TreeDepth)
    (binaryTree : Claims.BinaryTree) {hp : HashPairs} (hhp : Claims.HashPairsCorrect hp) :
    Claims.ByteVector hp := by
  intro length b hb
  rw [Model.ByteVector]
  by_cases hzero : length = 0
  · exact ⟨_, ite_eq_left hzero, by rw [ite_eq_left hzero]⟩
  simp only [ite_eq_right hzero, length_ne_iff hb]
  by_cases hlen : b.length ≠ length.toNat
  · exact ⟨_, ite_eq_left hlen, by rw [ite_eq_left hlen]⟩
  simp only [ite_eq_right hlen]
  have hlen := Decidable.not_not.mp hlen
  obtain ⟨n, hcount, hn⟩ := chunkCount_bytes chunkCount length
  rw [← hlen] at hn
  obtain ⟨r', root, hroot, hspec⟩ := binaryRoot_bytes hash lawful treeDepth binaryTree hhp
    (holds_single b) hb hn (Nat.le_refl _)
  refine ⟨Model.composite root, ?_, root, rfl, ?_⟩
  · simp only [Option.bind_eq_bind, hcount, Option.bind_some, hroot]
  · rw [hashTreeRoot_byteVector (Nat.ne_of_gt (toNat_pos hzero)) hlen, ← hn, hspec]

/-- `ByteList` returns the value of the bytes of all parts, or the error of too many. -/
theorem byteList (hash : Claims.Hash) (lawful : Claims.EnvLawful Model.rootEnv)
    (chunkCount : Claims.ChunkCount) (treeDepth : Claims.TreeDepth) (mixIn : Claims.MixIn)
    (binaryTree : Claims.BinaryTree) {hp : HashPairs} (hhp : Claims.HashPairsCorrect hp) :
    Claims.ByteList hp := by
  intro limit parts hparts
  rw [Model.ByteList, totalLen_eq limit parts hparts]
  by_cases hover : limit.toNat < parts.flatten.length
  · exact ⟨_, by rw [ite_eq_left hover], by rw [ite_eq_left hover]⟩
  simp only [ite_eq_right hover]
  have hle := Nat.not_lt.mp hover
  have hb := Nat.lt_of_le_of_lt hle limit.toNat_lt
  have hlen := UInt64.toNat_ofNat_of_lt' hb
  obtain ⟨n, hcount, hn⟩ := chunkCount_bytes chunkCount (UInt64.ofNat parts.flatten.length)
  obtain ⟨m, hcount', hm⟩ := chunkCount_bytes chunkCount limit
  rw [hlen] at hn
  obtain ⟨r', root, hroot, hspec⟩ := binaryRoot_bytes hash lawful treeDepth binaryTree hhp
    (holds_new parts) hb hn (limit := m) (by rw [hn, hm]; exact ceilDiv_mono hle 40)
  refine ⟨Model.composite (Model.mixIn root (UInt64.ofNat parts.flatten.length)), ?_, _, rfl, ?_⟩
  · simp only [Option.bind_eq_bind, hcount, hcount', Option.bind_some, hroot]
  · rw [hashTreeRoot_byteList hle, ← hm, hspec, Option.map_some, (mixIn _ _).1, hlen]

/-- `ProgressiveByteList` returns the value of the bytes of all parts, or the error of too many. -/
theorem progressiveByteList (hash : Claims.Hash) (lawful : Claims.EnvLawful Model.rootEnv)
    (chunkCount : Claims.ChunkCount) (mixIn : Claims.MixIn) (binaryTree : Claims.BinaryTree)
    {hp : HashPairs} (hhp : Claims.HashPairsCorrect hp) : Claims.ProgressiveByteList hp := by
  intro parts hparts
  rw [Model.ProgressiveByteList, totalLen_eq _ parts hparts,
    show Model.maxUint64.toNat = 2 ^ 64 - 1 from rfl]
  by_cases hover : 2 ^ 64 ≤ parts.flatten.length
  · exact ⟨_, by rw [ite_eq_left (by omega)], by rw [ite_eq_left hover]⟩
  rw [ite_eq_right (by omega)]
  simp only [ite_eq_right hover]
  have hb := Nat.not_le.mp hover
  have hlen := UInt64.toNat_ofNat_of_lt' hb
  obtain ⟨n, hcount, hn⟩ := chunkCount_bytes chunkCount (UInt64.ofNat parts.flatten.length)
  rw [hlen] at hn
  obtain ⟨r', root, hroot, hspec⟩ := progressiveRoot_bytes hash lawful binaryTree hhp
    (holds_new parts) hb hn
  refine ⟨Model.composite (Model.mixIn root (UInt64.ofNat parts.flatten.length)), ?_, _, rfl, ?_⟩
  · simp only [Option.bind_eq_bind, hcount, Option.bind_some, hroot]
  · rw [hashTreeRoot_progressiveByteList, (mixIn _ _).1, hspec, hlen]

/-- `Bitvector` returns the value of its bits, or the error of an illegal type or of the bits. -/
theorem bitvector (hash : Claims.Hash) (lawful : Claims.EnvLawful Model.rootEnv)
    (chunkCount : Claims.ChunkCount) (treeDepth : Claims.TreeDepth)
    (binaryTree : Claims.BinaryTree) {hp : HashPairs} (hhp : Claims.HashPairsCorrect hp) :
    Claims.Bitvector hp := by
  intro length bits hb
  rw [Model.Bitvector, checkBits_eq chunkCount length hb]
  by_cases hzero : length = 0
  · exact ⟨_, ite_eq_left hzero, by rw [ite_eq_left hzero]⟩
  simp only [ite_eq_right hzero, Option.bind_eq_bind, Option.bind_some]
  cases herr : Claims.bitsError length.toNat bits with
  | some err => exact ⟨_, rfl, rfl⟩
  | none =>
    obtain ⟨n, hcount, hn⟩ := chunkCount_bits chunkCount length
    obtain ⟨r', root, hroot, hspec⟩ := binaryRoot_bytes hash lawful treeDepth binaryTree hhp
      (holds_single bits) hb (hn.trans (ceilDiv_of_bitsError herr)) (Nat.le_refl _)
    refine ⟨Model.composite root, ?_, root, rfl, ?_⟩
    · simp only [hcount, Option.bind_some, hroot]
    · rw [hashTreeRoot_bitvector (Nat.ne_of_gt (toNat_pos hzero)) herr, ← hn, hspec]

/-- `Bitlist` returns the value of its bits, or the error of too many or of the bits. -/
theorem bitlist (hash : Claims.Hash) (lawful : Claims.EnvLawful Model.rootEnv)
    (chunkCount : Claims.ChunkCount) (treeDepth : Claims.TreeDepth) (mixIn : Claims.MixIn)
    (binaryTree : Claims.BinaryTree) {hp : HashPairs} (hhp : Claims.HashPairsCorrect hp) :
    Claims.Bitlist hp := by
  intro limit length bits hb
  rw [Model.Bitlist, checkBits_eq chunkCount length hb]
  by_cases hover : limit < length
  · exact ⟨_, ite_eq_left hover, by rw [ite_eq_left hover]⟩
  rw [ite_eq_right hover]
  simp only [ite_eq_right hover, Option.bind_eq_bind, Option.bind_some]
  have hle := Nat.not_lt.mp (mt UInt64.lt_iff_toNat_lt.mpr hover)
  cases herr : Claims.bitsError length.toNat bits with
  | some err => exact ⟨_, rfl, rfl⟩
  | none =>
    obtain ⟨n, hcount, hn⟩ := chunkCount_bits chunkCount length
    obtain ⟨m, hcount', hm⟩ := chunkCount_bits chunkCount limit
    obtain ⟨r', root, hroot, hspec⟩ := binaryRoot_bytes hash lawful treeDepth binaryTree hhp
      (holds_single bits) hb (hn.trans (ceilDiv_of_bitsError herr)) (limit := m)
      (by rw [hn, hm]; exact ceilDiv_mono hle 320)
    refine ⟨Model.composite (Model.mixIn root length), ?_, _, rfl, ?_⟩
    · simp only [hcount, hcount', Option.bind_some, hroot]
    · rw [hashTreeRoot_bitlist hle herr, ← hm, hspec, Option.map_some, (mixIn _ _).1]

/-- `ProgressiveBitlist` returns the value of its bits, or their error. -/
theorem progressiveBitlist (hash : Claims.Hash) (lawful : Claims.EnvLawful Model.rootEnv)
    (chunkCount : Claims.ChunkCount) (mixIn : Claims.MixIn) (binaryTree : Claims.BinaryTree)
    {hp : HashPairs} (hhp : Claims.HashPairsCorrect hp) : Claims.ProgressiveBitlist hp := by
  intro length bits hb
  rw [Model.ProgressiveBitlist, checkBits_eq chunkCount length hb]
  simp only [Option.bind_eq_bind, Option.bind_some]
  cases herr : Claims.bitsError length.toNat bits with
  | some err => exact ⟨_, rfl, rfl⟩
  | none =>
    obtain ⟨n, hcount, hn⟩ := chunkCount_bits chunkCount length
    obtain ⟨r', root, hroot, hspec⟩ := progressiveRoot_bytes hash lawful binaryTree hhp
      (holds_single bits) hb (hn.trans (ceilDiv_of_bitsError herr))
    refine ⟨Model.composite (Model.mixIn root length), ?_, _, rfl, ?_⟩
    · simp only [hcount, Option.bind_some, hroot]
    · rw [hashTreeRoot_progressiveBitlist herr, (mixIn _ _).1, hspec]

end FvSsz2.Proofs.Reader
