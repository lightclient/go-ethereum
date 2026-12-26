import FvSsz2.Proofs.Hash.Lane
import FvSsz2.Proofs.Hash.ZeroRoots

/-!
# `Proofs.Hash.MixIn`: `mixIn` of `tree.go` is `mix_in_length` and `mix_in_selector`

`mixIn` hashes the root with a chunk that holds the number in its first 8 bytes. The specification
serializes a length in 32 bytes and a selector in 1 byte, and `hash` pads both to a chunk. The
chunks are the same, because the number fits into the bytes that it is serialized in.
-/

namespace FvSsz2.Proofs.Hash

open EthLib.Serialization.Ssz (zeroRoot zeroRoot_zero zeroRoot_succ)

/-! ## The chunk of a number -/

/-- Bytes past the end of a number are zero, so that a number serialized in as many bytes as it
needs, or more, is padded to the same chunk. -/
theorem padRight_uintBytes (size n : Nat) (hsize : size ≤ Spec.bytesPerChunk) (h : n < 256 ^ size) :
    Spec.padRight Spec.bytesPerChunk (Spec.uintBytes size n) =
      Spec.uintBytes Spec.bytesPerChunk n := by
  have hlen : (Spec.uintBytes size n).length = size := by simp [Spec.uintBytes]
  refine List.ext_getElem (by simp [Spec.padRight, Spec.uintBytes]; omega) fun i _ _ => ?_
  simp only [Spec.padRight, List.getElem_append, hlen]
  by_cases hi : i < size
  · simp [hi, Spec.uintBytes]
  · have hzero : n / 256 ^ i = 0 :=
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hi, Spec.uintBytes, hzero]

/-- The bytes of `PutUint64` are the serialization of the number in 8 bytes. -/
theorem le64Bytes_eq (n : UInt64) : Model.le64Bytes n = Spec.uintBytes 8 n.toNat := by
  refine List.ext_getElem (by simp [Model.le64Bytes, Spec.uintBytes]) fun i h _ => ?_
  have hi : i < 8 := h
  have hbyte := getD_le64Bytes n i hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some] at hbyte
  have hshift : 8 * i % 2 ^ 64 % 64 = 8 * i := by omega
  rw [hbyte, ← UInt8.toNat_inj]
  simp [Spec.uintBytes, hshift, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

/-- The chunk that `mixIn` hashes the root with. -/
def numberChunk (n : UInt64) : Model.Root :=
  Model.Root.zero.copyAt 0 (Model.le64Bytes n)

/-- The bytes of that chunk are the number, padded to a chunk. -/
theorem numberChunk_toList (n : UInt64) :
    (numberChunk n).toList = Spec.uintBytes Spec.bytesPerChunk n.toNat := by
  have hlen : (Model.le64Bytes n).length = 8 := rfl
  rw [← padRight_uintBytes 8 _ (by decide) n.toNat_lt, ← le64Bytes_eq]
  refine List.ext_getElem (by simp [Spec.padRight, hlen, Spec.bytesPerChunk]) fun i _ _ => ?_
  simp only [numberChunk, Model.Root.copyAt, Vector.getElem_toList, Vector.getElem_ofFn,
    Spec.padRight, List.getElem_append, hlen]
  by_cases hi : i < 8
  · simp [hi, hlen]
  · simp [hi, Model.Root.zero]

/-! ## `mixIn` -/

/-- `mixIn` hashes the root with the chunk of the number. The table entry that it returns for an
empty progressive list is that hash. -/
theorem mixIn_eq (root : Model.Root) (n : UInt64) :
    Model.mixIn root n = Model.hash root (numberChunk n) := by
  unfold Model.mixIn
  by_cases h : n = 0 ∧ root = Model.zeroRoots[0]
  · obtain ⟨rfl, rfl⟩ := h
    rw [ite_eq_left ⟨rfl, rfl⟩, getElem_zeroRoots 1 (by decide), getElem_zeroRoots 0 (by decide),
      zeroRoot_succ, zeroRoot_zero]
    congr 1
  · rw [ite_eq_right h]
    rfl

/-- `mixIn` is `mix_in_length`, and `mix_in_selector` for a selector of one byte. -/
theorem mixIn_correct (hash : Claims.Hash) : Claims.MixIn := by
  intro root n
  have hn : n.toNat < 256 ^ 8 := n.toNat_lt
  have key (size : Nat) (hsize : size ≤ Spec.bytesPerChunk) (h : n.toNat < 256 ^ size) :
      (Model.mixIn root n).toList = Spec.hash root.toList (Spec.uintBytes size n.toNat) := by
    rw [mixIn_eq, hash, numberChunk_toList, Spec.hash, Spec.hash,
      padRight_uintBytes size _ hsize h,
      padRight_uintBytes Spec.bytesPerChunk _ (Nat.le_refl _)
        (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by decide)))]
  exact ⟨key 32 (by decide) (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by decide))),
    fun h => key 1 (by decide) h⟩

end FvSsz2.Proofs.Hash
