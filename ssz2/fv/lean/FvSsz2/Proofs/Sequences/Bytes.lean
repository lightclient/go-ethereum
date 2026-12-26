import FvSsz2.Claims

/-!
# `Sequences.Bytes`: serialized integers in a chunk

The specification serializes an integer with `uintBytes` and pads it to a chunk with `padRight`.
The models write the eight bytes of a `uint64` with `le64Bytes` and copy bytes into a root with
`Root.copyAt`. The lemmas of this module say that both give the same bytes.
-/

namespace FvSsz2.Proofs.Sequences

open Spec (Bytes uintBytes padRight)
open Model (Root le64Bytes)

/-- An integer of `size` bytes is serialized to `size` bytes. -/
theorem length_uintBytes (size n : Nat) : (uintBytes size n).length = size := by
  simp [uintBytes]

/-- The bytes after the first `a` are the serialization of what is left of the integer. -/
theorem uintBytes_add (a b n : Nat) :
    uintBytes (a + b) n = uintBytes a n ++ uintBytes b (n / 256 ^ a) := by
  simp only [uintBytes, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, Nat.div_div_eq_div_mul, Nat.pow_add]

/-- The first `size` bytes of an integer are those of its remainder. -/
theorem uintBytes_mod (size n : Nat) : uintBytes size (n % 256 ^ size) = uintBytes size n := by
  simp only [uintBytes]
  apply List.map_congr_left
  intro i hi
  have hi : i < size := List.mem_range.mp hi
  obtain ⟨k, rfl⟩ : ∃ k, size = i + (k + 1) := ⟨size - i - 1, by omega⟩
  have hdvd : 256 ∣ 256 ^ (k + 1) := ⟨256 ^ k, by rw [Nat.pow_succ, Nat.mul_comm]⟩
  rw [Nat.pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hdvd]

/-- Zero is serialized to zero bytes. -/
theorem uintBytes_zero (size : Nat) : uintBytes size 0 = List.replicate size 0 := by
  apply List.ext_getElem <;> simp [uintBytes]

/-- An integer that fits `a` bytes is serialized to more bytes by padding it. -/
theorem uintBytes_padded (a b n : Nat) (h : n < 256 ^ a) :
    uintBytes (a + b) n = uintBytes a n ++ List.replicate b 0 := by
  rw [uintBytes_add, Nat.div_eq_of_lt h, uintBytes_zero]

/-- `binary.LittleEndian.PutUint64` writes the serialization of a `uint64`. -/
theorem le64Bytes_eq (x : UInt64) : le64Bytes x = uintBytes 8 x.toNat := by
  have byte (s : UInt64) (i : Nat) (hs : s.toNat = 8 * i) (hi : 8 * i < 64) :
      (x >>> s).toUInt8 = UInt8.ofNat (x.toNat / 256 ^ i % 256) := by
    apply UInt8.toNat_inj.mp
    rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt8.toNat_ofNat', hs,
      Nat.mod_eq_of_lt hi, Nat.shiftRight_eq_div_pow, Nat.pow_mul]
    simp
  have first : x.toUInt8 = UInt8.ofNat (x.toNat / 256 ^ 0 % 256) := by
    apply UInt8.toNat_inj.mp
    simp
  simp only [le64Bytes, uintBytes, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl,
    List.map_cons, List.map_nil]
  rw [first, byte 8 1 rfl (by omega), byte 16 2 rfl (by omega), byte 24 3 rfl (by omega),
    byte 32 4 rfl (by omega), byte 40 5 rfl (by omega), byte 48 6 rfl (by omega),
    byte 56 7 rfl (by omega)]

/-- Bytes that fit `n` are padded to `n` bytes. -/
theorem length_padRight (n : Nat) (b : Bytes) (h : b.length ≤ n) : (padRight n b).length = n := by
  simp only [padRight, List.length_append, List.length_replicate]
  omega

/-- `n` bytes are not padded. -/
theorem padRight_full (n : Nat) (b : Bytes) (h : b.length = n) : padRight n b = b := by
  simp [padRight, h]

/-- The first bytes of a padded string are the string. -/
theorem take_padRight (n : Nat) (b : Bytes) : (padRight n b).take b.length = b := by
  simp [padRight]

/-- The zero root is an empty string, padded to a chunk. -/
theorem zero_toList_padRight : Root.zero.toList = padRight 40 [] := by
  simp [Root.zero, padRight]

/-- `copy` right after the bytes of a padded chunk appends to them. -/
theorem copyAt_padRight (r : Root) (b src : Bytes) (hr : r.toList = padRight 40 b)
    (h : b.length + src.length ≤ 40) :
    (r.copyAt b.length src).toList = padRight 40 (b ++ src) := by
  apply List.ext_getElem
  · rw [length_padRight _ _ (by simpa using h)]
    simp
  · intro i hi _
    have hi : i < 40 := by simpa using hi
    have hget : r[i] = (padRight 40 b)[i]'(by rw [← hr]; simpa using hi) := by
      simp only [← hr, Vector.getElem_toList]
    simp only [Root.copyAt, Vector.toList_ofFn, List.getElem_ofFn, Fin.getElem_fin, hget, padRight,
      List.getElem_append, List.getElem_replicate, List.getD_eq_getElem?_getD]
    grind

end FvSsz2.Proofs.Sequences
