import FvSsz2.Proofs.Reader.Numbers

/-!
# `Proofs.Reader.Bits`: packed bits

`checkBits` finds the error of packed bits that `Claims.bitsError` names. Packed bits without an
error are the `bitfield_bytes` of the specification: packing the bits that the bytes stand for gives
the bytes again.
-/

namespace FvSsz2.Proofs.Reader

open Claims (bitsError unpackBits)

/-! ## `checkBits` -/

/-- `last>>rest != 0` for `rest = length % 8`: the last byte has a bit set past the length. -/
theorem shiftRight_rest (last : UInt8) (length : UInt64) :
    last >>> (length % 8).toUInt8 ≠ 0 ↔ last.toNat / 2 ^ (length.toNat % 8) ≠ 0 := by
  have hrest : (length % 8).toUInt8.toNat % 8 = length.toNat % 8 := by
    rw [UInt64.toNat_toUInt8, UInt64.toNat_mod, show (8 : UInt64).toNat = 8 from rfl]
    omega
  rw [ne_eq, ne_eq, ← UInt8.toNat_inj, UInt8.toNat_shiftRight, hrest, Nat.shiftRight_eq_div_pow,
    UInt8.toNat_zero]

/-- `checkBits` returns the error of packed bits, and does not panic. -/
theorem checkBits_eq (chunkCount : Claims.ChunkCount) (length : UInt64) {bits : List UInt8}
    (h : bits.length < 2 ^ 64) :
    Model.checkBits length bits = some (bitsError length.toNat bits) := by
  obtain ⟨count, hcount, hval⟩ := chunkCount_some chunkCount length (perChunk := 8) (by decide)
  rw [show (8 : UInt64).toNat = 8 from rfl] at hval
  have hrest : length % 8 ≠ 0 ↔ length.toNat % 8 ≠ 0 := by
    rw [ne_eq, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_mod]; rfl
  rw [Model.checkBits, hcount, bitsError]
  simp only [Option.bind_eq_bind, Option.bind_some, length_ne_iff h, hval]
  by_cases hlen : bits.length ≠ length.toNat.ceilDiv 8
  · rw [ite_eq_left hlen, ite_eq_left hlen]
  rw [ite_eq_right hlen, ite_eq_right hlen]
  by_cases hr : length % 8 ≠ 0
  · have hpos : 0 < bits.length := by
      rw [Decidable.not_not.mp hlen, Nat.ceilDiv]
      have := hrest.mp hr
      omega
    rw [ite_eq_left hr, List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos hpos)]
    simp only [shiftRight_rest, Option.getD_some, hrest.mp hr, ne_eq, not_false_eq_true, true_and]
    split <;> rfl
  · rw [ite_eq_right hr, ite_eq_right fun hc => hr (hrest.mpr hc.1)]

/-! ## Packed bits without an error -/

/-- Packed bits without an error have the number of bytes that their length takes. -/
theorem length_of_bitsError {length : Nat} {bytes : List UInt8}
    (h : bitsError length bytes = none) : bytes.length = length.ceilDiv 8 := by
  rw [bitsError] at h
  by_cases hlen : bytes.length ≠ length.ceilDiv 8
  · rw [ite_eq_left hlen] at h; cases h
  · exact Decidable.not_not.mp hlen

/-- The bits of a length take as many chunks as the bytes that they are packed into. -/
theorem ceilDiv_of_bitsError {length : Nat} {bytes : List UInt8}
    (h : bitsError length bytes = none) : length.ceilDiv 320 = bytes.length.ceilDiv 40 := by
  have := length_of_bitsError h
  simp only [Nat.ceilDiv] at this ⊢
  omega

/-- The last byte of packed bits without an error has no bit set past the length. -/
theorem last_of_bitsError {length : Nat} {bytes : List UInt8} (h : bitsError length bytes = none)
    (hrest : length % 8 ≠ 0) :
    (bytes.getD (bytes.length - 1) 0).toNat < 2 ^ (length % 8) := by
  have hlen := length_of_bitsError h
  rw [bitsError, ite_eq_right (Decidable.not_not.mpr hlen)] at h
  by_cases hlast : length % 8 ≠ 0 ∧ (bytes.getLast?.getD 0).toNat / 2 ^ (length % 8) ≠ 0
  · rw [ite_eq_left hlast] at h; cases h
  have hzero := Decidable.not_not.mp fun hne => hlast ⟨hrest, hne⟩
  rw [List.getLast?_eq_getElem?, ← List.getD_eq_getElem?_getD] at hzero
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp hzero

/-- Byte `i` of packed bits without an error has only bits below the length. -/
theorem byte_of_bitsError {length : Nat} {bytes : List UInt8} (h : bitsError length bytes = none)
    {i : Nat} (hi : i < bytes.length) :
    (bytes.getD i 0).toNat < 2 ^ min 8 (length - i * 8) := by
  have hlen := length_of_bitsError h
  rw [Nat.ceilDiv] at hlen
  by_cases hfull : 8 ≤ length - i * 8
  · rw [Nat.min_eq_left hfull]
    exact (bytes.getD i 0).toNat_lt
  · have := last_of_bitsError h (by omega)
    rwa [Nat.min_eq_right (by omega), show length - i * 8 = length % 8 by omega,
      show i = bytes.length - 1 by omega]

/-! ## `pack_bits` -/

/-- The number whose bits are the lowest `k` bits of `x` is `x % 2 ^ k`. -/
theorem bitsValue_testBit (k x : Nat) :
    Spec.bitsValue ((List.range k).map x.testBit) = x % 2 ^ k := by
  induction k generalizing x with
  | zero => simp [Spec.bitsValue, Nat.mod_one]
  | succ k ih =>
    have htail : (List.range k).map (x.testBit ∘ Nat.succ) = (List.range k).map (x / 2).testBit :=
      List.map_congr_left fun i _ => by rw [Function.comp_apply, Nat.testBit_succ]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, htail, Spec.bitsValue, ih,
      Nat.pow_succ', Nat.mod_mul, Nat.testBit_zero]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

/-- The bits that packed bytes stand for are as many as the length says. -/
theorem unpackBits_length (length : Nat) (bytes : List UInt8) :
    (unpackBits length bytes).length = length := by
  simp [unpackBits]

/-- Group `i` of the bits that packed bytes stand for: the bits of byte `i` below the length. -/
theorem unpackBits_group (length : Nat) (bytes : List UInt8) (i : Nat) :
    ((unpackBits length bytes).drop (i * 8)).take 8 =
      (List.range (min 8 (length - i * 8))).map (bytes.getD i 0).toNat.testBit := by
  refine List.ext_getElem (by simp [unpackBits]) fun j h₁ h₂ => ?_
  have hj : j < 8 := by simp at h₂; omega
  simp only [unpackBits, List.getElem_take, List.getElem_drop, List.getElem_map,
    List.getElem_range]
  rw [show (i * 8 + j) / 8 = i by omega, show (i * 8 + j) % 8 = j by omega]

/-- `bitfield_bytes` of the bits that packed bytes without an error stand for are the bytes. -/
theorem groups_unpackBits {length : Nat} {bytes : List UInt8}
    (h : bitsError length bytes = none) :
    (Spec.groups 8 (unpackBits length bytes)).map Spec.bitsValue = bytes.map UInt8.toNat := by
  rw [Spec.groups, unpackBits_length, List.map_map, ← length_of_bitsError h]
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  have hi : i < bytes.length := by simpa using h₂
  rw [List.getElem_map, List.getElem_map, List.getElem_range, Function.comp_apply,
    unpackBits_group, bitsValue_testBit, Nat.mod_eq_of_lt (byte_of_bitsError h hi),
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- `pack_bits` of the bits that packed bytes without an error stand for is `pack` of the bytes. -/
theorem packBits_unpackBits {length : Nat} {bytes : List UInt8}
    (h : bitsError length bytes = none) :
    Spec.packBits (unpackBits length bytes) = Spec.pack 1 (bytes.map UInt8.toNat) := by
  rw [Spec.packBits, groups_unpackBits h]

end FvSsz2.Proofs.Reader
