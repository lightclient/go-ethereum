import FvSsz2.Claims

/-!
# `Proofs.Build.Bits`: the packed bits that the driver passes

`build` packs the bits of a bitfield with `packBitBytes` and passes the bytes to `Bitvector`,
`Bitlist` or `ProgressiveBitlist`. The statements about these functions read the bytes back with
`Claims.unpackBits` and check them with `Claims.bitsError`. This module shows that unpacking gives
the bits back, and that packed bits have no error.
-/

namespace FvSsz2.Proofs

open Spec (groups bitsValue)

/-- The number of a list of bits is below two to the number of bits. -/
theorem bitsValue_lt (bits : List Bool) : bitsValue bits < 2 ^ bits.length := by
  induction bits with
  | nil => simp [bitsValue]
  | cons b bs ih =>
    simp only [bitsValue, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

/-- Bit `j` of the number of a list of bits is bit `j` of the list. -/
theorem testBit_bitsValue (bits : List Bool) (j : Nat) :
    (bitsValue bits).testBit j = bits.getD j false := by
  induction bits generalizing j with
  | nil => simp [bitsValue]
  | cons b bs ih =>
    cases j with
    | zero => cases b <;> simp [bitsValue, Nat.testBit_zero] <;> omega
    | succ j =>
      have half : (b.toNat + 2 * bitsValue bs) / 2 = bitsValue bs := by cases b <;> simp <;> omega
      rw [Nat.testBit_succ, bitsValue, half, ih]
      simp

/-- Byte `i` of the packed bits is the number of the bits `8 * i` to `8 * i + 7`. -/
theorem packBitBytes_getElem? (bits : List Bool) (i : Nat) (h : i * 8 < bits.length) :
    (packBitBytes bits)[i]? = some (UInt8.ofNat (bitsValue ((bits.drop (i * 8)).take 8))) := by
  have inRange : i < bits.length.ceilDiv 8 := by unfold Nat.ceilDiv; omega
  simp [packBitBytes, groups, inRange]

/-- The packed bits take one byte for every eight bits, rounded up. -/
theorem length_packBitBytes (bits : List Bool) :
    (packBitBytes bits).length = bits.length.ceilDiv 8 := by
  simp [packBitBytes, groups]

/-- A byte of the packed bits, as a number, is the number of its bits. -/
theorem toNat_packBitBytes (bits : List Bool) (i : Nat) (h : i * 8 < bits.length) :
    ((packBitBytes bits).getD i 0).toNat = bitsValue ((bits.drop (i * 8)).take 8) := by
  have small : bitsValue ((bits.drop (i * 8)).take 8) < 2 ^ 8 :=
    Nat.lt_of_lt_of_le (bitsValue_lt _)
      (Nat.pow_le_pow_right (by decide) (by simp only [List.length_take]; omega))
  rw [List.getD_eq_getElem?_getD, packBitBytes_getElem? bits i h, Option.getD_some,
    UInt8.toNat_ofNat', Nat.mod_eq_of_lt small]

/-- Unpacking the packed bits gives the bits back. -/
theorem unpackBits_packBitBytes (bits : List Bool) :
    Claims.unpackBits bits.length (packBitBytes bits) = bits := by
  apply List.ext_getElem
  · simp [Claims.unpackBits]
  · intro i _ inBits
    have split : i / 8 * 8 + i % 8 = i := by omega
    simp only [Claims.unpackBits, List.getElem_map, List.getElem_range]
    rw [toNat_packBitBytes bits (i / 8) (by omega), testBit_bitsValue, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (Nat.mod_lt i (by decide)), List.getElem?_drop, split,
      List.getElem?_eq_getElem inBits, Option.getD_some]

/-- Packed bits have the number of bytes that their length takes, and no bit past the length. -/
theorem bitsError_packBitBytes (bits : List Bool) :
    Claims.bitsError bits.length (packBitBytes bits) = none := by
  unfold Claims.bitsError
  rw [ite_eq_right (by simp [length_packBitBytes]), ite_eq_right]
  intro ⟨partial_, high⟩
  apply high
  have last : bits.length.ceilDiv 8 - 1 = bits.length / 8 := by unfold Nat.ceilDiv; omega
  have start : bits.length / 8 * 8 < bits.length := by omega
  have value := toNat_packBitBytes bits (bits.length / 8) start
  rw [List.getD_eq_getElem?_getD] at value
  rw [List.getLast?_eq_getElem?, length_packBitBytes, last, value]
  apply Nat.div_eq_of_lt
  refine Nat.lt_of_lt_of_le (bitsValue_lt _) (Nat.pow_le_pow_right (by decide) ?_)
  simp only [List.length_take, List.length_drop]
  omega

/-- The packed bits are no longer than the bits. -/
theorem length_packBitBytes_le (bits : List Bool) :
    (packBitBytes bits).length ≤ bits.length := by
  rw [length_packBitBytes]
  unfold Nat.ceilDiv
  omega

end FvSsz2.Proofs
