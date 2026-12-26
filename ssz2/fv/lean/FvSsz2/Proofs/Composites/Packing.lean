import FvSsz2.Proofs.Composites.Bits

/-! # The single chunk of active fields -/

namespace FvSsz2.Proofs.Composites

open Model

/-- The bit of a root at a given position, counting from the low bit of each byte. -/
def activeBit (r : Root) (i : Nat) : Bool :=
  ((r[i / 8]?).getD 0).toNat.testBit (i % 8)

/-- Setting a position in the active chunk leaves every other position unchanged. -/
theorem activeBit_set (r : Root) (i : Nat) (hi : i / 8 < 40) (j : Nat) :
    activeBit (r.set (i / 8) (r[i / 8] ||| (1 : UInt8) <<< (i % 8).toUInt8)) j =
      (activeBit r j || decide (i = j)) := by
  unfold activeBit
  by_cases h : i / 8 = j / 8
  · have shift : (i % 8).toUInt8.toNat % 8 = i % 8 := by
      rw [Nat.toUInt8_eq, UInt8.toNat_ofNat']; omega
    rw [← h, Vector.getElem?_set_self, Vector.getElem?_eq_getElem hi, Option.getD_some,
      Option.getD_some, UInt8.toNat_or, UInt8.toNat_shiftLeft, shift,
      show (1 : UInt8).toNat = 1 from rfl, testBit_set _ _ (show j % 8 < 8 by omega)]
    simp only [show (i % 8 = j % 8) ↔ i = j by omega]
  · rw [Vector.getElem?_set_ne hi h]
    simp [show i ≠ j by omega]

/-- `bitsValue` uses little-endian bit order, with false bits past the end. -/
private theorem bitsValue_bit (bs : List Bool) (i : Nat) :
    (Spec.bitsValue bs).testBit i = (bs[i]?).getD false := by
  induction bs generalizing i with
  | nil => simp [Spec.bitsValue]
  | cons b bs ih =>
    rw [Spec.bitsValue]
    cases i with
    | zero =>
      rw [Nat.testBit_zero, List.getElem?_cons_zero, Option.getD_some]
      cases b <;> simp <;> omega
    | succ i =>
      rw [Nat.testBit_succ, show (b.toNat + 2 * Spec.bitsValue bs) / 2 = Spec.bitsValue bs by
        cases b <;> simp <;> omega, ih, List.getElem?_cons_succ]

/-- Each packed byte contains the next eight bits, including zero padding of the last byte. -/
private theorem packed_bit (bs : List Bool) (j k : Nat) (hk : k < 8) :
    ((packBitBytes bs)[j]?.getD 0).toNat.testBit k = (bs[j * 8 + k]?).getD false := by
  simp only [packBitBytes, Spec.groups, List.getElem?_map]
  by_cases h : j < bs.length.ceilDiv 8
  · rw [List.getElem?_range h, Option.map_some, Option.map_some, Option.getD_some,
      UInt8.toNat_ofNat', Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and,
      bitsValue_bit, List.getElem?_take_of_lt hk, List.getElem?_drop]
  · have hnone : (List.range (bs.length.ceilDiv 8))[j]? = none :=
      List.getElem?_eq_none (by rw [List.length_range]; omega)
    unfold Nat.ceilDiv at h
    rw [hnone, List.getElem?_eq_none (show bs.length ≤ j * 8 + k by omega)]
    simp

/-- Bytes with the same eight low bits are equal. -/
private theorem byte_ext {a b : UInt8}
    (h : ∀ k, k < 8 → a.toNat.testBit k = b.toNat.testBit k) : a = b := by
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 8
  · exact h k hk
  · rw [← Nat.mod_eq_of_lt a.toNat_lt, ← Nat.mod_eq_of_lt b.toNat_lt,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    simp [hk]

/-- One-byte integers serialize by truncation to `UInt8`. -/
private theorem single_bytes (ns : List Nat) :
    ns.flatMap (Spec.uintBytes 1) = ns.map UInt8.ofNat := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    have h : Spec.uintBytes 1 n = [UInt8.ofNat n] := by
      change [UInt8.ofNat (n / 1 % 2 ^ 8)] = _
      rw [Nat.div_one, UInt8.ofNat_mod_size]
    rw [List.flatMap_cons, h, ih, List.singleton_append, List.map_cons]

/-- Packing between one and forty bytes gives one zero-padded chunk. -/
private theorem pack_one (ns : List Nat) (hne : ns.length ≠ 0) (hle : ns.length ≤ 40) :
    Spec.pack 1 ns = [Spec.padRight 40 (ns.map UInt8.ofNat)] := by
  have hg : Spec.groups 40 ns = [ns] := by
    rw [Spec.groups, show ns.length.ceilDiv 40 = 1 by unfold Nat.ceilDiv; omega,
      show List.range 1 = [0] from rfl]
    simp [List.take_of_length_le hle]
  rw [Spec.pack, Spec.bytesPerChunk, Nat.div_one, hg, List.map_singleton, single_bytes]

/-- The specification packs the active fields into the unique root with those bits. -/
theorem packBits_eq (bs : List Bool) (r : Root) (hne : bs.length ≠ 0) (hle : bs.length ≤ 320)
    (bits : ∀ i, activeBit r i = (bs[i]?).getD false) : Spec.packBits bs = [r.toList] := by
  have hlen : ((Spec.groups 8 bs).map Spec.bitsValue).length = bs.length.ceilDiv 8 := by
    simp [Spec.groups]
  rw [Spec.packBits, pack_one _ (by rw [hlen]; unfold Nat.ceilDiv; omega)
    (by rw [hlen]; unfold Nat.ceilDiv; omega), List.map_map]
  change [Spec.padRight 40 (packBitBytes bs)] = [r.toList]
  congr 1
  apply padRight_eq _ _ (by
    simp only [packBitBytes, Spec.groups, List.length_map, List.length_range, Nat.ceilDiv]; omega)
  intro j hj
  apply byte_ext
  intro k hk
  have hbit := bits (j * 8 + k)
  unfold activeBit at hbit
  rw [show (j * 8 + k) / 8 = j by omega, show (j * 8 + k) % 8 = k by omega,
    Vector.getElem?_eq_getElem hj, Option.getD_some] at hbit
  exact (packed_bit bs j k hk).trans hbit.symm

end FvSsz2.Proofs.Composites
