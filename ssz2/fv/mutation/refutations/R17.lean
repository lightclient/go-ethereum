import FvSsz2.Claims
import FvSsz2.Proofs.Trees.Bits

/-! `ProgressiveByteList` of `2 ^ 64 - 1` bytes does not panic. The mutant runs out of fuel: 31 calls
are enough for the chunks of 30 trees, and there are more. -/

open FvSsz2 FvSsz2.Model FvSsz2.Proofs.Trees

theorem size_le (n : UInt64) (d : Nat) :
    (min n (shl 1 d)).toNat ≤ 2 ^ d ∧ (min n (shl 1 d)).toNat ≤ n.toNat := by
  have one : (shl 1 d).toNat ≤ 2 ^ d := by
    by_cases h : d < 64
    · exact Nat.le_of_eq (toNat_shl_one h)
    · simp [shl, h]
  by_cases h : n ≤ shl 1 d
  · rw [show min n (shl 1 d) = n from ite_eq_left h]
    exact ⟨Nat.le_trans (UInt64.le_iff_toNat_le.mp h) one, Nat.le_refl _⟩
  · rw [show min n (shl 1 d) = shl 1 d from ite_eq_right h]
    have := mt UInt64.le_iff_toNat_le.mpr h
    exact ⟨one, by omega⟩

/-- `f` calls are not enough for more chunks than `f - 1` trees hold, the first of depth `d`. -/
theorem out_of_fuel (hp : HashPairs) (f : Nat) : ∀ (r : Reader) (n : UInt64) (d : Nat),
    2 ^ (d + 2 * f) < 4 * (3 * n.toNat + 2 ^ d) →
    Reader.progressiveRootFuel hp f r n d = none := by
  induction f with
  | zero => intros; rfl
  | succ f ih =>
    intro r n d lt
    have pow : 2 ^ (d + 2 * (f + 1)) = 4 * 2 ^ (d + 2 * f) := by
      rw [show d + 2 * (f + 1) = d + 2 * f + 2 by omega, Nat.pow_add]
      omega
    have le : 2 ^ d ≤ 2 ^ (d + 2 * f) := Nat.pow_le_pow_right (by decide) (by omega)
    have nonzero : n ≠ 0 := by
      rintro rfl
      have : (0 : UInt64).toNat = 0 := rfl
      omega
    obtain ⟨small, fits⟩ := size_le n d
    have rest (r' : Reader) :
        Reader.progressiveRootFuel hp f r' (n - min n (shl 1 d)) (d + 2) = none := by
      apply ih
      rw [show d + 2 + 2 * f = d + 2 * (f + 1) by omega, pow,
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr fits),
        show 2 ^ (d + 2) = 4 * 2 ^ d by rw [Nat.pow_add]; omega]
      omega
    rw [Reader.progressiveRootFuel, ite_eq_right nonzero]
    refine Option.bind_eq_none_iff.mpr fun left _ => Option.bind_eq_none_iff.mpr fun right run => ?_
    rw [rest] at run
    cases run

theorem exists_bytes (n : Nat) : ∃ b : List UInt8, b.length = n :=
  ⟨List.replicate n 0, List.length_replicate⟩

theorem not_ProgressiveByteList (hp : HashPairs) : ¬ Claims.ProgressiveByteList hp := by
  intro claim
  obtain ⟨b, length⟩ := exists_bytes (2 ^ 64 - 1)
  obtain ⟨v, called, _⟩ := claim [b] (by simp [length])
  have count : totalLen maxUint64 [b] = (0xffffffffffffffff, none) := by
    rw [totalLen, totalLenFrom, totalLenFrom, length]
    rfl
  have chunks : chunkCount 0xffffffffffffffff chunkSize.toUInt64 = some 461168601842738791 := by
    decide
  rw [Model.ProgressiveByteList, count] at called
  simp only [chunks, Option.bind_eq_bind, Option.bind_some, Reader.progressiveRoot] at called
  rw [out_of_fuel hp 31 _ _ 0 (by decide)] at called
  cases called

#print axioms not_ProgressiveByteList
