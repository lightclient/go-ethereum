import FvSsz2.Claims

/-!
# `Proofs.Hash.Count`: `chunkCount` and `treeDepth` of `tree.go`
-/

namespace FvSsz2.Proofs.Hash

open EthLib.Serialization.Ssz (depthFor)

/-- The quotient rounded up is the quotient, plus one if there is a remainder. -/
theorem ceilDiv_eq (a b : Nat) (hb : 0 < b) :
    a.ceilDiv b = if a % b = 0 then a / b else a / b + 1 := by
  have hdiv := Nat.div_add_mod a b
  have hmod := Nat.mod_lt a hb
  unfold Nat.ceilDiv
  split
  · rw [show a + b - 1 = (b - 1) + b * (a / b) by omega, Nat.add_mul_div_left _ _ hb,
      Nat.div_eq_of_lt (by omega), Nat.zero_add]
  · rw [show a + b - 1 = (a % b - 1) + b * (a / b + 1) by rw [Nat.mul_add]; omega,
      Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-- `chunkCount` rounds the quotient up. -/
theorem chunkCount_correct : Claims.ChunkCount := by
  intro n perChunk
  unfold Model.chunkCount
  by_cases h0 : perChunk = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  · have hpos : 0 < perChunk.toNat :=
      Nat.pos_of_ne_zero fun h => h0 (UInt64.toNat_inj.mp h)
    have hmod : n % perChunk = 0 ↔ n.toNat % perChunk.toNat = 0 := by
      rw [← UInt64.toNat_inj, UInt64.toNat_mod]
      rfl
    have hdiv : UInt64.ofNat (n.toNat / perChunk.toNat) = n / perChunk := by
      rw [← UInt64.toNat_div, UInt64.ofNat_toNat]
    rw [ite_eq_right h0, ite_eq_right h0, ceilDiv_eq _ _ hpos]
    by_cases hm : n.toNat % perChunk.toNat = 0
    · rw [ite_eq_right (not_not_intro (hmod.mpr hm)), ite_eq_left hm, hdiv]
    · rw [ite_eq_left (fun h => hm (hmod.mp h)), ite_eq_right hm, UInt64.ofNat_add, hdiv]
      rfl

/-- The depth of a tree of `m + 1` leaves, for `m ≠ 0`, is one more than that of `m / 2 + 1`. -/
theorem depthFor_succ (m : Nat) (hm : m ≠ 0) : depthFor (m + 1) = depthFor (m / 2 + 1) + 1 := by
  rw [depthFor, ite_eq_right (by omega)]
  congr 2
  unfold Nat.ceilDiv
  omega

/-- The bit length of `x`, of at most `fuel` bits, is the depth of a tree of `x + 1` leaves. -/
theorem len64_go (fuel : Nat) (x : UInt64) (n : Nat) (h : x.toNat < 2 ^ fuel) :
    Model.len64.go fuel x n = n + depthFor (x.toNat + 1) := by
  induction fuel generalizing x n with
  | zero =>
    rw [Model.len64.go, show x.toNat = 0 by omega]
    simp [depthFor]
  | succ fuel ih =>
    have hhalf : (x >>> 1).toNat = x.toNat / 2 := by
      simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    rw [Model.len64.go]
    by_cases h0 : x = 0
    · subst h0
      simp [depthFor]
    · have hne : x.toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.mp h)
      rw [ite_eq_right (by simpa using h0), ih _ _ (by rw [hhalf]; omega), hhalf,
        depthFor_succ _ hne]
      omega

/-- `treeDepth` is the depth of the tree of the next power of two of leaves. -/
theorem treeDepth_correct : Claims.TreeDepth := by
  intro chunks
  unfold Model.treeDepth
  by_cases h0 : chunks = 0
  · subst h0
    simp [depthFor]
  · have hne : chunks.toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.mp h)
    have hone : (1 : UInt64) ≤ chunks := by
      rw [UInt64.le_iff_toNat_le]
      exact Nat.pos_of_ne_zero hne
    have hpred : (chunks - 1).toNat + 1 = chunks.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ hone]
      exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)
    rw [ite_eq_right h0, Model.len64, len64_go 64 _ _ (UInt64.toNat_lt _), hpred, Nat.zero_add]

end FvSsz2.Proofs.Hash
