import FvSsz2.Proofs.Reader.Binary

/-!
# `Proofs.Reader.Progressive`: `progressiveRoot` of `reader`

`progressiveRoot(n, 2 * level)` is the progressive tree of EIP-7916 over the next `n` chunks, from a
level on: the binary tree over the first `4 ^ level` of them, and the progressive tree over the
others from the next level on.
-/

namespace FvSsz2.Proofs.Reader

open EthLib.Serialization.Ssz
open Model (Root Reader HashPairs)

/-- The binary tree of a level of a progressive tree has the depth that `progressiveRoot` passes. -/
theorem depthFor_four_pow (level : Nat) : depthFor (4 ^ level) = 2 * level := by
  rw [show 4 = 2 ^ 2 from rfl, ← Nat.pow_mul, depthFor_pow]

/-- The root of a progressive tree over chunks of a byte string, from a level on. -/
theorem progressiveRoot_chunks {n : Nat} (hn : 0 < n) (b : List UInt8) (level : Nat) :
    progressiveRoot Model.hash Root.zero (chunks n b) level =
      Model.hash
        (subtreeRoot Model.hash (2 * level)
          (padded Root.zero (chunks (min n (4 ^ level)) b).toArray))
        (progressiveRoot Model.hash Root.zero
          (chunks (n - min n (4 ^ level)) (b.drop (40 * min n (4 ^ level)))) (level + 1)) := by
  rw [progressiveRoot_unfold, ite_eq_right, depthFor_four_pow, chunks_take, chunks_drop]
  rw [List.isEmpty_iff_length_eq_zero, chunks_length]
  omega

/-- `progressiveRoot(n, 2 * level)` returns the root of the progressive tree over the next `n`
chunks, from a level on, and does not panic, if the trees up to a depth of 60 have room for them. -/
theorem progressiveRootFuel_eq (lawful : Claims.EnvLawful Model.rootEnv) {hp : HashPairs}
    (hhp : Claims.HashPairsCorrect hp) (binaryTree : Claims.BinaryTree) (fuel : Nat) {r : Reader}
    {b : List UInt8} (h : Holds r b) {n : UInt64} {level : Nat} (hlevel : level ≤ 31)
    (hfuel : 32 ≤ fuel + level) (hroom : 3 * n.toNat + 4 ^ level ≤ 4 ^ 31) :
    ∃ r', Reader.progressiveRootFuel hp fuel r n (2 * level) =
        some (r', progressiveRoot Model.hash Root.zero (chunks n.toNat b) level) ∧
      Holds r' (b.drop (40 * n.toNat)) := by
  induction fuel generalizing r b n level with
  | zero => omega
  | succ fuel ih =>
    rw [Reader.progressiveRootFuel]
    by_cases hzero : n = 0
    · subst hzero
      exact ⟨r, by rw [ite_eq_left rfl, progressiveRoot_unfold]; rfl, by simpa using h⟩
    have hpos := toNat_pos hzero
    have hlt : level < 31 := (Nat.pow_lt_pow_iff_right (a := 4) (by decide)).mp (by omega)
    have hwidth : 2 ^ (2 * level) = 4 ^ level := Nat.pow_mul ..
    have hstep : 4 ^ (level + 1) = 4 * 4 ^ level := Nat.pow_succ'
    have hnext : 4 ^ (level + 1) ≤ 4 ^ 31 := Nat.pow_le_pow_right (by decide) hlt
    have hsize := min_shl_toNat n (d := 2 * level) (by omega)
    have hrest := sub_min_shl_toNat n (d := 2 * level) (by omega)
    rw [hwidth] at hsize hrest
    obtain ⟨r₁, hleft, h₁⟩ := binaryRoot_eq lawful hhp binaryTree h
      (n := min n (Model.shl 1 (2 * level))) (depth := 2 * level) (by omega) (by omega) (by omega)
    obtain ⟨r₂, hright, h₂⟩ := ih h₁ (n := n - min n (Model.shl 1 (2 * level)))
      (level := level + 1) hlt (by omega) (by omega)
    rw [hsize] at hleft
    rw [hrest, hsize] at hright
    rw [hrest, hsize, List.drop_drop, ← Nat.mul_add,
      Nat.add_sub_cancel' (Nat.min_le_left _ _)] at h₂
    refine ⟨r₂, ?_, h₂⟩
    rw [ite_eq_right hzero, progressiveRoot_chunks hpos]
    simp only [Option.bind_eq_bind, hleft, Option.bind_some, ← Nat.mul_succ, Nat.succ_eq_add_one,
      hright]

/-- `progressiveRoot(n, 0)` returns `merkleize_progressive` of the next `n` chunks, and does not
panic, for fewer than `2 ^ 60` chunks. -/
theorem progressiveRoot_eq (lawful : Claims.EnvLawful Model.rootEnv) {hp : HashPairs}
    (hhp : Claims.HashPairsCorrect hp) (binaryTree : Claims.BinaryTree) {r : Reader}
    {b : List UInt8} (h : Holds r b) {n : UInt64} (hn : n.toNat < 2 ^ 60) :
    ∃ r', r.progressiveRoot hp n 0 =
        some (r', progressiveRoot Model.hash Root.zero (chunks n.toNat b)) ∧
      Holds r' (b.drop (40 * n.toNat)) :=
  progressiveRootFuel_eq lawful hhp binaryTree 36 h (level := 0) (by omega) (by omega) (by omega)

end FvSsz2.Proofs.Reader
