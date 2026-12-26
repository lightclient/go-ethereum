import Janus
import FvSsz2.Model.Tree

/-!
# `bits.Len64` three ways

`FvSsz2.Model.len64` counts the bits of a word by shifting it right until it is zero; the
compiler turns `bits.Len64` into `BSR`, whose result Janus states with `clzNat`. Both are
`bitLen`, the logarithm plus one.
-/

namespace FvSsz2Machine

open Janus.Arm64 (clzNat)
open FvSsz2.Model

/-- The number of bits needed to write `x`: 0 for 0, else `⌊log₂ x⌋ + 1`. -/
def bitLen (x : Nat) : Nat := if x = 0 then 0 else Nat.log2 x + 1

/-- Halving a nonzero number removes one bit. -/
theorem bitLen_half {x : Nat} (h : x ≠ 0) : bitLen x = bitLen (x / 2) + 1 := by
  unfold bitLen
  rw [ite_eq_right h, Nat.log2_def x]
  by_cases h2 : 2 ≤ x
  · rw [ite_eq_left h2, ite_eq_right (by omega)]
  · have h1 : x = 1 := by omega
    subst h1
    simp

/-- The loop of `Model.len64` adds the bit length of what is left. -/
theorem len64_go (fuel : Nat) (x : UInt64) (n : Nat) (h : x.toNat < 2 ^ fuel) :
    len64.go fuel x n = n + bitLen x.toNat := by
  induction fuel generalizing x n with
  | zero =>
    have h0 : x.toNat = 0 := by simpa using h
    simp [len64.go, bitLen, h0]
  | succ fuel ih =>
    unfold len64.go
    by_cases hx : x = 0
    · subst hx
      simp [bitLen]
    · have hx' : x.toNat ≠ 0 := fun e => hx (UInt64.toNat_inj.1 (by simpa using e))
      have hs : (x >>> 1).toNat = x.toNat / 2 := by
        simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      rw [ite_eq_right (by simpa using hx),
        ih (x >>> 1) (n + 1) (by rw [hs, Nat.pow_succ] at *; omega), hs, bitLen_half hx']
      omega

/-- `Model.len64` is the bit length. -/
theorem len64_eq (x : UInt64) : len64 x = bitLen x.toNat := by
  have h := len64_go 64 x 0 (by have := x.toNat_lt; simpa using this)
  simpa [len64] using h

/-- The leading zeros of a nonzero `n`-bit value, by its logarithm. -/
theorem clz_log2 : ∀ (n x : Nat), x < 2 ^ n → 0 < x →
    Nat.log2 x < n ∧ clzNat n x = n - 1 - Nat.log2 x
  | 0, x, hx, h0 => by simp at hx; omega
  | n + 1, x, hx, h0 => by
    by_cases hb : x.testBit n = true
    · have h1 : 2 ^ n ≤ x := Nat.ge_two_pow_of_testBit hb
      have hl : Nat.log2 x = n := by
        have a := (Nat.le_log2 (n := x) (k := n) (by omega)).2 h1
        have b := (Nat.log2_lt (n := x) (k := n + 1) (by omega)).2 hx
        omega
      simp [clzNat, hb, hl]
    · have h2 : x < 2 ^ n := by
        refine Classical.byContradiction fun hc => hb ?_
        have hd : x / 2 ^ n = 1 := by
          have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
          have hd1 : 1 ≤ x / 2 ^ n := (Nat.le_div_iff_mul_le hpos).2 (by omega)
          have hd2 : x / 2 ^ n < 2 :=
            (Nat.div_lt_iff_lt_mul hpos).2 (by rw [Nat.pow_succ] at hx; omega)
          omega
        simp [Nat.testBit_eq_decide_div_mod_eq, hd]
      obtain ⟨h3, h4⟩ := clz_log2 n x h2 h0
      simp [clzNat, hb, h4]
      omega

/-- `Model.treeDepth` as arithmetic. -/
theorem treeDepth_eq (x : UInt64) :
    treeDepth x = if x.toNat = 0 then 0 else bitLen (x.toNat - 1) := by
  unfold treeDepth
  by_cases hx : x = 0
  · subst hx; simp
  · have hx' : x.toNat ≠ 0 := fun e => hx (UInt64.toNat_inj.1 (by simpa using e))
    have hlt := x.toNat_lt
    rw [ite_eq_right hx, ite_eq_right hx', len64_eq]
    congr 1
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]
    simp

end FvSsz2Machine
