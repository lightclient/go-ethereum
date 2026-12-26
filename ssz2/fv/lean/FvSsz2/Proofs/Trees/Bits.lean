import FvSsz2.Model.Basic

/-!
# `Proofs.Trees.Bits`: the `uint64` operators of `tree.go` as arithmetic on `Nat`

`tree[S]` reads its count bit by bit: `c&1 == 1`, `c >>= 1`, `count >> depth`, `1 << depth`,
`bits.TrailingZeros64(count)` and `count &= count - 1`. This module says what each of them is for
the number `count.toNat`, and counts the set bits of a number (`popCount`), which is the number of
nodes that a binary tree keeps.
-/

namespace FvSsz2.Proofs.Trees

open Model (shr shl trailingZeros64)

/-! ## Induction over binary digits -/

/-- Induction over the binary digits of a number, the lowest first. -/
theorem binary_induction {P : Nat → Prop} (zero : P 0) (even : ∀ m, P m → P (2 * m))
    (odd : ∀ m, P m → P (2 * m + 1)) (n : Nat) : P n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · by_cases hn : n = 0
      · subst hn; exact zero
      · have step := even (n / 2) (ih _ (by omega))
        rwa [show 2 * (n / 2) = n by omega] at step
    · have step := odd (n / 2) (ih _ (by omega))
      rwa [show 2 * (n / 2) + 1 = n by omega] at step

/-- `2 ^ (k + 1)` is twice `2 ^ k`, in the form that `omega` uses. -/
theorem two_pow_succ (k : Nat) : 2 ^ (k + 1) = 2 * 2 ^ k := by
  rw [Nat.pow_succ, Nat.mul_comm]

/-! ## The number of set bits -/

/-- The number of set bits of `n`. -/
def popCount (n : Nat) : Nat :=
  if n = 0 then 0 else popCount (n / 2) + n % 2
termination_by n
decreasing_by omega

/-- Zero has no set bit. -/
@[simp] theorem popCount_zero : popCount 0 = 0 := by
  rw [popCount, ite_eq_left rfl]

/-- Appending a zero digit adds no set bit. -/
theorem popCount_double (m : Nat) : popCount (2 * m) = popCount m := by
  by_cases h : m = 0
  · subst h; rfl
  · rw [popCount, ite_eq_right (by omega), show 2 * m / 2 = m by omega, show 2 * m % 2 = 0 by omega,
      Nat.add_zero]

/-- Appending a one digit adds a set bit. -/
theorem popCount_double_succ (m : Nat) : popCount (2 * m + 1) = popCount m + 1 := by
  rw [popCount, ite_eq_right (by omega), show (2 * m + 1) / 2 = m by omega,
    show (2 * m + 1) % 2 = 1 by omega]

/-- One has one set bit. -/
theorem popCount_one : popCount 1 = 1 := by
  have h := popCount_double_succ 0
  rwa [popCount_zero] at h

/-- A number below `2 ^ k` has at most `k` set bits. -/
theorem popCount_le {n : Nat} : ∀ {k : Nat}, n < 2 ^ k → popCount n ≤ k := by
  induction n using binary_induction with
  | zero => intro k _; simp
  | even m ih =>
    intro k h
    cases k with
    | zero => rw [show m = 0 by simp at h; omega]; simp
    | succ k =>
      rw [popCount_double]
      have := @ih k (by rw [two_pow_succ] at h; omega)
      omega
  | odd m ih =>
    intro k h
    cases k with
    | zero => simp at h
    | succ k =>
      rw [popCount_double_succ]
      have := @ih k (by rw [two_pow_succ] at h; omega)
      omega

/-- A number below `2 ^ k - 1` has fewer than `k` set bits. -/
theorem popCount_lt {n : Nat} : ∀ {k : Nat}, n + 1 < 2 ^ k → popCount n < k := by
  induction n using binary_induction with
  | zero =>
    intro k h
    cases k with
    | zero => simp at h
    | succ k => simp
  | even m _ =>
    intro k h
    cases k with
    | zero => simp at h
    | succ k =>
      rw [popCount_double]
      have := @popCount_le m k (by rw [two_pow_succ] at h; omega)
      omega
  | odd m ih =>
    intro k h
    cases k with
    | zero => simp at h
    | succ k =>
      rw [popCount_double_succ]
      have := @ih k (by rw [two_pow_succ] at h; omega)
      omega

/-- `2 ^ k - 1` has `k` set bits. -/
theorem popCount_two_pow_sub_one (k : Nat) : popCount (2 ^ k - 1) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have pos := Nat.two_pow_pos k
    rw [show 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 by rw [two_pow_succ]; omega,
      popCount_double_succ, ih]

/-- Zero digits at the end add no set bit. -/
theorem popCount_mul_two_pow (c l : Nat) : popCount (c * 2 ^ l) = popCount c := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [show c * 2 ^ (l + 1) = 2 * (c * 2 ^ l) by rw [two_pow_succ, Nat.mul_left_comm],
      popCount_double, ih]

/-- A number that is not zero has a set bit. -/
theorem popCount_pos {n : Nat} : n ≠ 0 → 0 < popCount n := by
  induction n using binary_induction with
  | zero => intro h; exact absurd rfl h
  | even m ih => intro h; rw [popCount_double]; exact ih (by omega)
  | odd m _ => intro _; rw [popCount_double_succ]; omega

/-! ## Shifts -/

/-- Go `x >> n` divides by `2 ^ n`. -/
theorem toNat_shr (x : UInt64) (n : Nat) : (shr x n).toNat = x.toNat / 2 ^ n := by
  unfold shr
  split
  · rename_i h
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt h]
  · rename_i h
    have big : x.toNat < 2 ^ n :=
      Nat.lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.div_eq_of_lt big]
    rfl

/-- Go `1 << n` is `2 ^ n` for a count below 64. -/
theorem toNat_shl_one {n : Nat} (h : n < 64) : (shl 1 n).toNat = 2 ^ n := by
  unfold shl
  have lt : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) h
  rw [ite_eq_left h, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt h,
    show (1 : UInt64).toNat = 1 from rfl, Nat.one_shiftLeft,
    Nat.mod_eq_of_lt lt]

/-- `c >>= 1` halves the number. -/
theorem toNat_shiftRight_one (c : UInt64) : (c >>> 1).toNat = c.toNat / 2 := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rfl

/-- `c&1 == 1` says that the number is odd. -/
theorem and_one_beq_one (c : UInt64) : (c &&& 1 == 1) = decide (c.toNat % 2 = 1) := by
  have h : (c &&& 1).toNat = c.toNat % 2 := by
    rw [UInt64.toNat_and, show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod]
  by_cases odd : c.toNat % 2 = 1
  · rw [decide_eq_true odd, beq_iff_eq, ← UInt64.toNat_inj, h, odd]
    rfl
  · rw [decide_eq_false odd]
    apply Bool.eq_false_iff.mpr
    intro eq
    rw [beq_iff_eq, ← UInt64.toNat_inj, h] at eq
    exact odd eq

/-- A count of zero is the number zero. -/
theorem toNat_eq_zero (c : UInt64) : c.toNat = 0 ↔ c = 0 :=
  UInt64.toNat_inj (b := 0)

/-! ## The lowest set bit -/

/-- Clearing the lowest set bit of an odd multiple of `2 ^ z`, on numbers. -/
theorem and_pred (m z : Nat) :
    (2 * m + 1) * 2 ^ z &&& ((2 * m + 1) * 2 ^ z - 1) = 2 * m * 2 ^ z := by
  induction z with
  | zero =>
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases i with
    | zero => simp
    | succ i =>
      simp only [Nat.pow_zero, Nat.mul_one, Nat.add_sub_cancel, Nat.testBit_add_one]
      rw [show (2 * m + 1) / 2 = m by omega, show 2 * m / 2 = m by omega, Bool.and_self]
  | succ z ih =>
    have pos := Nat.two_pow_pos z
    have one : 1 ≤ (2 * m + 1) * 2 ^ z := Nat.mul_pos (by omega) pos
    rw [show (2 * m + 1) * 2 ^ (z + 1) = 2 * ((2 * m + 1) * 2 ^ z) by
        rw [two_pow_succ, Nat.mul_left_comm],
      show 2 * m * 2 ^ (z + 1) = 2 * (2 * m * 2 ^ z) by rw [two_pow_succ, Nat.mul_left_comm],
      ← ih]
    generalize (2 * m + 1) * 2 ^ z = x at one
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.testBit_add_one, Nat.testBit_add_one, Nat.testBit_add_one,
        show 2 * x / 2 = x by omega, show (2 * x - 1) / 2 = x - 1 by omega,
        show 2 * (x &&& (x - 1)) / 2 = x &&& (x - 1) by omega, Nat.testBit_and]

/-- `bits.TrailingZeros64(x)`, from `n` zeros counted so far: a number that is not zero is an odd
multiple of two to the power of the zeros that are left. -/
theorem trailingZeros64_go (fuel : Nat) : ∀ (x : UInt64) (n : Nat),
    x.toNat ≠ 0 → x.toNat < 2 ^ fuel →
    ∃ m z, trailingZeros64.go fuel x n = n + z ∧ x.toNat = (2 * m + 1) * 2 ^ z := by
  induction fuel with
  | zero => intro x n h lt; simp at lt; omega
  | succ fuel ih =>
    intro x n h lt
    unfold trailingZeros64.go
    rw [and_one_beq_one]
    by_cases odd : x.toNat % 2 = 1
    · refine ⟨x.toNat / 2, 0, ?_, ?_⟩
      · simp [odd]
      · omega
    · rw [two_pow_succ] at lt
      obtain ⟨m, z, eq, val⟩ := ih (x >>> 1) (n + 1)
        (by rw [toNat_shiftRight_one]; omega) (by rw [toNat_shiftRight_one]; omega)
      refine ⟨m, z + 1, ?_, ?_⟩
      · simp only [odd, decide_false, Bool.false_eq_true, ↓reduceIte, eq]
        omega
      · rw [toNat_shiftRight_one] at val
        rw [two_pow_succ, Nat.mul_left_comm, ← val]
        omega

/-- `bits.TrailingZeros64(x)` for `x != 0`: `x` is an odd multiple of two to that power. -/
theorem trailingZeros64_spec {x : UInt64} (h : x ≠ 0) :
    ∃ m, x.toNat = (2 * m + 1) * 2 ^ trailingZeros64 x := by
  obtain ⟨m, z, eq, val⟩ := trailingZeros64_go 64 x 0
    (fun zero => h ((toNat_eq_zero x).mp zero)) x.toNat_lt
  refine ⟨m, ?_⟩
  rw [trailingZeros64, eq, Nat.zero_add]
  exact val

/-- An odd multiple of `2 ^ z` below `2 ^ 64` has `z < 64`. -/
theorem lt_of_odd_mul {m z k : Nat} (h : (2 * m + 1) * 2 ^ z < 2 ^ k) : z < k := by
  apply Decidable.byContradiction
  intro ge
  have le : 2 ^ k ≤ 2 ^ z := Nat.pow_le_pow_right (by omega) (by omega)
  have : 2 ^ z ≤ (2 * m + 1) * 2 ^ z := Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- An odd multiple of `2 ^ z` that is at most `2 ^ k`: `z` is at most `k`, and the odd factor at
most `2 ^ (k - z)`. -/
theorem odd_mul_le {m z k : Nat} (h : (2 * m + 1) * 2 ^ z ≤ 2 ^ k) :
    z ≤ k ∧ 2 * m + 1 ≤ 2 ^ (k - z) := by
  have le : z ≤ k := by
    apply Decidable.byContradiction
    intro gt
    have lt : 2 ^ k < 2 ^ z := Nat.pow_lt_pow_right (by omega) (by omega)
    have : 2 ^ z ≤ (2 * m + 1) * 2 ^ z := Nat.le_mul_of_pos_left _ (by omega)
    omega
  rw [← Nat.pow_sub_mul_pow 2 le] at h
  exact ⟨le, Nat.le_of_mul_le_mul_right h (Nat.two_pow_pos z)⟩

/-- `count &= count - 1` clears the lowest set bit. -/
theorem toNat_and_pred {x : UInt64} {m z : Nat} (h : x.toNat = (2 * m + 1) * 2 ^ z) :
    (x &&& (x - 1)).toNat = 2 * m * 2 ^ z := by
  have pos : 0 < (2 * m + 1) * 2 ^ z := Nat.mul_pos (by omega) (Nat.two_pow_pos z)
  have one : (1 : UInt64) ≤ x := by
    rw [UInt64.le_iff_toNat_le, show (1 : UInt64).toNat = 1 from rfl]
    omega
  rw [UInt64.toNat_and, UInt64.toNat_sub_of_le _ _ one, show (1 : UInt64).toNat = 1 from rfl, h,
    and_pred]

/-- `count>>level - 1` for the level of the lowest set bit: the bits above it. -/
theorem toNat_shr_pred {x : UInt64} {m z : Nat} (h : x.toNat = (2 * m + 1) * 2 ^ z) :
    (shr x z - 1).toNat = 2 * m := by
  have val : (shr x z).toNat = 2 * m + 1 := by
    rw [toNat_shr, h, Nat.mul_div_cancel _ (Nat.two_pow_pos z)]
  have one : (1 : UInt64) ≤ shr x z := by
    rw [UInt64.le_iff_toNat_le, show (1 : UInt64).toNat = 1 from rfl]
    omega
  rw [UInt64.toNat_sub_of_le _ _ one, val]
  rfl

/-- `t.count += 1 << depth` adds `2 ^ depth` if the sum is below `2 ^ 64`. -/
theorem toNat_add_shl_one {x : UInt64} {d : Nat} (h : x.toNat + 2 ^ d < 2 ^ 64) :
    (x + shl 1 d).toNat = x.toNat + 2 ^ d := by
  have small : d < 64 := by
    apply Decidable.byContradiction
    intro ge
    have le : 2 ^ 64 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [UInt64.toNat_add, toNat_shl_one small, Nat.mod_eq_of_lt h]

end FvSsz2.Proofs.Trees
