import FvSsz2.Proofs.Bridge

/-!
# `Proofs.Reader.Numbers`: lengths, numbers of chunks and sizes of trees

The numbers that the functions for bytes compute as `uint64`, as natural numbers: `min` and shifts,
`chunkCount`, which divides and rounds up, and `totalLen`, which adds the lengths of the parts of a
byte string without overflow.
-/

namespace FvSsz2.Proofs.Reader

/-! ## `uint64` -/

/-- A `uint64` other than zero is positive as a natural number. -/
theorem toNat_pos {n : UInt64} (h : n ≠ 0) : 0 < n.toNat :=
  Nat.pos_of_ne_zero fun hz => h (UInt64.toNat_inj.mp hz)

/-- `min` of two `uint64`. -/
theorem min_toNat (a b : UInt64) : (min a b).toNat = min a.toNat b.toNat := by
  rw [show min a b = if a ≤ b then a else b from rfl]
  by_cases h : a ≤ b
  · rw [ite_eq_left h, Nat.min_eq_left (UInt64.le_iff_toNat_le.mp h)]
  · rw [ite_eq_right h, Nat.min_eq_right]
    exact Nat.le_of_not_le (mt UInt64.le_iff_toNat_le.mpr h)

/-- `1 << d` for `d < 64`. -/
theorem shl_one_toNat {d : Nat} (h : d < 64) : (Model.shl 1 d).toNat = 2 ^ d := by
  have hd : d.toUInt64.toNat % 64 = d := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (Nat.lt_trans h (by decide)), Nat.mod_eq_of_lt h]
  rw [Model.shl, ite_eq_left h, UInt64.toNat_shiftLeft, hd, UInt64.toNat_one, Nat.shiftLeft_eq,
    Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)]

/-- `min(n, 1<<d)` for `d < 64`. -/
theorem min_shl_toNat (n : UInt64) {d : Nat} (h : d < 64) :
    (min n (Model.shl 1 d)).toNat = min n.toNat (2 ^ d) := by
  rw [min_toNat, shl_one_toNat h]

/-- `n - min(n, 1<<d)` for `d < 64`. -/
theorem sub_min_shl_toNat (n : UInt64) {d : Nat} (h : d < 64) :
    (n - min n (Model.shl 1 d)).toNat = n.toNat - min n.toNat (2 ^ d) := by
  have hmin := min_shl_toNat n h
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hmin]

/-- `uint64(len(x))` for a slice that Go can hold. -/
theorem length_toNat {n : Nat} (h : n < 2 ^ 64) : n.toUInt64.toNat = n := by
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' h]

/-- `uint64(len(x)) != n` for a slice that Go can hold. -/
theorem length_ne_iff {n : Nat} (h : n < 2 ^ 64) (m : UInt64) :
    n.toUInt64 ≠ m ↔ n ≠ m.toNat := by
  rw [ne_eq, ne_eq, ← UInt64.toNat_inj, length_toNat h]

/-! ## `chunkCount` -/

/-- A quotient that is rounded up is at most the dividend. -/
theorem ceilDiv_le (n : Nat) {k : Nat} (hk : 0 < k) : n.ceilDiv k ≤ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rw [Nat.ceilDiv]
  refine Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul ?_)
  rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.add_mul]
  omega

/-- A quotient that is rounded up grows with the dividend. -/
theorem ceilDiv_mono {m n : Nat} (h : m ≤ n) (k : Nat) : m.ceilDiv k ≤ n.ceilDiv k :=
  Nat.div_le_div_right (by omega)

/-- `chunkCount(n, perChunk)` neither panics nor overflows for a `perChunk` other than zero. -/
theorem chunkCount_some (chunkCount : Claims.ChunkCount) (n : UInt64) {perChunk : UInt64}
    (h : perChunk ≠ 0) :
    ∃ count, Model.chunkCount n perChunk = some count ∧
      count.toNat = n.toNat.ceilDiv perChunk.toNat :=
  ⟨_, by rw [chunkCount, ite_eq_right h],
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (ceilDiv_le _ (toNat_pos h)) n.toNat_lt)⟩

/-- `chunkCount(n, chunkSize)`: the number of chunks for `n` bytes. -/
theorem chunkCount_bytes (chunkCount : Claims.ChunkCount) (n : UInt64) :
    ∃ count, Model.chunkCount n Model.chunkSize.toUInt64 = some count ∧
      count.toNat = n.toNat.ceilDiv 40 :=
  chunkCount_some chunkCount n (by decide)

/-- `chunkCount(n, bitsPerChunk)`: the number of chunks for `n` bits. -/
theorem chunkCount_bits (chunkCount : Claims.ChunkCount) (n : UInt64) :
    ∃ count, Model.chunkCount n Model.bitsPerChunk.toUInt64 = some count ∧
      count.toNat = n.toNat.ceilDiv 320 :=
  chunkCount_some chunkCount n (by decide)

/-! ## `totalLen` -/

/-- `totalLen`, from a count of `n` on: the number of all elements, or `ErrLimit` if there are more
than the limit. -/
theorem totalLenFrom_eq {T : Type} (limit : UInt64) (parts : List (List T)) (n : UInt64)
    (hparts : ∀ part ∈ parts, part.length < 2 ^ 64) (hn : n ≤ limit) :
    Model.totalLenFrom limit parts n =
      if limit.toNat < n.toNat + parts.flatten.length then (0, some .limit)
      else (UInt64.ofNat (n.toNat + parts.flatten.length), none) := by
  have hle := UInt64.le_iff_toNat_le.mp hn
  induction parts generalizing n with
  | nil =>
    rw [List.flatten_nil, List.length_nil, Nat.add_zero, ite_eq_right (Nat.not_lt.mpr hle),
      UInt64.ofNat_toNat, Model.totalLenFrom]
  | cons part parts ih =>
    have hsize := length_toNat (hparts part List.mem_cons_self)
    have hleft := UInt64.toNat_sub_of_le _ _ hn
    have hlimit := limit.toNat_lt
    rw [Model.totalLenFrom, List.flatten_cons, List.length_append]
    by_cases hover : part.length.toUInt64 > limit - n
    · have := UInt64.lt_iff_toNat_lt.mp hover
      rw [ite_eq_left hover, ite_eq_left (by omega)]
    · have := mt UInt64.lt_iff_toNat_lt.mpr hover
      have hsum : (n + part.length.toUInt64).toNat = n.toNat + part.length := by
        rw [UInt64.toNat_add, hsize, Nat.mod_eq_of_lt (by omega)]
      have hsum_le : (n + part.length.toUInt64).toNat ≤ limit.toNat := by omega
      rw [ite_eq_right hover, ih _ (fun part h => hparts part (List.mem_cons_of_mem _ h))
        (UInt64.le_iff_toNat_le.mpr hsum_le) hsum_le, hsum, Nat.add_assoc]

/-- `totalLen` returns the number of the elements of all parts, or `ErrLimit` if there are more than
the limit. -/
theorem totalLen_eq {T : Type} (limit : UInt64) (parts : List (List T))
    (hparts : ∀ part ∈ parts, part.length < 2 ^ 64) :
    Model.totalLen limit parts =
      if limit.toNat < parts.flatten.length then (0, some .limit)
      else (UInt64.ofNat parts.flatten.length, none) := by
  rw [Model.totalLen, totalLenFrom_eq limit parts 0 hparts (UInt64.le_iff_toNat_le.mpr (by simp)),
    UInt64.toNat_zero, Nat.zero_add]

end FvSsz2.Proofs.Reader
