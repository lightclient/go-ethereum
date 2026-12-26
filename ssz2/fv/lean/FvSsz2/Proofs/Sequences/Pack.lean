import FvSsz2.Proofs.Sequences.Bytes

/-!
# `Sequences.Pack`: packing values one group at a time

`Spec.pack` and `Spec.groups` are closed forms. A sequence packs its elements in order, and adds a
chunk to its tree whenever a group is complete. `groups_append` and `packBytes_append` say what
one more group does to the closed forms.

`packBytes` is `Spec.pack` for values that are serialized already. It covers the basic types
(`pack_eq_packBytes`) and the roots of composite elements, which are chunks (`packBytes_one`).
-/

namespace FvSsz2.Proofs.Sequences

open Spec (Bytes groups padRight uintBytes)

variable {α β : Type}

/-! ## Quotients that are rounded up -/

/-- Whole groups only: the quotient is exact. -/
theorem ceilDiv_mul (q k : Nat) (hk : 0 < k) : (k * q).ceilDiv k = q := by
  rw [Nat.ceilDiv, show k * q + k - 1 = (k - 1) + k * q by omega, Nat.add_mul_div_left _ _ hk,
    Nat.div_eq_of_lt (by omega)]
  omega

/-- A last group that holds at least one element counts as a whole one. -/
theorem ceilDiv_mul_add (q k r : Nat) (hr : 0 < r) (hrk : r ≤ k) :
    (k * q + r).ceilDiv k = q + 1 := by
  rw [Nat.ceilDiv, show k * q + r + k - 1 = (r - 1) + k * (q + 1) by rw [Nat.mul_succ]; omega,
    Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]
  omega

/-- There are no more groups than elements. -/
theorem ceilDiv_le_self (n k : Nat) : n.ceilDiv k ≤ n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Nat.ceilDiv]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.ceilDiv, Nat.div_eq_of_lt (by omega)]
      omega
    · rw [Nat.ceilDiv, Nat.div_le_iff_le_mul_add_pred hk]
      have : 1 * n ≤ k * n := Nat.mul_le_mul_right n hk
      omega

/-- More elements do not give fewer groups. -/
theorem ceilDiv_le_ceilDiv {m n : Nat} (k : Nat) (h : m ≤ n) : m.ceilDiv k ≤ n.ceilDiv k :=
  Nat.div_le_div_right (by omega)

/-- Groups of one element are as many as the elements. -/
theorem ceilDiv_one (n : Nat) : n.ceilDiv 1 = n := by
  simp [Nat.ceilDiv]

/-! ## Groups -/

/-- No values give no group. -/
theorem groups_nil (k : Nat) : groups k ([] : List α) = [] := by
  have : (0 : Nat).ceilDiv k = 0 := Nat.le_zero.mp (ceilDiv_le_self 0 k)
  simp [groups, this]

/-- The number of groups. -/
theorem length_groups (k : Nat) (l : List α) : (groups k l).length = l.length.ceilDiv k := by
  simp [groups]

/-- Grouping commutes with a function on the elements. -/
theorem groups_map (f : α → β) (k : Nat) (l : List α) :
    groups k (l.map f) = (groups k l).map (List.map f) := by
  simp [groups, List.map_drop, List.map_take]

/-- After whole groups, up to `k` more elements are one more group. -/
theorem groups_append (k : Nat) (full group : List α) (hfull : k ∣ full.length)
    (hpos : 0 < group.length) (hk : group.length ≤ k) :
    groups k (full ++ group) = groups k full ++ [group] := by
  obtain ⟨q, hq⟩ := hfull
  simp only [groups, List.length_append, hq, ceilDiv_mul q k (by omega),
    ceilDiv_mul_add q k group.length hpos hk, List.range_succ, List.map_append, List.map_cons,
    List.map_nil]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hi : i < q := List.mem_range.mp hi
    have hle : i * k + k ≤ full.length := by
      rw [hq, ← Nat.succ_mul, Nat.mul_comm]
      exact Nat.mul_le_mul_left k hi
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
    rw [List.length_drop]
    omega
  · rw [List.drop_left' (by rw [hq, Nat.mul_comm]), List.take_of_length_le hk]

/-- Groups of one element are the elements. -/
theorem groups_one (l : List α) : groups 1 l = l.map fun x => [x] := by
  apply List.ext_getElem
  · simp [groups, ceilDiv_one]
  · intro i _ hi
    have hi : i < l.length := by simpa using hi
    simp only [groups, List.getElem_map, List.getElem_range, Nat.mul_one]
    rw [List.drop_eq_getElem_cons hi]
    rfl

/-! ## Chunks -/

/-- `Spec.pack` for values that are serialized already: groups of `k` values, each of them padded
to a chunk. -/
def packBytes (k : Nat) (data : List Bytes) : List Bytes :=
  (groups k data).map fun group => padRight 40 group.flatten

/-- `pack` of basic values is `packBytes` of what they serialize to. -/
theorem pack_eq_packBytes (size : Nat) (ns : List Nat) :
    Spec.pack size ns = packBytes (40 / size) (ns.map (uintBytes size)) := by
  simp only [Spec.pack, packBytes, groups_map, List.map_map, List.flatMap_def, Spec.bytesPerChunk]
  rfl

/-- The number of chunks. -/
theorem length_packBytes (k : Nat) (data : List Bytes) :
    (packBytes k data).length = data.length.ceilDiv k := by
  simp [packBytes, length_groups]

/-- No values give no chunk. -/
theorem packBytes_nil (k : Nat) : packBytes k [] = [] := by
  simp [packBytes, groups_nil]

/-- After whole chunks, up to `k` more values are one more chunk. -/
theorem packBytes_append (k : Nat) (full group : List Bytes) (hfull : k ∣ full.length)
    (hpos : 0 < group.length) (hk : group.length ≤ k) :
    packBytes k (full ++ group) = packBytes k full ++ [padRight 40 group.flatten] := by
  simp [packBytes, groups_append k full group hfull hpos hk]

/-- Values of 40 bytes are the chunks themselves. -/
theorem packBytes_one (data : List Bytes) (h : ∀ b ∈ data, b.length = 40) :
    packBytes 1 data = data := by
  simp only [packBytes, groups_one, List.map_map]
  conv => rhs; rw [← List.map_id data]
  apply List.map_congr_left
  intro b hb
  simp [padRight_full 40 b (h b hb)]

end FvSsz2.Proofs.Sequences
