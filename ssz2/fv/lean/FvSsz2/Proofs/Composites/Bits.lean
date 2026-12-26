import FvSsz2.Claims

/-! # Bit masks and zero-padded chunks -/

namespace FvSsz2.Proofs.Composites

open Model

/-- Within a word, OR with a shifted one sets just the selected bit. -/
theorem testBit_set (x i : Nat) {j width : Nat} (hj : j < width) :
    (x ||| ((1 <<< i) % 2 ^ width)).testBit j = (x.testBit j || decide (i = j)) := by
  rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.one_shiftLeft, Nat.testBit_two_pow,
    decide_eq_true hj, Bool.true_and]

/-- Reading the low bit of a shifted number tests the bit at the shift count. -/
theorem readBit (x i : Nat) : decide (x >>> i &&& 1 = 1) = x.testBit i := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]

/-- Pointwise agreement with bytes, defaulting to zero, identifies a right-padded chunk. -/
theorem padRight_eq (bytes : Spec.Bytes) (r : Root) (hlen : bytes.length ≤ 40)
    (h : ∀ (j : Nat) (hj : j < 40), (bytes[j]?).getD (0 : UInt8) = r[j]) :
    Spec.padRight 40 bytes = r.toList := by
  unfold Spec.padRight
  apply List.ext_getElem (by
    simp only [List.length_append, List.length_replicate, Vector.length_toList]
    omega)
  intro j _ hj
  rw [Vector.getElem_toList, ← h j (by simpa using hj)]
  by_cases hj' : j < bytes.length
  · rw [List.getElem_append_left hj', List.getElem?_eq_getElem hj']; rfl
  · rw [List.getElem_append_right (Nat.le_of_not_gt hj'), List.getElem_replicate,
      List.getElem?_eq_none (Nat.le_of_not_gt hj')]; rfl

end FvSsz2.Proofs.Composites
