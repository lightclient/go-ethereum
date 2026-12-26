import FvSsz2.Claims

/-! `ProgressiveByteList` of `2 ^ 64 - 1` bytes has a root. The mutant returns `ErrLimit`. -/

open FvSsz2 FvSsz2.Model

theorem exists_bytes (n : Nat) : ∃ b : List UInt8, b.length = n :=
  ⟨List.replicate n 0, List.length_replicate⟩

theorem not_ProgressiveByteList (hp : HashPairs) : ¬ Claims.ProgressiveByteList hp := by
  intro claim
  obtain ⟨b, length⟩ := exists_bytes (2 ^ 64 - 1)
  obtain ⟨v, called, result⟩ := claim [b] (by simp [length])
  have count : totalLen maxUint64 [b] = (0, some .limit) := by
    rw [totalLen, totalLenFrom, length]
    rfl
  rw [Model.ProgressiveByteList, count] at called
  rw [ite_eq_right (by simp [length])] at result
  obtain ⟨root, rfl, _⟩ := result
  exact nomatch (show some Err.limit = none from congrArg Value.err (Option.some.inj called))

#print axioms not_ProgressiveByteList
