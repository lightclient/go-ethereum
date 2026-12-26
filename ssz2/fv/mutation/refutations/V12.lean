import FvSsz2.Claims

/-! `ProgressiveByteList` of parts of `2 ^ 64 - 1` and 5 bytes is `ErrLimit`. The sum of the mutant is
4, and it returns a root. -/

open FvSsz2 FvSsz2.Model

theorem exists_bytes (n : Nat) : ∃ b : List UInt8, b.length = n :=
  ⟨List.replicate n 0, List.length_replicate⟩

theorem not_ProgressiveByteList (hp : HashPairs) : ¬ Claims.ProgressiveByteList hp := by
  intro claim
  obtain ⟨b, length⟩ := exists_bytes (2 ^ 64 - 1)
  obtain ⟨c, five⟩ := exists_bytes 5
  obtain ⟨v, called, result⟩ := claim [b, c] (by simp [length, five])
  have count : totalLen maxUint64 [b, c] = (4, none) := by
    rw [totalLen, totalLenFrom, totalLenFrom, totalLenFrom, length, five]
    rfl
  rw [Model.ProgressiveByteList, count] at called
  rw [ite_eq_left (by simp [length, five])] at result
  subst result
  obtain ⟨chunks, _, rest⟩ := Option.bind_eq_some_iff.mp called
  obtain ⟨⟨_, root⟩, _, last⟩ := Option.bind_eq_some_iff.mp rest
  exact nomatch (show none = some Err.limit from congrArg Value.err (Option.some.inj last))

#print axioms not_ProgressiveByteList
