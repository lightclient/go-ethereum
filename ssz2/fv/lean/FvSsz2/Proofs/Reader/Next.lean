import FvSsz2.Proofs.Reader.Chunks

/-!
# `Proofs.Reader.Next`: `next` of `reader`

A reader stands for the bytes that it has not consumed: the rest of the current part, and the parts
after it. `Holds r b` says that these are the bytes `b`, and that the offset of `r` is not past the
end of the current part, so that slicing it does not panic. `next` cuts the first 40 bytes off `b`.
-/

namespace FvSsz2.Proofs.Reader

open Model (Root Reader)

/-! ## The bytes of a reader -/

/-- `r.parts[r.index][r.offset:]`, the rest of the current part, or no bytes if there is none. -/
def part (r : Reader) : List UInt8 :=
  (r.parts.getD r.index []).drop r.offset

/-- The offset of the reader is in range, and `b` are the bytes that it has not consumed. -/
structure Holds (r : Reader) (b : List UInt8) : Prop where
  /-- The offset is not past the end of the current part, and zero if there is none. -/
  offset : r.offset ≤ (r.parts.getD r.index []).length
  /-- The current part from the offset on, and the parts after it. -/
  rest : (r.parts.drop r.index).flatten.drop r.offset = b

/-- A new reader holds the bytes of all parts. -/
theorem holds_new (parts : List (List UInt8)) : Holds ⟨parts, 0, 0⟩ parts.flatten :=
  ⟨Nat.zero_le _, rfl⟩

/-- A new reader for one part holds the bytes of the part. -/
theorem holds_single (b : List UInt8) : Holds ⟨[b], 0, 0⟩ b :=
  ⟨Nat.zero_le _, by simp⟩

/-- A reader that has a current part holds the rest of it, and the parts after it. -/
theorem Holds.eq_append {r : Reader} {b : List UInt8} (h : Holds r b)
    (hi : r.index < r.parts.length) :
    b = part r ++ (r.parts.drop (r.index + 1)).flatten := by
  have hget : r.parts.getD r.index [] = r.parts[r.index] := by
    simp [List.getD_eq_getElem?_getD, hi]
  have hoff := h.offset
  rw [part]
  rw [hget] at hoff ⊢
  rw [← h.rest, List.drop_eq_getElem_cons hi, List.flatten_cons, List.drop_append_of_le_length hoff]

/-- A reader that has no current part holds no bytes. -/
theorem Holds.eq_nil {r : Reader} {b : List UInt8} (h : Holds r b)
    (hi : r.parts.length ≤ r.index) : b = [] := by
  rw [← h.rest, List.drop_eq_nil_of_le hi, List.flatten_nil, List.drop_nil]

/-- Moving the offset within the current part drops bytes. -/
theorem Holds.advance {r : Reader} {b : List UInt8} (h : Holds r b) {c : Nat}
    (hc : c ≤ (part r).length) : Holds { r with offset := r.offset + c } (b.drop c) := by
  rw [part, List.length_drop] at hc
  have hoff := h.offset
  exact ⟨by simp only; omega, by rw [← h.rest, List.drop_drop]⟩

/-- Moving to the next part drops the rest of the current one. -/
theorem Holds.nextPart {r : Reader} {b : List UInt8} (h : Holds r b)
    (hi : r.index < r.parts.length) :
    Holds { r with index := r.index + 1, offset := 0 } (b.drop (part r).length) :=
  ⟨Nat.zero_le _, by rw [h.eq_append hi, List.drop_left, List.drop_zero]⟩

/-! ## `next` -/

/-- The loop of `next` ends if the chunk is full or no part is left. -/
theorem nextLoop_end (fuel : Nat) {r : Reader} (chunk : Root) {n : Nat}
    (h : ¬(n < 40 ∧ r.index < r.parts.length)) :
    Reader.nextLoop (fuel + 1) r chunk n = some (r, chunk) := by
  rw [Reader.nextLoop]
  exact ite_eq_right h

/-- One iteration of the loop of `next`: it takes a whole chunk out of the current part, or copies
what fits, and moves to the next part if nothing is left of this one. -/
theorem nextLoop_succ (fuel : Nat) {r : Reader} {b : List UInt8} (h : Holds r b) (chunk : Root)
    {n : Nat} (hn : n < 40) (hi : r.index < r.parts.length) :
    Reader.nextLoop (fuel + 1) r chunk n =
      if n = 0 ∧ 40 ≤ (part r).length then
        some ({ r with offset := r.offset + 40 }, Root.ofList ((part r).take 40))
      else if (part r).length ≤ 40 - n then
        Reader.nextLoop fuel { r with index := r.index + 1, offset := 0 } (chunk.copyAt n (part r))
          (n + (part r).length)
      else
        Reader.nextLoop fuel { r with offset := r.offset + (40 - n) } (chunk.copyAt n (part r))
          40 := by
  rw [Reader.nextLoop]
  delta Model.chunkSize
  have whole : r.parts[r.index]? = some (r.parts.getD r.index []) := by
    simp [List.getD_eq_getElem?_getD, hi]
  rw [ite_eq_left ⟨hn, hi⟩, whole, Option.bind_eq_bind, Option.bind_some,
    ite_eq_right (Nat.not_lt.mpr h.offset)]
  change (if n = 0 ∧ 40 ≤ (part r).length then (if (part r).length < 40 then none else _)
    else _) = _
  by_cases full : n = 0 ∧ 40 ≤ (part r).length
  · rw [ite_eq_left full, ite_eq_left full, ite_eq_right (Nat.not_lt.mpr full.2)]
    rfl
  rw [ite_eq_right full, ite_eq_right full]
  dsimp only
  change Reader.nextLoop fuel (if min (40 - n) (part r).length = (part r).length then _ else
    { r with offset := r.offset + min (40 - n) (part r).length }) _
      (n + min (40 - n) (part r).length) = _
  by_cases hend : (part r).length ≤ 40 - n
  · rw [Nat.min_eq_right hend, ite_eq_left rfl, ite_eq_left hend]
    rfl
  · rw [Nat.min_eq_left (Nat.le_of_not_le hend), ite_eq_right (by omega), ite_eq_right hend,
      show n + (40 - n) = 40 by omega]
    rfl

/-- The loop of `next` fills a chunk that holds the bytes `done` with the bytes of the reader. The
fuel is enough: an iteration that does not move to the next part fills the chunk. -/
theorem nextLoop_eq (fuel : Nat) {r : Reader} {b : List UInt8} (h : Holds r b) (done : List UInt8)
    (hdone : done.length ≤ 40) (hfuel : r.parts.length - r.index + 2 ≤ fuel) :
    ∃ r', Reader.nextLoop fuel r (Root.ofList done) done.length =
        some (r', Root.ofList (done ++ b)) ∧ Holds r' (b.drop (40 - done.length)) := by
  induction fuel generalizing r b done with
  | zero => omega
  | succ fuel ih =>
    by_cases hn : done.length < 40
    · by_cases hi : r.index < r.parts.length
      · rw [nextLoop_succ fuel h _ hn hi, ofList_copyAt]
        by_cases hwhole : done.length = 0 ∧ 40 ≤ (part r).length
        · obtain rfl := List.length_eq_zero_iff.mp hwhole.1
          refine ⟨_, ?_, h.advance hwhole.2⟩
          rw [ite_eq_left hwhole, ofList_take, h.eq_append hi, List.nil_append,
            ofList_append_of_le _ hwhole.2]
          rfl
        rw [ite_eq_right hwhole]
        by_cases hend : (part r).length ≤ 40 - done.length
        · obtain ⟨r', heq, hr'⟩ := ih (h.nextPart hi) (done ++ part r)
            (by rw [List.length_append]; omega) (by simp only; omega)
          have hleft : (part r).length + (40 - (done ++ part r).length) = 40 - done.length := by
            rw [List.length_append]; omega
          rw [List.append_assoc, h.eq_append hi, List.drop_left, List.length_append] at heq
          rw [List.drop_drop, hleft] at hr'
          exact ⟨r', by rw [ite_eq_left hend, heq, h.eq_append hi], hr'⟩
        · obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
          refine ⟨_, ?_, h.advance (Nat.le_of_not_le hend)⟩
          rw [ite_eq_right hend, nextLoop_end _ _ (by omega), h.eq_append hi, ← List.append_assoc,
            ofList_append_of_le (a := done ++ part r) _ (by rw [List.length_append]; omega)]
      · obtain rfl := h.eq_nil (Nat.not_lt.mp hi)
        exact ⟨r, by rw [nextLoop_end _ _ (by omega), List.append_nil], by rwa [List.drop_nil]⟩
    · refine ⟨r, ?_, by rwa [show 40 - done.length = 0 by omega]⟩
      rw [nextLoop_end _ _ (by omega), ofList_append_of_le _ (Nat.not_lt.mp hn)]

/-- `next` returns the next 40 bytes, with zeroed ones past the end, and does not panic. -/
theorem next_eq {r : Reader} {b : List UInt8} (h : Holds r b) :
    ∃ r', r.next Root.zero = some (r', Root.ofList b) ∧ Holds r' (b.drop 40) := by
  have := nextLoop_eq _ h [] (Nat.zero_le _) (Nat.le_refl _)
  rwa [ofList_nil] at this

/-! ## The first loop of `blockRoot` -/

/-- `nodes[i] = chunk` for the first zeroed node of the buffer. -/
theorem buffer_set (done : List Root) (chunk : Root) (free : Nat) :
    (done ++ List.replicate (free + 1) Root.zero).toArray.setIfInBounds done.length chunk =
      (done ++ [chunk] ++ List.replicate free Root.zero).toArray := by
  simp [List.replicate_succ]

/-- The first loop of `blockRoot` replaces zeroed nodes by the next chunks. -/
theorem readLoop_eq (todo : Nat) {r : Reader} {b : List UInt8} (h : Holds r b) (done : List Root)
    (free : Nat) :
    ∃ r', Reader.readLoop todo done.length r
          (done ++ List.replicate (free + todo) Root.zero).toArray =
        some (r', (done ++ chunks todo b ++ List.replicate free Root.zero).toArray) ∧
      Holds r' (b.drop (40 * todo)) := by
  induction todo generalizing r b done with
  | zero => exact ⟨r, by simp [Reader.readLoop, chunks], by simpa using h⟩
  | succ todo ih =>
    obtain ⟨r₁, hnext, h₁⟩ := next_eq h
    obtain ⟨r₂, hloop, h₂⟩ := ih h₁ (done ++ [Root.ofList b])
    have hget : (done ++ List.replicate (free + todo + 1) Root.zero).toArray[done.length]? =
        some Root.zero := by
      simp [List.replicate_succ]
    refine ⟨r₂, ?_, ?_⟩
    · rw [← Nat.add_assoc, Reader.readLoop, hget]
      simp only [Option.bind_eq_bind, Option.bind_some, hnext, buffer_set]
      rw [show done.length + 1 = (done ++ [Root.ofList b]).length by simp, hloop]
      simp [chunks]
    · rwa [List.drop_drop, show 40 + 40 * todo = 40 * (todo + 1) by omega] at h₂

end FvSsz2.Proofs.Reader
