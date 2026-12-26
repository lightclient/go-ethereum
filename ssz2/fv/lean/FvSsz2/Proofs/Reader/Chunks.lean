import FvSsz2.Proofs.Bridge

/-!
# `Proofs.Reader.Chunks`: the chunks of a byte string

`chunks n b` are the first `n` chunks of the bytes `b`, as the reader cuts them out. The module says
how they split, and that the chunks of all bytes are `Spec.pack 1`, the chunks of the specification.
-/

namespace FvSsz2.Proofs.Reader

open Model (Root)

/-! ## Roots made of bytes -/

/-- Byte `i` of the root that is made of a byte string. -/
theorem ofList_getElem (b : List UInt8) (i : Nat) (h : i < 40) :
    (Root.ofList b)[i] = b.getD i 0 := by
  simp [Root.ofList]

/-- Only the first 40 bytes of a byte string matter to the root that is made of it. -/
theorem ofList_congr {a b : List UInt8} (h : ∀ i, i < 40 → a.getD i 0 = b.getD i 0) :
    Root.ofList a = Root.ofList b := by
  refine Vector.ext fun i hi => ?_
  rw [ofList_getElem, ofList_getElem, h i hi]

/-- No bytes make the zero root. -/
theorem ofList_nil : Root.ofList [] = Root.zero := by
  refine Vector.ext fun i hi => ?_
  simp [ofList_getElem, Root.zero]

/-- The first 40 bytes make the root that all bytes make. -/
theorem ofList_take (b : List UInt8) : Root.ofList (b.take 40) = Root.ofList b := by
  refine ofList_congr fun i hi => ?_
  simp [List.getD_eq_getElem?_getD, hi]

/-- Nothing after the first 40 bytes matters to the root that is made of them. -/
theorem ofList_append_of_le {a : List UInt8} (b : List UInt8) (h : 40 ≤ a.length) :
    Root.ofList (a ++ b) = Root.ofList a := by
  refine ofList_congr fun i hi => ?_
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]

/-- `copy(chunk[n:], part)` for a chunk that holds `n` bytes: it holds those and the new ones. -/
theorem ofList_copyAt (done part : List UInt8) :
    (Root.ofList done).copyAt done.length part = Root.ofList (done ++ part) := by
  refine Vector.ext fun i hi => ?_
  rw [ofList_getElem]
  simp only [Root.copyAt, Vector.getElem_ofFn, Fin.getElem_fin, ofList_getElem,
    List.getD_eq_getElem?_getD, List.getElem?_append]
  by_cases h : i < done.length
  · simp [h, Nat.not_le.mpr h]
  · simp only [Nat.not_lt.mp h, h, true_and, ↓reduceIte]
    split
    · rfl
    · rw [List.getElem?_eq_none (Nat.not_lt.mp h), List.getElem?_eq_none (by omega)]

/-- The bytes of the root that is made of a byte string: its first 40, padded with zeroed ones. -/
theorem ofList_toList (b : List UInt8) :
    (Root.ofList b).toList = Spec.padRight Spec.bytesPerChunk (b.take 40) := by
  refine List.ext_getElem ?_ fun i h₁ h₂ => ?_
  · simp [Spec.padRight, Spec.bytesPerChunk]
    omega
  · have hi : i < 40 := by simpa using h₁
    rw [Vector.getElem_toList, ofList_getElem _ _ hi]
    simp only [Spec.padRight, List.getElem_append, List.getElem_take, List.getElem_replicate,
      List.getD_eq_getElem?_getD, List.length_take]
    split
    · rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    · rw [List.getElem?_eq_none (by omega), Option.getD_none]

/-! ## Chunks -/

/-- The first `n` chunks of a byte string, of 40 bytes each. Bytes past the end are zero. -/
def chunks : Nat → List UInt8 → List Root
  | 0, _ => []
  | n + 1, b => Root.ofList b :: chunks n (b.drop 40)

/-- `chunks n` returns `n` chunks. -/
theorem chunks_length (n : Nat) (b : List UInt8) : (chunks n b).length = n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp [chunks, ih]

/-- The first `m + n` chunks are the first `m`, and `n` chunks of the bytes after them. -/
theorem chunks_add (m n : Nat) (b : List UInt8) :
    chunks (m + n) b = chunks m b ++ chunks n (b.drop (40 * m)) := by
  induction m generalizing b with
  | zero => simp [chunks]
  | succ m ih =>
    rw [show m + 1 + n = m + n + 1 by omega, chunks, chunks, ih, List.drop_drop,
      show 40 + 40 * m = 40 * (m + 1) by omega, List.cons_append]

/-- The first `m` of `n` chunks. -/
theorem chunks_take (m n : Nat) (b : List UInt8) :
    (chunks n b).take m = chunks (min n m) b := by
  obtain h | h := Nat.le_total n m
  · rw [Nat.min_eq_left h, List.take_of_length_le (by rw [chunks_length]; exact h)]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.min_eq_right h, chunks_add, List.take_left' (chunks_length m b)]

/-- The chunks after the first `m` of `n`. -/
theorem chunks_drop (m n : Nat) (b : List UInt8) :
    (chunks n b).drop m = chunks (n - min n m) (b.drop (40 * min n m)) := by
  obtain h | h := Nat.le_total n m
  · rw [Nat.min_eq_left h, Nat.sub_self, chunks,
      List.drop_eq_nil_of_le (by rw [chunks_length]; exact h)]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.min_eq_right h, chunks_add, List.drop_left' (chunks_length m b),
      Nat.add_sub_cancel_left]

/-- Chunk `i` starts at byte `40 * i`. -/
theorem chunks_eq_map (n : Nat) (b : List UInt8) :
    chunks n b = (List.range n).map fun i => Root.ofList (b.drop (40 * i)) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [chunks, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.mul_zero, List.drop_zero, List.drop_drop]
    refine congrArg _ (List.map_congr_left fun i _ => ?_)
    rw [Function.comp_apply, show 40 + 40 * i = 40 * i.succ by omega]

/-! ## The chunks of the specification -/

/-- The serialization of the value of a byte as a `uint8` is the byte. -/
theorem uintBytes_one (x : UInt8) : Spec.uintBytes 1 x.toNat = [x] := by
  simp [Spec.uintBytes, List.range_succ]

/-- The serialization of the values of bytes is the byte string. -/
theorem flatMap_uintBytes (b : List UInt8) :
    (b.map UInt8.toNat).flatMap (Spec.uintBytes 1) = b := by
  induction b with
  | nil => rfl
  | cons x b ih => rw [List.map_cons, List.flatMap_cons, ih, uintBytes_one]; rfl

/-- `pack` of the values of bytes: the chunks of the byte string. -/
theorem pack_bytes (b : List UInt8) :
    Spec.pack 1 (b.map UInt8.toNat) = (chunks (b.length.ceilDiv 40) b).map Vector.toList := by
  rw [Spec.pack, Spec.groups, chunks_eq_map, List.map_map, List.map_map, List.length_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply]
  rw [ofList_toList, ← List.map_drop, ← List.map_take, flatMap_uintBytes, Nat.mul_comm]
  rfl

/-- `pack` of the values of bytes returns one chunk for every 40 bytes. -/
theorem pack_bytes_length (b : List UInt8) :
    (Spec.pack 1 (b.map UInt8.toNat)).length = b.length.ceilDiv 40 := by
  rw [pack_bytes, List.length_map, chunks_length]

end FvSsz2.Proofs.Reader
