import FvSsz2.Claims
import FvSsz2.Proofs.Hash.Sponge

/-!
# `Proofs.Hash.OneBlock`: `hash` and `shake256` of `hash.go` are SHAKE256/320

`shake256` permutes the lanes of the padded block by definition. `hash` writes the same lanes
without building the block: ten lanes of the two nodes, `padFirst` in lane 10 and `padLast` in the
last byte of lane 16.
-/

namespace FvSsz2.Proofs.Hash

/-! ## `shake256` -/

/-- `shake256` returns the output for the lanes of the padded block, and panics for a block of data
or more. -/
theorem model_shake256_eq (data : List UInt8) :
    Model.shake256 data =
      if data.length < 136 then some (output (blockLanes data)) else none := by
  unfold Model.shake256
  by_cases h : data.length < 136
  · rw [ite_eq_right (show ¬ Model.blockSize ≤ data.length from Nat.not_le_of_lt h), ite_eq_left h]
    rfl
  · rw [ite_eq_left (show Model.blockSize ≤ data.length from Nat.le_of_not_lt h), ite_eq_right h]

/-- `shake256` computes SHAKE256/320 of less than a block of data, and panics for more. -/
theorem shake256_correct : Claims.Shake256 := by
  intro data
  rw [model_shake256_eq]
  by_cases h : data.length < 136
  · rw [ite_eq_left h, ite_eq_left h, shake256_320_eq data h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

/-! ## `hash` -/

/-- The lanes that `hash` permutes. -/
def nodeLanes (left right : Model.Root) : Model.Lanes :=
  #v[left.lane 0, left.lane 1, left.lane 2, left.lane 3, left.lane 4,
    right.lane 0, right.lane 1, right.lane 2, right.lane 3, right.lane 4,
    0x1f, 0, 0, 0, 0, 0, 0x8000000000000000, 0, 0, 0, 0, 0, 0, 0, 0]

/-- `hash` returns the output for the lanes that it writes. -/
theorem model_hash_eq (left right : Model.Root) :
    Model.hash left right = output (nodeLanes left right) := by
  rfl

/-- Byte `p` of the padded block of two nodes. -/
theorem getD_block_nodes (left right : Model.Root) (p : Nat) :
    (block (left.toList ++ right.toList)).getD p 0 =
      if p < 40 then left.toList.getD p 0
      else if p < 80 then right.toList.getD (p - 40) 0
      else if p = 80 then 0x1f
      else if p = 135 then 0x80
      else 0 := by
  have hl : left.toList.length = 40 := left.length_toList
  have hr : right.toList.length = 40 := right.length_toList
  rw [getD_block _ (by simp)]
  grind [Model.padFirst, Model.padLast]

/-- A lane depends only on the 8 bytes that it is read from. -/
theorem le64At_congr {b c : List UInt8} {off off' : Nat}
    (h : ∀ j, j < 8 → b.getD (off + j) 0 = c.getD (off' + j) 0) :
    Model.le64At b off = Model.le64At c off' := by
  refine lane_ext fun j k hj hk => ?_
  rw [getLsbD_le64At _ _ _ _ hj hk, getLsbD_le64At _ _ _ _ hj hk, h j hj]

/-- The lanes that `hash` writes are those of the padded block of both nodes. -/
theorem nodeLanes_eq (left right : Model.Root) :
    nodeLanes left right = blockLanes (left.toList ++ right.toList) := by
  have hb := getD_block_nodes left right
  refine Vector.ext fun i hi => ?_
  rw [getElem_blockLanes _ _ hi]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ =>
    refine le64At_congr (b := left.toList) fun j hj => ?_
    rw [hb, ite_eq_left (by omega)]
  | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ =>
    refine le64At_congr (b := right.toList) fun j hj => ?_
    rw [hb, ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1
    omega
  | 10, _ =>
    refine (show (0x1f : UInt64) = Model.le64At [0x1f] 0 by decide).trans
      (le64At_congr fun j hj => ?_)
    rw [hb]
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
    refine (show (0 : UInt64) = Model.le64At [] 0 by decide).trans (le64At_congr fun j hj => ?_)
    rw [hb]
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | 16, _ =>
    refine (show (0x8000000000000000 : UInt64) =
      Model.le64At [0, 0, 0, 0, 0, 0, 0, 0x80] 0 by decide).trans (le64At_congr fun j hj => ?_)
    rw [hb]
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ => rfl
  | n + 25, h => exact absurd h (by omega)

/-- The bytes of a root need no padding to the length of a chunk. -/
theorem padRight_root (r : Model.Root) : Spec.padRight Spec.bytesPerChunk r.toList = r.toList := by
  simp [Spec.padRight, Spec.bytesPerChunk]

/-- `hash` computes SHAKE256/320 of the 80 bytes of both nodes. -/
theorem hash_correct : Claims.Hash := by
  intro left right
  rw [Spec.hash, padRight_root, padRight_root, shake256_320_eq _ (by simp), ← nodeLanes_eq,
    model_hash_eq]

end FvSsz2.Proofs.Hash
