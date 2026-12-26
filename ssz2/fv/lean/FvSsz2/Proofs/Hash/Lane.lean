import EthLib.Cryptography.Hash.Keccak.Shake
import FvSsz2.Model.Basic

/-!
# `Proofs.Hash.Lane`: the bytes and bits of a 64-bit lane

`Model.le64` puts eight bytes into a lane. Bit `8 * j + k` of the lane, for `j < 8` and `k < 8`, is
bit `k` of byte `j`. Everything else about lanes follows from that by comparing bits.
-/

namespace FvSsz2.Proofs.Hash

open EthLib.Cryptography.Hash.Keccak

/-- Two lanes are equal if bit `k` of byte `j` is the same in both, for all `j` and `k`. -/
theorem lane_ext {x y : UInt64}
    (h : ∀ j k, j < 8 → k < 8 → x.toBitVec.getLsbD (8 * j + k) = y.toBitVec.getLsbD (8 * j + k)) :
    x = y := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := h (i / 8) (i % 8) (by omega) (by omega)
  rwa [Nat.div_add_mod] at this

/-- Bit `8 * j + k` of a lane is bit `k` of its byte `j`. -/
theorem getLsbD_le64 (b : Nat → UInt8) (j k : Nat) (hj : j < 8) (hk : k < 8) :
    (Model.le64 (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7)).toBitVec.getLsbD (8 * j + k) =
      (b j).toBitVec.getLsbD k := by
  unfold Model.le64
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp (disch := omega) [BitVec.getLsbD_of_ge, decide_eq_true, decide_eq_false]

/-- Bit `8 * j + k` of the lane at index `off` of a list is bit `k` of byte `off + j`. -/
theorem getLsbD_le64At (b : List UInt8) (off j k : Nat) (hj : j < 8) (hk : k < 8) :
    (Model.le64At b off).toBitVec.getLsbD (8 * j + k) =
      (b.getD (off + j) 0).toBitVec.getLsbD k :=
  getLsbD_le64 (fun j => b.getD (off + j) 0) j k hj hk

/-- Bit `8 * j + k` of a lane whose byte `p` is `x`, and whose other bytes are zero. -/
theorem getLsbD_byte_shiftLeft (x : UInt8) (p j k : Nat) (hp : p < 8) (hj : j < 8) (hk : k < 8) :
    (x.toUInt64 <<< (8 * p).toUInt64).toBitVec.getLsbD (8 * j + k) =
      (decide (j = p) && x.toBitVec.getLsbD k) := by
  have h64 : 8 * p % 2 ^ 64 % 64 = 8 * p := by omega
  have hlt : 8 * j + k < 64 := by omega
  by_cases h : j = p
  · subst h
    simp [h64, hlt]
  · by_cases h' : j < p
    · simp (disch := omega) [h64, h, decide_eq_true]
    · simp (disch := omega) [h64, h, BitVec.getLsbD_of_ge]

/-- Byte `j` of a lane is the lane shifted down by `8 * j` bits. -/
theorem getD_le64Bytes (x : UInt64) (j : Nat) (hj : j < 8) :
    (Model.le64Bytes x).getD j 0 = (x >>> (8 * j).toUInt64).toUInt8 := by
  match j, hj with
  | 0, _ => simp [Model.le64Bytes]
  | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

/-- Byte `i` of a list of lanes is byte `i % 8` of lane `i / 8`. -/
theorem getD_flatMap_le64Bytes (lanes : List UInt64) (i : Nat) :
    (lanes.flatMap Model.le64Bytes).getD i 0 =
      (Model.le64Bytes (lanes.getD (i / 8) 0)).getD (i % 8) 0 := by
  induction lanes generalizing i with
  | nil =>
    rw [getD_le64Bytes _ _ (Nat.mod_lt _ (by decide))]
    simp
  | cons x lanes ih =>
    have hlen : (Model.le64Bytes x).length = 8 := rfl
    simp only [List.flatMap_cons, List.getD_eq_getElem?_getD, List.getElem?_append, hlen] at ih ⊢
    by_cases h : i < 8
    · simp [h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
      rw [ite_eq_right h, Nat.add_sub_cancel_left, ih]
      simp

/-- The lanes that the sponge of the specification reads are those that the model reads. -/
theorem laneAt_eq (b : List UInt8) (off : Nat) :
    Internal.laneAt ⟨b.toArray⟩ off = Model.le64At b off := by
  have h (i : Nat) : EthLib.Base.byteAtOrZero ⟨b.toArray⟩ i = b.getD i 0 := by
    unfold EthLib.Base.byteAtOrZero
    split
    · rename_i h
      simp only [ByteArray.size, List.size_toArray] at h
      simp [ByteArray.getElem_eq_getElem_data, h]
    · rename_i h
      simp only [ByteArray.size, List.size_toArray] at h
      simp [List.getElem?_eq_none (Nat.le_of_not_lt h)]
  simp only [Internal.laneAt, h, Model.le64At, Model.le64]

end FvSsz2.Proofs.Hash
