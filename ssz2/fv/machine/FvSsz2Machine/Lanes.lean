import Janus
import FvSsz2.Model.Avx2

/-!
# YMM registers as four 64-bit lanes

Janus models a 256-bit vector register as a natural number. `enc x` is the number that holds
the four lanes of `x : FvSsz2.Model.Ymm`, lane 0 in bits 63:0. This module proves, for every
AVX2 operation of `ssz2.keccakF1600x4`, that Janus's semantics of the instruction on encoded
operands is the encoding of the corresponding operation of `FvSsz2.Model` (`vpxor`, `vpor`,
`vpandn`, `vpaddq`, `vpsllq`, `vpsrlq`, `vpbroadcastq`). Nothing here mentions a program.
-/

namespace FvSsz2Machine

open Janus.Arm64 (elem ofElems)
open Janus.Tactic (elem_lt ofElems_lt elem_ofElems elem_and elem_or elem_readLE_64)
open Janus.Spec.AES (elem_xor)
open Janus.Amd64 Janus.Amd64.Tactic
open FvSsz2.Model

/-- The 256-bit value whose 64-bit lane `j` is `x[j]`. -/
def enc (x : Ymm) : Nat :=
  x[0].toNat + 2 ^ 64 * x[1].toNat + 2 ^ 128 * x[2].toNat + 2 ^ 192 * x[3].toNat

/-- An encoded register is a 256-bit value. -/
theorem enc_lt (x : Ymm) : enc x < 2 ^ 256 := by
  have h0 := x[0].toNat_lt
  have h1 := x[1].toNat_lt
  have h2 := x[2].toNat_lt
  have h3 := x[3].toNat_lt
  unfold enc
  omega

/-- Lane `i` of an encoded register is `x[i]`. -/
theorem elem_enc (x : Ymm) {i : Nat} (h : i < 4) : elem (enc x) 64 i = x[i].toNat := by
  have h0 := x[0].toNat_lt
  have h1 := x[1].toNat_lt
  have h2 := x[2].toNat_lt
  have h3 := x[3].toNat_lt
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;>
    (simp only [elem, enc, Nat.reduceMul, Nat.reducePow, Nat.div_one]; omega)

/-- A 256-bit value is the encoding of its four lanes. -/
theorem eq_enc {v : Nat} {y : Ymm} (hv : v < 2 ^ 256)
    (h : ∀ i (hi : i < 4), elem v 64 i = y[i].toNat) : v = enc y := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  simp only [elem, Nat.reduceMul, Nat.reducePow, Nat.div_one] at h0 h1 h2 h3
  simp only [enc, Nat.reducePow] at hv ⊢
  omega

/-- Reading back a stored 256-bit register (`ymmJoin_ofNat`) leaves the encoding as it is. -/
theorem enc_mod (x : Ymm) :
    enc x % 115792089237316195423570985008687907853269984665640564039457584007913129639936 =
      enc x :=
  Nat.mod_eq_of_lt (by have := enc_lt x; simpa using this)

/-- A 32-byte store of an encoded register reads back as the encoding. -/
theorem enc_mod_bytes (x : Ymm) : enc x % 256 ^ 32 = enc x :=
  Nat.mod_eq_of_lt (by have := enc_lt x; simpa using this)

/-! ## The operations -/

/-- `VPXOR`: Janus's `vecBin .xor` on encoded operands. -/
theorem enc_xor (x y : Ymm) : enc x ^^^ enc y = enc (vpxor x y) := by
  refine eq_enc (Nat.xor_lt_two_pow (enc_lt x) (enc_lt y)) fun i hi => ?_
  rw [elem_xor, elem_enc x hi, elem_enc y hi]
  simp [vpxor]

/-- `VPOR`: Janus's `vecBin .or` on encoded operands. -/
theorem enc_or (x y : Ymm) : enc x ||| enc y = enc (vpor x y) := by
  refine eq_enc (Nat.or_lt_two_pow (enc_lt x) (enc_lt y)) fun i hi => ?_
  rw [elem_or, elem_enc x hi, elem_enc y hi]
  simp [vpor]

/-- A 64-bit lane of a 256-bit value, through its 128-bit half. -/
theorem elem_half (a : Nat) {i : Nat} : elem (elem a 128 (i / 2)) 64 (i % 2) = elem a 64 i := by
  rw [elem_lane (e := 64) (k := 2) (Nat.mod_lt _ (by decide)), Nat.div_add_mod]

/-- `VPADDQ ymm`, lane by lane. -/
theorem elem_add64 (a b : Nat) {i : Nat} (h : i < 4) :
    elem (ExecAVX.pintV (.add 64) 256 a b) 64 i = (elem a 64 i + elem b 64 i) % 2 ^ 64 := by
  unfold ExecAVX.pintV
  simp only [ExecAVX.countOp, Bool.false_eq_true, ite_false]
  rw [elem_perLane_256 _ _ _ (k := 2) (by decide) (by omega),
    elem_pintOp_add _ _ (by have := Nat.mod_lt i (show 0 < 2 by decide); simp; omega),
    elem_half, elem_half]

/-- `VPADDQ`: Janus's `pintV (.add 64) 256` on encoded operands. -/
theorem enc_add (x y : Ymm) : ExecAVX.pintV (.add 64) 256 (enc x) (enc y) = enc (vpaddq x y) := by
  refine eq_enc ?_ fun i hi => ?_
  · unfold ExecAVX.pintV; split <;> exact perLane_256_lt _ _ _
  · rw [elem_add64 _ _ hi, elem_enc x hi, elem_enc y hi]
    simp [vpaddq, UInt64.toNat_add]

/-- Complementing a 64-bit value is the XOR with all ones. -/
theorem xor_ones64 {x : Nat} (h : x < 2 ^ 64) : x ^^^ (2 ^ 64 - 1) = 2 ^ 64 - 1 - x := by
  have e := BitVec.toNat_not (x := BitVec.ofNat 64 x)
  rw [BitVec.not_def, BitVec.toNat_xor, BitVec.toNat_allOnes, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h] at e
  rw [Nat.xor_comm]
  exact e

/-- `VPANDN ymm`, lane by lane. -/
theorem elem_andn64 (a b : Nat) {i : Nat} (h : i < 4) :
    elem (ExecAVX.pintV .andn 256 a b) 64 i = (elem a 64 i ^^^ (2 ^ 64 - 1)) &&& elem b 64 i := by
  unfold ExecAVX.pintV
  simp only [ExecAVX.countOp, Bool.false_eq_true, ite_false]
  rw [elem_perLane_256 _ _ _ (k := 2) (by decide) (by omega)]
  simp only [ExecSSE.pintOp]
  rw [elem_and, elem_xor, elem_half, elem_half]
  have hi : i % 2 = 0 ∨ i % 2 = 1 := by omega
  rcases hi with e | e <;> rw [e] <;> rfl

/-- `VPANDN`: Janus's `pintV .andn 256` on encoded operands. -/
theorem enc_andn (x y : Ymm) : ExecAVX.pintV .andn 256 (enc x) (enc y) = enc (vpandn x y) := by
  refine eq_enc ?_ fun i hi => ?_
  · unfold ExecAVX.pintV; split <;> exact perLane_256_lt _ _ _
  · rw [elem_andn64 _ _ hi, elem_enc x hi, elem_enc y hi, xor_ones64 x[i].toNat_lt]
    simp [vpandn, UInt64.toNat_and, UInt64.toNat_not, UInt64.size]

/-- `VPSLLQ ymm, imm8`, lane by lane. -/
theorem elem_sll64 (a n : Nat) {i : Nat} (h : i < 4) (hn : n < 64) :
    elem (ExecAVX.pshiftV .sll 64 256 a n) 64 i = elem a 64 i * 2 ^ n % 2 ^ 64 := by
  unfold ExecAVX.pshiftV
  rw [elem_perLane_256 _ _ _ (k := 2) (by decide) (by omega)]
  simp only [ExecSSE.pshiftOp, ExecSSE.lanes]
  rw [elem_ofElems _ (by have := Nat.mod_lt i (show 0 < 2 by decide); simp; omega),
    ite_eq_right (by omega), elem_half]

/-- `VPSRLQ ymm, imm8`, lane by lane. -/
theorem elem_srl64 (a n : Nat) {i : Nat} (h : i < 4) (hn : n < 64) :
    elem (ExecAVX.pshiftV .srl 64 256 a n) 64 i = elem a 64 i / 2 ^ n := by
  unfold ExecAVX.pshiftV
  rw [elem_perLane_256 _ _ _ (k := 2) (by decide) (by omega)]
  simp only [ExecSSE.pshiftOp, ExecSSE.lanes]
  rw [elem_ofElems _ (by have := Nat.mod_lt i (show 0 < 2 by decide); simp; omega),
    ite_eq_right (by omega), elem_half]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (elem_lt _ _ _))

/-- A per-lane shift result is a 256-bit value. -/
theorem pshiftV_lt (op : PShiftOp) (a n : Nat) : ExecAVX.pshiftV op 64 256 a n < 2 ^ 256 := by
  unfold ExecAVX.pshiftV; exact perLane_256_lt _ _ _

/-- `VPSLLQ $n`: Janus's `pshiftV .sll 64 256` on an encoded operand, for `n < 64`. -/
theorem enc_sll (x : Ymm) (n : Nat) (hn : n < 64) :
    ExecAVX.pshiftV .sll 64 256 (enc x) n = enc (vpsllq (UInt64.ofNat n) x) := by
  refine eq_enc (pshiftV_lt _ _ _) fun i hi => ?_
  rw [elem_sll64 _ _ hi hn, elem_enc x hi]
  have e : n % 2 ^ 64 % 64 = n := by omega
  simp [vpsllq, UInt64.toNat_shiftLeft, Nat.shiftLeft_eq, e]

/-- `VPSRLQ $n`: Janus's `pshiftV .srl 64 256` on an encoded operand, for `n < 64`. -/
theorem enc_srl (x : Ymm) (n : Nat) (hn : n < 64) :
    ExecAVX.pshiftV .srl 64 256 (enc x) n = enc (vpsrlq (UInt64.ofNat n) x) := by
  refine eq_enc (pshiftV_lt _ _ _) fun i hi => ?_
  rw [elem_srl64 _ _ hi hn, elem_enc x hi]
  have e : n % 2 ^ 64 % 64 = n := by omega
  simp [vpsrlq, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, e]

/-- `VPBROADCASTQ m64`: four copies of a 64-bit word. -/
theorem enc_bcast (r : UInt64) : ofElems 64 4 (fun _ => r.toNat) = enc (vpbroadcastq r) := by
  refine eq_enc (ofElems_lt 64 4 _) fun i hi => ?_
  rw [elem_ofElems _ hi, Nat.mod_eq_of_lt r.toNat_lt]
  simp [vpbroadcastq]

/-! ## Memory -/

/-- The four words of 32 bytes that hold an encoded register. -/
theorem readLE_lane {m : Memory} {p : Nat} {x : Ymm} (h : m.readLE p 32 = enc x) {j : Nat}
    (hj : j < 4) : m.readLE (p + 8 * j) 8 = x[j].toNat := by
  rw [← elem_readLE_64 m (n := 32) (by omega), h, elem_enc x hj]

/-- 32 bytes of memory are the encoding of their four words. -/
theorem readLE_eq_enc {m : Memory} {p : Nat} {x : Ymm}
    (h : ∀ j (hj : j < 4), m.readLE (p + 8 * j) 8 = x[j].toNat) : m.readLE p 32 = enc x := by
  refine eq_enc (by have := Janus.Arm64.Memory.readLE_lt m p 32; simpa using this) fun i hi => ?_
  rw [elem_readLE_64 m (n := 32) (by omega), h i hi]

end FvSsz2Machine
