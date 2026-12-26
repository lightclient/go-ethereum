import FvSsz2.Model.Hash
import FvSsz2.Proofs.Hash.Lane
import FvSsz2.Spec.Hash

/-!
# `Proofs.Hash.Sponge`: SHAKE256 of less than a block is one permutation

For a message of fewer than 136 bytes, the sponge of the specification absorbs no full block. It
permutes the lanes of one padded block, and squeezes the 40 bytes of the first five lanes.
-/

namespace FvSsz2.Proofs.Hash

open EthLib.Cryptography.Hash.Keccak

/-! ## The state by lane number -/

/-- Two states are equal if their 25 lanes are. -/
theorem state_ext {A B : State} (h : ∀ i, i < 25 → A.getD i = B.getD i) : A = B := by
  cases A
  cases B
  simp only [State.mk.injEq]
  refine ⟨h 0 ?_, h 1 ?_, h 2 ?_, h 3 ?_, h 4 ?_, h 5 ?_, h 6 ?_, h 7 ?_, h 8 ?_, h 9 ?_, h 10 ?_,
    h 11 ?_, h 12 ?_, h 13 ?_, h 14 ?_, h 15 ?_, h 16 ?_, h 17 ?_, h 18 ?_, h 19 ?_, h 20 ?_,
    h 21 ?_, h 22 ?_, h 23 ?_, h 24 ?_⟩ <;> decide

/-- Lane `i` of the state built from `f` is `f i`. -/
theorem getD_ofFn (f : Fin 25 → UInt64) (i : Nat) (h : i < 25) :
    (State.ofFn f).getD i = f ⟨i, h⟩ := by
  unfold State.getD
  split <;> first | rfl | grind

/-- XORing a word into lane `i` builds the state that differs in that lane only. -/
theorem xorLane_eq_ofFn (A : State) (i : Nat) (v : UInt64) (h : i < 25) :
    A.xorLane i v =
      State.ofFn fun k => if k.val = i then A.getD k.val ^^^ v else A.getD k.val := by
  unfold State.xorLane
  split <;> first | rfl | grind

/-- Lane `j` after a word is XORed into lane `i`. -/
theorem getD_xorLane (A : State) (i j : Nat) (v : UInt64) (hi : i < 25) (hj : j < 25) :
    (A.xorLane i v).getD j = A.getD j ^^^ if j = i then v else 0 := by
  rw [xorLane_eq_ofFn A i v hi, getD_ofFn _ j hj]
  simp only
  split <;> simp

/-- Lane `i` of the state after a block is XORed into the zero state. -/
theorem getD_absorbBlock_zero (rate : Nat) (read : Nat → UInt64) (start i : Nat) (h : i < 25) :
    (Internal.absorbBlock rate State.zero read start).getD i =
      Internal.blockLane rate read start i := by
  have : Internal.absorbBlock rate State.zero read start =
    State.ofFn fun k => 0 ^^^ Internal.blockLane rate read start k.val := rfl
  rw [this, getD_ofFn _ i h, UInt64.zero_xor]

/-- Lane `i` of the state of the specification for the lanes of the model. -/
theorem getD_toState (a : Model.Lanes) (i : Nat) (h : i < 25) : a.toState.getD i = a[i] := by
  have : a.toState = State.ofFn fun k => a[k] := rfl
  rw [this, getD_ofFn _ i h]
  rfl

/-! ## The padded block -/

/-- `block` of `shake256` (hash.go:81): the data, `padFirst` after it, zeros, and `padLast` in the
last byte. -/
def block (data : List UInt8) : List UInt8 :=
  let block := data ++ [Model.padFirst] ++ List.replicate (Model.blockSize - data.length - 1) 0
  block.set (Model.blockSize - 1) (block.getD (Model.blockSize - 1) 0 ||| Model.padLast)

/-- Byte `p` of data that is followed by a byte `x` and by zeros. -/
theorem getD_append_byte (data : List UInt8) (x : UInt8) (n p : Nat) :
    (data ++ [x] ++ List.replicate n 0).getD p 0 =
      data.getD p 0 ^^^ if p = data.length then x else 0 := by
  grind

/-- Byte `p` of the padded block: the data, with `padFirst` XORed into the byte after it and
`padLast` into the last byte. -/
theorem getD_block (data : List UInt8) (h : data.length < 136) (p : Nat) :
    (block data).getD p 0 =
      data.getD p 0 ^^^ (if p = data.length then Model.padFirst else 0) ^^^
        (if p = 135 then Model.padLast else 0) := by
  have hlen : (data ++ [Model.padFirst] ++ List.replicate (136 - data.length - 1) 0).length =
      136 := by
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    omega
  simp only [block, Model.blockSize]
  by_cases h135 : p = 135
  · have h0 : data.getD 135 0 = 0 := by grind
    rw [h135, List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some,
      getD_append_byte, h0]
    split <;> decide
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD,
      getD_append_byte, ite_eq_right h135, UInt8.xor_zero]

/-- Bit `8 * j + k` of lane `i` of a block whose byte `q` is `x`, and whose other bytes are zero. -/
theorem getLsbD_single (x : UInt8) (q i j k : Nat) (hj : j < 8) (hk : k < 8) :
    (if i = q / 8 then x.toUInt64 <<< (8 * (q % 8)).toUInt64 else 0).toBitVec.getLsbD (8 * j + k) =
      (if 8 * i + j = q then x else 0).toBitVec.getLsbD k := by
  by_cases h : i = q / 8
  · rw [ite_eq_left h, getLsbD_byte_shiftLeft _ _ _ _ (by omega) hj hk]
    by_cases h' : 8 * i + j = q
    · rw [ite_eq_left h', decide_eq_true (show j = q % 8 by omega), Bool.true_and]
    · rw [ite_eq_right h', decide_eq_false (show j ≠ q % 8 by omega)]
      simp
  · simp [h, show 8 * i + j ≠ q by omega]

/-- The lanes that `shake256` permutes. -/
def blockLanes (data : List UInt8) : Model.Lanes :=
  Vector.ofFn fun i =>
    if i.val < Model.blockSize / 8 then Model.le64At (block data) (8 * i.val) else 0

/-- Lane `i` of the padded block: the bytes from `8 * i` on for the 17 lanes of the rate, and zero
for the others. -/
theorem getElem_blockLanes (data : List UInt8) (i : Nat) (h : i < 25) :
    (blockLanes data)[i] = if i < 17 then Model.le64At (block data) (8 * i) else 0 := by
  rw [blockLanes, Vector.getElem_ofFn]
  rfl

/-- For less than a block of data, the state that the sponge of SHAKE256 permutes last, which is
the only one it permutes, has the lanes of the padded block. -/
theorem stateBeforeLastPermutation_eq (f : State → Id State) (data : List UInt8)
    (h : data.length < 136) :
    Internal.stateBeforeLastPermutation f RATE_256 0x1F data.length
      (Internal.laneAt ⟨data.toArray⟩) = pure (blockLanes data).toState := by
  have hdiv : data.length / RATE_256 = 0 := Nat.div_eq_of_lt h
  have hmod : data.length % RATE_256 = data.length := Nat.mod_eq_of_lt h
  simp only [Internal.stateBeforeLastPermutation, hdiv, hmod, Internal.absorbBlocks, pure_bind]
  refine congrArg pure (state_ext fun i hi => ?_)
  have h1 : 8 * (data.length / 8) + 8 ≤ RATE_256 := by unfold RATE_256; omega
  have h2 : 8 * ((RATE_256 - 1) / 8) + 8 ≤ RATE_256 := by decide
  simp only [Internal.xorBlockByte, ite_eq_left h1, ite_eq_left h2]
  rw [getD_xorLane _ _ _ _ (by decide) hi, getD_xorLane _ _ _ _ (by omega) hi,
    getD_absorbBlock_zero _ _ _ _ hi, getD_toState _ _ hi, getElem_blockLanes _ _ hi]
  simp only [Internal.blockLane, laneAt_eq, show RATE_256 = 136 from rfl, Nat.mul_zero,
    Nat.zero_add]
  by_cases h17 : i < 17
  · rw [ite_eq_left (show 8 * i + 8 ≤ 136 by omega), ite_eq_left h17]
    refine lane_ext fun j k hj hk => ?_
    simp only [UInt64.toBitVec_xor, BitVec.getLsbD_xor]
    rw [getLsbD_single _ _ _ _ _ hj hk, getLsbD_single _ _ _ _ _ hj hk,
      getLsbD_le64At _ _ _ _ hj hk, getLsbD_le64At _ _ _ _ hj hk, getD_block data h]
    simp only [UInt8.toBitVec_xor, BitVec.getLsbD_xor]
    rfl
  · rw [ite_eq_right (show ¬ 8 * i + 8 ≤ 136 by omega), ite_eq_right h17,
      ite_eq_right (show ¬ i = data.length / 8 by omega),
      ite_eq_right (show ¬ i = (136 - 1) / 8 by omega)]
    rfl

/-! ## The output -/

/-- Squeezing `n` bytes from byte `p` on, within a block, appends bytes `p` to `p + n - 1` of the
state. -/
theorem squeezeBytes_toList (f : State → State) (rate n p : Nat) (S : State) (out : ByteArray)
    (h : p + n ≤ rate) :
    (Internal.squeezeBytes f rate n S p out).data.toList =
      out.data.toList ++ (List.range n).map fun i => S.byte (p + i) := by
  induction n generalizing p out with
  | zero => simp [Internal.squeezeBytes]
  | succ n ih =>
    rw [Internal.squeezeBytes]
    by_cases hlt : p + 1 < rate
    · rw [ite_eq_left hlt, ih _ _ (by omega)]
      simp [List.range_succ_eq_map, Nat.add_assoc, Nat.add_comm 1]
    · obtain rfl : n = 0 := by omega
      simp [hlt]

/-- The bytes of the first five lanes are the first 40 bytes of the state. -/
theorem ofLanes_toList (S : State) :
    (Model.Root.ofLanes S.a0 S.a1 S.a2 S.a3 S.a4).toList = (List.range 40).map S.byte := by
  refine List.ext_getElem (by simp) fun i h _ => ?_
  have hi : i < 40 := by simpa using h
  have hlanes : [S.a0, S.a1, S.a2, S.a3, S.a4].getD (i / 8) 0 = S.getD (i / 8) := by
    match i / 8, (show i / 8 < 5 by omega) with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
  have hbytes := getD_flatMap_le64Bytes [S.a0, S.a1, S.a2, S.a3, S.a4] i
  rw [hlanes, getD_le64Bytes _ _ (by omega)] at hbytes
  simp only [List.getElem_map, List.getElem_range, State.byte, ← hbytes]
  simp [Model.Root.ofLanes, Model.Root.ofList]

/-- The 40 bytes that `hash` and `shake256` return for the lanes that they permute. -/
def output (a : Model.Lanes) : Model.Root :=
  let a := Model.f1600 a
  Model.Root.ofLanes a[0] a[1] a[2] a[3] a[4]

/-- SHAKE256 of less than a block of data, with 40 bytes of output, is one permutation of the
lanes of the padded block. -/
theorem shake256_320_eq (data : List UInt8) (h : data.length < 136) :
    Spec.shake256_320 data = (output (blockLanes data)).toList := by
  have hsize : (ByteArray.mk data.toArray).size = data.length := List.size_toArray
  rw [Spec.shake256_320, shake256, Internal.spongeAbsorb, hsize,
    stateBeforeLastPermutation_eq _ data h, pure_bind, Id.run_pure,
    squeezeBytes_toList _ _ _ _ _ _ (by decide)]
  simp only [Nat.zero_add]
  exact (ofLanes_toList _).symm

end FvSsz2.Proofs.Hash
