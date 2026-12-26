import FvSsz2.Proofs.Bridge
import FvSsz2.Proofs.Sequences.Bytes

/-!
# `Sequences.Basics`: the functions for basic values

The root of a basic object is its serialization, padded to a chunk (`hashTreeRoot_basic`). `basic`
and `Uint256` write that chunk.
-/

namespace FvSsz2.Proofs.Sequences

open EthLib.Serialization.Ssz (depthFor padded subtreeRoot_zero)
open Spec (BasicType SszType SszValue uintBytes padRight)
open Model (Root Value le64Bytes fail)
open Claims (Represents limbsValue)

/-- The kind of a basic type has the size of the type. -/
theorem size_kindOf_basic (b : BasicType) : (kindOf (.basic b)).size = b.size := by
  cases b <;> rfl

/-- `pack` puts a single value into a chunk of its own. -/
theorem pack_singleton (b : BasicType) (n : Nat) :
    Spec.pack b.size [n] = [padRight 40 (uintBytes b.size n)] := by
  cases b <;>
    simp [Spec.pack, Spec.groups, BasicType.size, Spec.bytesPerChunk, Nat.ceilDiv, List.range_succ]

/-- The root of a basic object, `merkleize(pack([value]))`, is the padded serialization of its
value. -/
theorem hashTreeRoot_basic (b : BasicType) (x : SszValue) :
    Spec.hashTreeRoot (.basic b) x =
      (Spec.basicValue b x).map fun n => padRight 40 (uintBytes b.size n) := by
  simp only [Spec.hashTreeRoot, SszType.legal, Spec.merkleRoot, ite_true]
  cases Spec.basicValue b x with
  | none => rfl
  | some n =>
    simp only [Option.bind_some, Option.map_some, pack_singleton, merkleize_none,
      List.length_singleton]
    simp [depthFor, subtreeRoot_zero, padded]

/-- `x >> n` is zero for the numbers below `2 ^ n`. -/
theorem shr_eq_zero_iff (x : UInt64) (n : Nat) : Model.shr x n = 0 ↔ x.toNat < 2 ^ n := by
  have hx : x.toNat < 2 ^ 64 := x.toNat_lt
  simp only [Model.shr]
  split
  · next hn =>
    have hmod : n.toUInt64.toNat % 64 = n := by
      rw [Nat.toUInt64, UInt64.toNat_ofNat']
      omega
    rw [← UInt64.toNat_inj, UInt64.toNat_shiftRight, hmod, Nat.shiftRight_eq_div_pow]
    simp only [UInt64.toNat_zero, Nat.div_eq_zero_iff]
    have : 0 < 2 ^ n := Nat.two_pow_pos n
    omega
  · next hn =>
    have : 2 ^ 64 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [true_iff]
    omega

/-- A number that fits `a` bytes fills the same chunk if it is serialized to more bytes. -/
theorem padRight_uintBytes (a b n : Nat) (h : n < 256 ^ a) (hab : a + b ≤ 40) :
    padRight 40 (uintBytes (a + b) n) = padRight 40 (uintBytes a n) := by
  rw [uintBytes_padded a b n h]
  simp only [padRight, List.length_append, length_uintBytes, List.length_replicate,
    List.append_assoc, List.replicate_append_replicate]
  congr 2
  omega

/-- The bytes that are copied to the start of a zeroed chunk, padded. -/
theorem copyAt_zero (src : Spec.Bytes) (h : src.length ≤ 40) :
    (Root.zero.copyAt 0 src).toList = padRight 40 src := by
  have := copyAt_padRight Root.zero [] src zero_toList_padRight (by simpa using h)
  simpa using this

/-- `basic(kind, x)` returns the value of `x` for the kind of an integer of at most 8 bytes, and
fails with `ErrRange` if `x` overflows the type. -/
theorem basic_spec (b : BasicType) (hb : b ≠ .boolean) (hsize : b.size ≤ 8) (x : UInt64) :
    if x.toNat < 2 ^ (8 * b.size) then
      Represents (Model.basic (kindOf (.basic b)) x) (.basic b) (.uint x.toNat) ∧
        (Model.basic (kindOf (.basic b)) x).err = none
    else Model.basic (kindOf (.basic b)) x = fail .range := by
  have hshr := shr_eq_zero_iff x (8 * b.size)
  simp only [Model.basic, size_kindOf_basic]
  split
  · next hx =>
    have hx' : x.toNat < 256 ^ b.size := by rwa [Nat.pow_mul] at hx
    have hvalue : Spec.basicValue b (.uint x.toNat) = some x.toNat := by
      cases b <;> first | exact absurd rfl hb | exact ite_eq_left hx'
    rw [ite_eq_right (by simpa using hshr.mpr hx)]
    refine ⟨⟨rfl, ?_⟩, rfl⟩
    rw [hashTreeRoot_basic, hvalue, Option.map_some, copyAt_zero _ (by simp [le64Bytes]),
      le64Bytes_eq]
    have := padRight_uintBytes b.size (8 - b.size) x.toNat hx' (by omega)
    rw [show b.size + (8 - b.size) = 8 by omega] at this
    rw [this]
  · next hx => rw [ite_eq_left (by simpa using mt hshr.mp hx)]

/-- `Bool` returns the value of its argument. -/
theorem bool_spec (b : Bool) :
    Represents (Model.Bool_ b) (.basic .boolean) (.boolean b) ∧ (Model.Bool_ b).err = none := by
  cases b
  all_goals
    refine ⟨⟨rfl, ?_⟩, rfl⟩
    rw [hashTreeRoot_basic]
    decide

/-- The limbs of a `uint256.Int` serialize to its value. -/
theorem limbs_bytes (x : Vector UInt64 4) :
    le64Bytes x[0] ++ le64Bytes x[1] ++ le64Bytes x[2] ++ le64Bytes x[3] =
      uintBytes 32 (limbsValue (some x)) := by
  have h0 := x[0].toNat_lt
  have h1 := x[1].toNat_lt
  have h2 := x[2].toNat_lt
  have h3 := x[3].toNat_lt
  rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl]
  simp only [uintBytes_add, le64Bytes_eq, limbsValue, List.append_assoc]
  congr 1
  · rw [← uintBytes_mod 8 (_ + _)]
    congr 1
    omega
  congr 1
  · rw [← uintBytes_mod 8 (_ / _)]
    congr 1
    omega
  congr 1
  · rw [← uintBytes_mod 8 (_ / _ / _)]
    congr 1
    omega
  · congr 1
    omega

/-- The root of `Uint256` is the serialization of the number, padded to a chunk. -/
theorem uint256_root (x : Option (Vector UInt64 4)) :
    (Model.Uint256 x).root.toList = padRight 40 (uintBytes 32 (limbsValue x)) := by
  cases x with
  | none => decide
  | some x =>
    simp only [Model.Uint256]
    rw [copyAt_zero _ (by simp [le64Bytes]), limbs_bytes]

/-- A `uint256.Int` is a number below `2 ^ 256`. -/
theorem limbsValue_lt (x : Option (Vector UInt64 4)) : limbsValue x < 2 ^ 256 := by
  cases x with
  | none => simp [limbsValue]
  | some x =>
    have h0 := x[0].toNat_lt
    have h1 := x[1].toNat_lt
    have h2 := x[2].toNat_lt
    have h3 := x[3].toNat_lt
    simp only [limbsValue]
    omega

/-- `Uint256` returns the value of its argument. -/
theorem uint256_spec (x : Option (Vector UInt64 4)) :
    Represents (Model.Uint256 x) (.basic .uint256) (.uint (limbsValue x)) ∧
      (Model.Uint256 x).err = none := by
  refine ⟨⟨rfl, ?_⟩, rfl⟩
  have hvalue : Spec.basicValue .uint256 (.uint (limbsValue x)) = some (limbsValue x) :=
    ite_eq_left (limbsValue_lt x)
  rw [hashTreeRoot_basic, hvalue, uint256_root]
  rfl

/-- `Uint128` is `Uint256` with another kind for the numbers below `2 ^ 128`, and fails with
`ErrRange` for the others. -/
theorem uint128_eq (x : Option (Vector UInt64 4)) :
    Model.Uint128 x =
      if limbsValue x < 2 ^ 128 then { Model.Uint256 x with kind := Model.kindUint128 }
      else fail .range := by
  cases x with
  | none => rfl
  | some x =>
    have h0 := x[0].toNat_lt
    have h1 := x[1].toNat_lt
    have high : x[2] ||| x[3] = 0 ↔ limbsValue (some x) < 2 ^ 128 := by
      rw [UInt64.or_eq_zero_iff, ← UInt64.toNat_inj, ← UInt64.toNat_inj]
      simp only [UInt64.toNat_zero, limbsValue]
      omega
    simp only [Model.Uint128, ne_eq, high, decide_not, Bool.not_eq_true', decide_eq_false_iff_not,
      ite_not]

/-- `Uint128` returns the value of its argument, and fails with `ErrRange` if it overflows. -/
theorem uint128_spec (x : Option (Vector UInt64 4)) :
    if limbsValue x < 2 ^ 128 then
      Represents (Model.Uint128 x) (.basic .uint128) (.uint (limbsValue x)) ∧
        (Model.Uint128 x).err = none
    else Model.Uint128 x = fail .range := by
  rw [uint128_eq]
  split
  · next hx =>
    refine ⟨⟨rfl, ?_⟩, rfl⟩
    have hvalue : Spec.basicValue .uint128 (.uint (limbsValue x)) = some (limbsValue x) :=
      ite_eq_left hx
    rw [hashTreeRoot_basic, hvalue, Option.map_some, uint256_root]
    exact congrArg some (padRight_uintBytes 16 16 _ hx (by omega)).symm
  · rfl

/-- The functions for basic values return the value of their argument, or `ErrRange`. -/
theorem basics_spec : Claims.Basics :=
  ⟨bool_spec, basic_spec .uint8 (by decide) (by decide), basic_spec .uint16 (by decide) (by decide),
    basic_spec .uint32 (by decide) (by decide),
    fun x => by
      have := basic_spec .uint64 (by decide) (by decide) x
      rwa [ite_eq_left (show x.toNat < 2 ^ (8 * BasicType.uint64.size) from x.toNat_lt)] at this,
    uint128_spec, uint256_spec⟩

end FvSsz2.Proofs.Sequences
