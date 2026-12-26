import FvSsz2.Proofs.All

/-!
# `Proofs.Determined`: a composite value of any origin

`SequenceErrors`, `ContainerErrors` and `ProgressiveContainerErrors` end in `∃ root, v = composite
root`, which leaves the root open, and `ListOf`, `ContainerOf` and the others take elements and
fields that represent a value of some type. A list can also hold a value that `FromRoot` made
from 40 bytes of any origin. Its root is fixed all the same: every composite value represents a
value of a legal type, the `Vector[byte, 40]` of its bytes, so that the typed statements apply to
it.

A reviewer of the statements wrote this proof.
-/

open FvSsz2 FvSsz2.Model FvSsz2.Spec FvSsz2.Claims

namespace FvSsz2.Proofs

private theorem flatMap_uintBytes : ∀ b : List UInt8,
    (b.map UInt8.toNat).flatMap (uintBytes 1) = b
  | [] => rfl
  | x :: b => by
    rw [List.map_cons, List.flatMap_cons, flatMap_uintBytes b]
    have : uintBytes 1 x.toNat = [x] := by
      have h := x.toNat_lt
      simp only [uintBytes, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
        List.map_nil, Nat.pow_zero, Nat.div_one]
      congr 1
      apply UInt8.toNat_inj.mp
      rw [UInt8.toNat_ofNat']
      omega
    rw [this]; rfl

/-- Every composite value is the value of a `Vector[byte, 40]`. -/
theorem represents_composite (r : Root) :
    Represents (composite r) (.vector byteType 40) (bytesValue r.toList) := by
  refine ⟨rfl, ?_⟩
  have len : r.toList.length = 40 := Vector.length_toList
  have values : basicValues .uint8 (r.toList.map fun x => SszValue.uint x.toNat) =
      some (r.toList.map UInt8.toNat) := by
    generalize r.toList = b
    induction b with
    | nil => rfl
    | cons x b ih =>
      unfold basicValues at ih ⊢
      rw [List.map_cons, List.mapM_cons, ih]
      have h : x.toNat < 256 ^ BasicType.uint8.size := x.toNat_lt
      simp [basicValue, h]
  have legal : (SszType.vector byteType 40).legal = true := by decide
  rw [hashTreeRoot, ite_eq_left legal, bytesValue, byteType, merkleRoot,
    ite_eq_right (by simp [len]), values, Option.bind_some, pack]
  have g : groups (bytesPerChunk / BasicType.uint8.size) (r.toList.map UInt8.toNat) =
      [r.toList.map UInt8.toNat] := by
    simp only [groups, List.length_map, len, bytesPerChunk, BasicType.size]
    show [((r.toList.map UInt8.toNat).drop (0 * 40)).take 40] = _
    rw [Nat.zero_mul, List.drop_zero, List.take_of_length_le (by simp [len])]
  rw [g, List.map_singleton, show BasicType.uint8.size = 1 from rfl, flatMap_uintBytes, padRight,
    len, show bytesPerChunk - 40 = 0 from rfl, List.replicate_zero, List.append_nil,
    FvSsz2.Proofs.merkleize_none, List.length_singleton,
    show EthLib.Serialization.Ssz.depthFor 1 = 0 from
      EthLib.Serialization.Ssz.depthFor_pow 0]
  rfl

/-- A value without an error that a caller can hold represents a value of a legal type, whether it
is a basic value or a composite one. -/
theorem composite_represents (r : Root) :
    ∃ (t : SszType) (x : SszValue), t.legal = true ∧ Represents (composite r) t x :=
  ⟨_, _, by decide, represents_composite r⟩

end FvSsz2.Proofs
