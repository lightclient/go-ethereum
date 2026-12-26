import FvSsz2.Proofs.Build.Good

/-!
# `Proofs.Build.Basic`: `build` for basic values and for bytes

A basic value goes to the function of its type: `Bool`, `Uint8` to `Uint64`, which take a
`uint64`, and `Uint128` and `Uint256`, which take the limbs of a `uint256.Int`. Vectors and lists
of `uint8` go to `ByteVector`, `ByteList` and `ProgressiveByteList`.
-/

namespace FvSsz2.Proofs

open Spec (SszType SszValue BasicType merkleRoot basicValue)
open Model (Value HashPairs fail)
open Claims (Represents IsRootOf maxLength)

/-! ## Basic values -/

/-- `build` is good for a boolean. -/
theorem good_boolean (hp : HashPairs) (basics : Claims.Basics) (b : Bool) :
    Good hp (.basic .boolean) (.boolean b) := by
  intro _ _
  have rep := (basics.1 b).1
  refine ⟨fun _ _ => ⟨_, by rw [build], rep⟩, fun v built _ => ?_⟩
  rw [build] at built
  cases built
  exact rep

/-- `build` is good for an unsigned integer, if the function of its type returns the value of the
package for a number in the range of the type, and fails for another one. -/
theorem good_uint {hp : HashPairs} {b : BasicType} {n : Nat} {v : Value} {limit bound : Nat}
    (built : build hp (.basic b) (.uint n) = if n < limit then some v else none)
    (size : 256 ^ b.size = bound) (fits : bound ≤ limit)
    (claim : n < limit →
      if n < bound then Represents v (.basic b) (.uint n) ∧ v.err = none else v = fail .range) :
    Good hp (.basic b) (.uint n) := by
  intro _ _
  constructor
  · intro _ ⟨root, spec⟩
    have range := lt_of_merkleRoot_uint spec
    rw [size] at range
    have small : n < limit := by omega
    have c := claim small
    rw [ite_eq_left range] at c
    exact ⟨v, by rw [built, ite_eq_left small], c.1⟩
  · intro w builtW noError
    rw [built] at builtW
    split at builtW
    · rename_i small
      cases builtW
      have c := claim small
      split at c
      · exact c.1
      · rw [c] at noError
        exact not_fail_of_Err noError
    · cases builtW

/-- The limbs of a number below `2 ^ 256` stand for the number. -/
theorem limbsValue_limbs {n : Nat} (h : n < 2 ^ 256) : Claims.limbsValue (some (limbs n)) = n := by
  show (UInt64.ofNat n).toNat + 2 ^ 64 * (UInt64.ofNat (n / 2 ^ 64)).toNat +
    2 ^ 128 * (UInt64.ofNat (n / 2 ^ 128)).toNat + 2 ^ 192 * (UInt64.ofNat (n / 2 ^ 192)).toNat = n
  simp only [UInt64.toNat_ofNat']
  omega

/-- `build` is good for an unsigned integer of every size. -/
theorem good_basic_uint (hp : HashPairs) (basics : Claims.Basics) (b : BasicType) (n : Nat) :
    Good hp (.basic b) (.uint n) := by
  obtain ⟨_, uint8, uint16, uint32, uint64, uint128, uint256⟩ := basics
  cases b with
  | boolean => exact good_of_none (by simp [build]) (by simp [merkleRoot, basicValue])
  | uint8 =>
    refine good_uint (limit := 2 ^ 64) (bound := 2 ^ 8) (by rw [build]) rfl (by decide)
      fun small => ?_
    have c := uint8 (UInt64.ofNat n)
    rwa [UInt64.toNat_ofNat_of_lt' small] at c
  | uint16 =>
    refine good_uint (limit := 2 ^ 64) (bound := 2 ^ 16) (by rw [build]) rfl (by decide)
      fun small => ?_
    have c := uint16 (UInt64.ofNat n)
    rwa [UInt64.toNat_ofNat_of_lt' small] at c
  | uint32 =>
    refine good_uint (limit := 2 ^ 64) (bound := 2 ^ 32) (by rw [build]) rfl (by decide)
      fun small => ?_
    have c := uint32 (UInt64.ofNat n)
    rwa [UInt64.toNat_ofNat_of_lt' small] at c
  | uint64 =>
    refine good_uint (limit := 2 ^ 64) (bound := 2 ^ 64) (by rw [build]) rfl (by decide)
      fun small => ?_
    have c := uint64 (UInt64.ofNat n)
    rw [UInt64.toNat_ofNat_of_lt' small] at c
    rwa [ite_eq_left small]
  | uint128 =>
    refine good_uint (limit := 2 ^ 256) (bound := 2 ^ 128) (by rw [build]) rfl (by decide)
      fun small => ?_
    have c := uint128 (some (limbs n))
    rwa [limbsValue_limbs small] at c
  | uint256 =>
    refine good_uint (limit := 2 ^ 256) (bound := 2 ^ 256) (by rw [build]) rfl (by decide)
      fun small => ?_
    have c := uint256 (some (limbs n))
    rw [limbsValue_limbs small] at c
    rwa [ite_eq_left small]

/-! ## Bytes -/

/-- The elements that `byteValues` reads bytes from are those bytes. -/
theorem byteValues_eq {xs : List SszValue} {bytes : List UInt8} (h : byteValues xs = some bytes) :
    xs = bytes.map fun b => SszValue.uint b.toNat := by
  induction xs generalizing bytes with
  | nil =>
    rw [byteValues] at h
    cases h
    rfl
  | cons x xs ih =>
    cases x with
    | uint n =>
      rw [byteValues] at h
      split at h
      · rename_i small
        obtain ⟨bs, rest, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [List.map_cons, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show n < 2 ^ 8 from small),
          ← ih rest]
      · cases h
    | _ => simp [byteValues] at h

/-- `byteValues` reads the bytes of elements that have a root as `uint8`. -/
theorem byteValues_of_roots {xs : List SszValue}
    (roots : ∀ x ∈ xs, ∃ r, merkleRoot (.basic .uint8) x = some r) :
    ∃ bytes, byteValues xs = some bytes := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨bytes, rest⟩ := ih fun y mem => roots y (List.mem_cons_of_mem _ mem)
    obtain ⟨r, root⟩ := roots x List.mem_cons_self
    cases x with
    | uint n =>
      have small : n < 256 := lt_of_merkleRoot_uint root
      exact ⟨UInt8.ofNat n :: bytes, by rw [byteValues, ite_eq_left small, rest]; rfl⟩
    | _ => simp [merkleRoot, basicValue] at root

/-- `build` is good for a sequence of `uint8`, if it passes the bytes to a function that returns the
root of the specification for as many bytes as fit the type, and fails for another number. -/
theorem good_bytes {hp : HashPairs} {t : SszType} {xs : List SszValue} {Fits : Nat → Prop}
    {call : List UInt8 → Option Value} (kind : kindOf t = Model.kindComposite)
    (built : build hp t (.sequence xs) = (byteValues xs).bind call)
    (spec : ∀ root, merkleRoot t (.sequence xs) = some root →
      Fits xs.length ∧ ∀ x ∈ xs, ∃ r, merkleRoot (.basic .uint8) x = some r)
    (claim : t.legal = true → ∀ bytes : List UInt8, bytes.length < 2 ^ 64 →
      ∃ v, call bytes = some v ∧ (Fits bytes.length → IsRootOf v t (Claims.bytesValue bytes)) ∧
        (¬ Fits bytes.length → ∃ err, v = fail err)) :
    Good hp t (.sequence xs) := by
  cases read : byteValues xs with
  | none =>
    refine good_of_not_built (by rw [built, read]; rfl) fun _ => ?_
    cases root : merkleRoot t (.sequence xs) with
    | none => rfl
    | some root =>
      obtain ⟨bytes, readable⟩ := byteValues_of_roots (spec _ root).2
      rw [read] at readable
      cases readable
  | some bytes =>
    intro legal lengths
    have elements := byteValues_eq read
    subst elements
    have count : bytes.length < 2 ^ 64 := by
      simp only [maxLength, List.length_map] at lengths
      omega
    exact good_of_claim (Fits := Fits bytes.length) kind (by rw [built, read]; rfl)
      (fun root h => by simpa using (spec root h).1) (claim legal bytes count) legal lengths

/-- `build` is good for a `Vector[uint8, N]`, which it passes to `ByteVector`. -/
theorem good_byteVector (hp : HashPairs) (byteVector : Claims.ByteVector hp) (length : Nat)
    (xs : List SszValue) : Good hp (.vector (.basic .uint8) length) (.sequence xs) := by
  by_cases small : length < 2 ^ 64
  · refine good_bytes (Fits := fun n => n = length) rfl (by rw [build, ite_eq_left small])
      (fun root spec => merkleRoot_vector spec) fun legal bytes count => ?_
    have nonzero : length ≠ 0 := by simpa [SszType.legal] using legal
    obtain ⟨v, called, claim⟩ := byteVector (UInt64.ofNat length) bytes count
    rw [ite_eq_right (ofNat_ne_zero small nonzero), UInt64.toNat_ofNat_of_lt' small] at claim
    refine ⟨v, called, fun fits => ?_, fun fits => ?_⟩
    · rwa [ite_eq_right (fun h => h fits)] at claim
    · rw [ite_eq_left fits] at claim
      exact ⟨_, claim⟩
  · exact good_of_not_built (by rw [build, ite_eq_right small]) fun param => by
      rw [Claims.maxParam] at param
      omega

/-- `build` is good for a `List[uint8, N]`, which it passes to `ByteList`. -/
theorem good_byteList (hp : HashPairs) (byteList : Claims.ByteList hp) (limit : Nat)
    (xs : List SszValue) : Good hp (.list (.basic .uint8) limit) (.sequence xs) := by
  by_cases small : limit < 2 ^ 64
  · refine good_bytes (Fits := fun n => ¬ limit < n) rfl (by rw [build, ite_eq_left small])
      (fun root spec => merkleRoot_list spec) fun _ bytes count => ?_
    obtain ⟨v, called, claim⟩ := byteList (UInt64.ofNat limit) [bytes] (by simpa using count)
    rw [UInt64.toNat_ofNat_of_lt' small, List.flatten_singleton] at claim
    refine ⟨v, called, fun fits => ?_, fun fits => ?_⟩
    · rwa [ite_eq_right fits] at claim
    · rw [ite_eq_left (Classical.not_not.mp fits)] at claim
      exact ⟨_, claim⟩
  · exact good_of_not_built (by rw [build, ite_eq_right small]) fun param => by
      rw [Claims.maxParam] at param
      omega

/-- `build` is good for a `ProgressiveList[uint8]`, which it passes to `ProgressiveByteList`. -/
theorem good_progressiveByteList (hp : HashPairs)
    (progressiveByteList : Claims.ProgressiveByteList hp) (xs : List SszValue) :
    Good hp (.progressiveList (.basic .uint8)) (.sequence xs) := by
  refine good_bytes (Fits := fun _ => True) rfl (by rw [build])
    (fun root spec => ⟨trivial, merkleRoot_progressiveList spec⟩) fun _ bytes count => ?_
  obtain ⟨v, called, claim⟩ := progressiveByteList [bytes] (by simpa using count)
  rw [List.flatten_singleton, ite_eq_right (by omega)] at claim
  exact ⟨v, called, fun _ => claim, fun fits => absurd trivial fits⟩

end FvSsz2.Proofs
