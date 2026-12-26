import FvSsz2.Proofs.Build.Bits
import FvSsz2.Proofs.Build.Good

/-!
# `Proofs.Build.Sequence`: `build` for vectors, lists and bitfields

A vector, list or progressive list of anything but `uint8` is made with `NewVector`, `NewList` or
`NewProgressiveList`: `build` adds the value of every element with `Append` and takes `Value()`.
The bits of a bitfield are packed and go to `Bitvector`, `Bitlist` or `ProgressiveBitlist`.
-/

namespace FvSsz2.Proofs

open Spec (SszType SszValue merkleRoot)
open Model (Value HashPairs fail)
open Claims (IsRootOf RepresentAll maxParam maxLength)

/-! ## Vectors and lists -/

/-- A list or vector whose `Value()` has no error holds no value with an error. -/
theorem errors_of_sequenceValue (sequenceErrors : Claims.SequenceErrors) {s : Model.Sequence}
    {vs : List Value} {v : Value}
    (made : (∃ kind max, s = Model.NewVector kind max ∨ s = Model.NewList kind max) ∨
      (∃ kind, s = Model.NewProgressiveList kind))
    (value : Claims.sequenceValue s vs = some v) (noError : v.Err = none) :
    ∀ w ∈ vs, w.Err = none := by
  obtain ⟨v', value', claim⟩ := sequenceErrors s vs made
  rw [value] at value'
  cases value'
  split at claim
  · rw [claim] at noError
    exact not_fail_of_Err noError
  · split at claim
    · rw [claim] at noError
      exact not_fail_of_Err noError
    · exact errors_of_appendError ‹_›

/-- `build` is good for a sequence `s` that it adds the elements to with `Append`, if `Value()`
returns the root of the specification for as many elements as fit the type, and fails for another
number. -/
theorem good_sequence {hp : HashPairs} {t elem : SszType} {s : Model.Sequence}
    {xs : List SszValue} {Fits : Prop} (ih : ∀ x ∈ xs, Good hp elem x)
    (kind : kindOf t = Model.kindComposite) (elemLegal : t.legal = true → elem.legal = true)
    (elemParam : maxParam t < 2 ^ 64 → maxParam elem < 2 ^ 64)
    (built : build hp t (.sequence xs) = (buildAll hp elem xs).bind (Claims.sequenceValue s))
    (spec : ∀ root, merkleRoot t (.sequence xs) = some root →
      Fits ∧ ∀ x ∈ xs, ∃ r, merkleRoot elem x = some r)
    (claim : t.legal = true → xs.length < 2 ^ 64 → ∀ vs, RepresentAll vs elem xs →
      ∃ v, Claims.sequenceValue s vs = some v ∧ (Fits → IsRootOf v t (.sequence xs)) ∧
        (¬ Fits → ∃ err, v = fail err))
    (errors : ∀ vs v, Claims.sequenceValue s vs = some v → v.Err = none →
      ∀ w ∈ vs, w.Err = none) :
    Good hp t (.sequence xs) := by
  intro legal lengths
  rw [maxLength] at lengths
  constructor
  · intro param ⟨root, hroot⟩
    obtain ⟨fits, roots⟩ := spec root hroot
    obtain ⟨vs, builtAll, rep⟩ :=
      buildAll_complete ih (elemLegal legal) (elemParam param) (by omega) roots
    obtain ⟨v, value, ok, _⟩ := claim legal (by omega) vs rep
    exact ⟨v, by rw [built, builtAll]; exact value, represents_of_isRootOf (ok fits) kind⟩
  · intro v builtV noError
    rw [built] at builtV
    obtain ⟨vs, builtAll, value⟩ := Option.bind_eq_some_iff.mp builtV
    have rep := buildAll_sound ih (elemLegal legal) (by omega) builtAll
      (errors vs v value noError)
    obtain ⟨v', value', ok, bad⟩ := claim legal (by omega) vs rep
    rw [value] at value'
    cases value'
    by_cases fits : Fits
    · exact represents_of_isRootOf (ok fits) kind
    · obtain ⟨err, rfl⟩ := bad fits
      exact not_fail_of_Err noError

/-- `build` is good for a vector of anything but `uint8`, which it makes with `NewVector`. -/
theorem good_vector (hp : HashPairs) (vectorOf : Claims.VectorOf)
    (sequenceErrors : Claims.SequenceErrors) {elem : SszType} (notBytes : elem ≠ .basic .uint8)
    (length : Nat) {xs : List SszValue} (ih : ∀ x ∈ xs, Good hp elem x) :
    Good hp (.vector elem length) (.sequence xs) := by
  by_cases small : length < 2 ^ 64
  · refine good_sequence (Fits := xs.length = length) ih rfl
      (fun legal => by simp [SszType.legal] at legal; exact legal.2)
      (fun param => by rw [maxParam] at param; omega)
      (by rw [build.eq_11 _ _ _ _ notBytes, ite_eq_left small, appendElements_value])
      (fun root spec => merkleRoot_vector spec) (fun legal _ vs rep => ?_)
      (fun vs v => errors_of_sequenceValue sequenceErrors (Or.inl ⟨_, _, Or.inl rfl⟩))
    have ⟨nonzero, elemLegal⟩ : length ≠ 0 ∧ elem.legal = true := by
      simpa [SszType.legal] using legal
    obtain ⟨v, value, claim⟩ := vectorOf elem (UInt64.ofNat length) vs xs elemLegal rep
    rw [ite_eq_right (ofNat_ne_zero small nonzero), UInt64.toNat_ofNat_of_lt' small] at claim
    refine ⟨v, value, fun fits => ?_, fun fits => ?_⟩
    · rwa [ite_eq_right (fun h => h fits)] at claim
    · rw [ite_eq_left fits] at claim
      exact ⟨_, claim⟩
  · exact good_of_not_built (by rw [build.eq_11 _ _ _ _ notBytes, ite_eq_right small])
      fun param => by
        rw [maxParam] at param
        omega

/-- `build` is good for a list of anything but `uint8`, which it makes with `NewList`. -/
theorem good_list (hp : HashPairs) (listOf : Claims.ListOf)
    (sequenceErrors : Claims.SequenceErrors) {elem : SszType} (notBytes : elem ≠ .basic .uint8)
    (limit : Nat) {xs : List SszValue} (ih : ∀ x ∈ xs, Good hp elem x) :
    Good hp (.list elem limit) (.sequence xs) := by
  by_cases small : limit < 2 ^ 64
  · refine good_sequence (Fits := ¬ limit < xs.length) ih rfl
      (fun legal => by simpa [SszType.legal] using legal)
      (fun param => by rw [maxParam] at param; omega)
      (by rw [build.eq_12 _ _ _ _ notBytes, ite_eq_left small, appendElements_value])
      (fun root spec => merkleRoot_list spec) (fun legal _ vs rep => ?_)
      (fun vs v => errors_of_sequenceValue sequenceErrors (Or.inl ⟨_, _, Or.inr rfl⟩))
    have elemLegal : elem.legal = true := by simpa [SszType.legal] using legal
    obtain ⟨v, value, claim⟩ := listOf elem (UInt64.ofNat limit) vs xs elemLegal rep
    rw [UInt64.toNat_ofNat_of_lt' small] at claim
    refine ⟨v, value, fun fits => ?_, fun fits => ?_⟩
    · rwa [ite_eq_right fits] at claim
    · rw [ite_eq_left (Classical.not_not.mp fits)] at claim
      exact ⟨_, claim⟩
  · exact good_of_not_built (by rw [build.eq_12 _ _ _ _ notBytes, ite_eq_right small])
      fun param => by
        rw [maxParam] at param
        omega

/-- `build` is good for a progressive list of anything but `uint8`, which it makes with
`NewProgressiveList`. -/
theorem good_progressiveList (hp : HashPairs) (progressiveListOf : Claims.ProgressiveListOf)
    (sequenceErrors : Claims.SequenceErrors) {elem : SszType} (notBytes : elem ≠ .basic .uint8)
    {xs : List SszValue} (ih : ∀ x ∈ xs, Good hp elem x) :
    Good hp (.progressiveList elem) (.sequence xs) := by
  refine good_sequence (Fits := True) ih rfl (fun legal => by simpa [SszType.legal] using legal)
    (fun param => by rwa [maxParam] at param)
    (by rw [build.eq_13 _ _ _ notBytes, appendElements_value])
    (fun root spec => ⟨trivial, merkleRoot_progressiveList spec⟩) (fun legal count vs rep => ?_)
    (fun vs v => errors_of_sequenceValue sequenceErrors (Or.inr ⟨_, rfl⟩))
  have elemLegal : elem.legal = true := by simpa [SszType.legal] using legal
  obtain ⟨v, value, claim⟩ := progressiveListOf elem vs xs elemLegal rep count
  exact ⟨v, value, fun _ => claim, fun fits => absurd trivial fits⟩

/-! ## Bitfields -/

/-- `build` is good for a bitvector, which it passes to `Bitvector`. -/
theorem good_bitvector (hp : HashPairs) (bitvector : Claims.Bitvector hp) (length : Nat)
    (bits : List Bool) : Good hp (.bitvector length) (.bits bits) := by
  by_cases ok : length < 2 ^ 64 ∧ bits.length = length
  · obtain ⟨small, rfl⟩ := ok
    intro legal lengths
    have nonzero : bits.length ≠ 0 := by simpa [SszType.legal] using legal
    obtain ⟨v, called, claim⟩ := bitvector (UInt64.ofNat bits.length) (packBitBytes bits)
      (Nat.lt_of_le_of_lt (length_packBitBytes_le bits) small)
    rw [ite_eq_right (ofNat_ne_zero small nonzero), UInt64.toNat_ofNat_of_lt' small,
      bitsError_packBitBytes, unpackBits_packBitBytes] at claim
    exact good_of_claim (Fits := True) rfl (by rw [build, ite_eq_left ⟨small, rfl⟩])
      (fun _ _ => trivial) ⟨v, called, fun _ => claim, fun fits => absurd trivial fits⟩ legal
      lengths
  · refine good_of_not_built (by rw [build, ite_eq_right ok]) fun param => ?_
    rw [maxParam] at param
    rw [merkleRoot, ite_eq_left (fun eq => ok ⟨param, eq⟩)]

/-- `build` is good for a bitlist, which it passes to `Bitlist`. -/
theorem good_bitlist (hp : HashPairs) (bitlist : Claims.Bitlist hp) (limit : Nat)
    (bits : List Bool) : Good hp (.bitlist limit) (.bits bits) := by
  intro legal lengths
  have count : bits.length < 2 ^ 64 := by rwa [maxLength] at lengths
  by_cases small : limit < 2 ^ 64
  · obtain ⟨v, called, claim⟩ := bitlist (UInt64.ofNat limit) (UInt64.ofNat bits.length)
      (packBitBytes bits) (Nat.lt_of_le_of_lt (length_packBitBytes_le bits) count)
    have compare : UInt64.ofNat limit < UInt64.ofNat bits.length ↔ limit < bits.length := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' small,
        UInt64.toNat_ofNat_of_lt' count]
    rw [UInt64.toNat_ofNat_of_lt' small, UInt64.toNat_ofNat_of_lt' count, bitsError_packBitBytes,
      unpackBits_packBitBytes] at claim
    refine good_of_claim (Fits := ¬ limit < bits.length) rfl
      (by rw [build, ite_eq_left ⟨small, count⟩]) (fun root spec over => ?_)
      ⟨v, called, fun fits => ?_, fun fits => ?_⟩ legal lengths
    · rw [merkleRoot, ite_eq_left over] at spec
      cases spec
    · rwa [ite_eq_right (fun over => fits (compare.mp over))] at claim
    · rw [ite_eq_left (compare.mpr (Classical.not_not.mp fits))] at claim
      exact ⟨_, claim⟩
  · exact good_of_not_built (by rw [build, ite_eq_right (fun ok => small ok.1)])
      (fun param => by rw [maxParam] at param; omega) legal lengths

/-- `build` is good for a progressive bitlist, which it passes to `ProgressiveBitlist`. -/
theorem good_progressiveBitlist (hp : HashPairs)
    (progressiveBitlist : Claims.ProgressiveBitlist hp) (bits : List Bool) :
    Good hp .progressiveBitlist (.bits bits) := by
  intro legal lengths
  have count : bits.length < 2 ^ 64 := by rwa [maxLength] at lengths
  obtain ⟨v, called, claim⟩ := progressiveBitlist (UInt64.ofNat bits.length) (packBitBytes bits)
    (Nat.lt_of_le_of_lt (length_packBitBytes_le bits) count)
  rw [UInt64.toNat_ofNat_of_lt' count, bitsError_packBitBytes, unpackBits_packBitBytes] at claim
  exact good_of_claim (Fits := True) rfl (by rw [build, ite_eq_left count]) (fun _ _ => trivial)
    ⟨v, called, fun _ => claim, fun fits => absurd trivial fits⟩ legal lengths

end FvSsz2.Proofs
