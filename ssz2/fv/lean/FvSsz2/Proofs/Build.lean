import FvSsz2.Proofs.Build.Basic
import FvSsz2.Proofs.Build.Sequence
import FvSsz2.Proofs.Build.Composite

/-!
# `Proofs.Build`: hashing a typed value with the functions of the package

`FvSsz2.build` hashes a value of an SSZ type the way a user of package `ssz2` does. This module
proves `Claims.Build` and `Claims.BuildSound` from the statements about the single exported
functions, which it takes as hypotheses: for a legal type, `build` returns the root of the
specification for every value of the type, and no root for anything else.

`build` and `Spec.merkleRoot` recurse on the value. The proof is an induction on the value, for
all types at once, of `Good hp t x` (`Proofs/Build/Good.lean`). Each shape of a value goes with a
few types, which the modules under `Proofs/Build` treat one by one; for the other types neither
`build` nor the specification gives anything.
-/

namespace FvSsz2.Proofs

open Spec (SszType SszValue merkleRoot basicValue)
open Model (HashPairs)

/-- Induction on values: a property holds for every value if it holds for a value whenever it
holds for the elements, the fields or the value of a union that the value is made of. -/
theorem sszValue_induction {P : SszValue → Prop} (boolean : ∀ b, P (.boolean b))
    (uint : ∀ n, P (.uint n)) (sequence : ∀ xs, (∀ x ∈ xs, P x) → P (.sequence xs))
    (bits : ∀ bs, P (.bits bs)) (container : ∀ xs, (∀ x ∈ xs, P x) → P (.container xs))
    (unionNone : ∀ selector, P (.union selector none))
    (unionSome : ∀ selector x, P x → P (.union selector (some x))) (x : SszValue) : P x :=
  SszValue.rec (motive_1 := P) (motive_2 := fun xs => ∀ x ∈ xs, P x)
    (motive_3 := fun value => ∀ x, value = some x → P x) boolean uint sequence bits container
    (fun selector value ih => by
      cases value with
      | none => exact unionNone selector
      | some x => exact unionSome selector x (ih x rfl))
    (fun x mem => by cases mem)
    (fun head tail ihHead ihTail x mem => by
      cases mem with
      | head => exact ihHead
      | tail _ mem => exact ihTail x mem)
    (fun x eq => by cases eq)
    (fun val ih x eq => by
      cases eq
      exact ih)
    x

/-- `build` is good for every type and every value. -/
theorem good (hp : HashPairs) (basics : Claims.Basics) (byteVector : Claims.ByteVector hp)
    (byteList : Claims.ByteList hp) (progressiveByteList : Claims.ProgressiveByteList hp)
    (bitvector : Claims.Bitvector hp) (bitlist : Claims.Bitlist hp)
    (progressiveBitlist : Claims.ProgressiveBitlist hp) (listOf : Claims.ListOf)
    (vectorOf : Claims.VectorOf) (progressiveListOf : Claims.ProgressiveListOf)
    (sequenceErrors : Claims.SequenceErrors) (containerOf : Claims.ContainerOf)
    (containerErrors : Claims.ContainerErrors)
    (newProgressiveContainerLegal : Claims.NewProgressiveContainerLegal)
    (progressiveContainerOf : Claims.ProgressiveContainerOf)
    (progressiveContainerErrors : Claims.ProgressiveContainerErrors) (newUnion : Claims.NewUnion)
    (newCompatibleUnion : Claims.NewCompatibleUnion) (unionOf : Claims.UnionOf)
    (compatibleUnionOf : Claims.CompatibleUnionOf) (unionErrors : Claims.UnionErrors)
    (x : SszValue) : ∀ t, Good hp t x := by
  induction x using sszValue_induction with
  | boolean b =>
    intro t
    cases t with
    | basic kind =>
      cases kind with
      | boolean => exact good_boolean hp basics b
      | _ => exact good_of_none (by simp [build]) (by simp [merkleRoot, basicValue])
    | _ => exact good_of_none (by simp [build]) (by simp [merkleRoot])
  | uint n =>
    intro t
    cases t with
    | basic kind => exact good_basic_uint hp basics kind n
    | _ => exact good_of_none (by simp [build]) (by simp [merkleRoot])
  | sequence xs ih =>
    intro t
    cases t with
    | basic kind =>
      cases kind <;> exact good_of_none (by simp [build]) (by simp [merkleRoot, basicValue])
    | vector elem length =>
      by_cases bytes : elem = .basic .uint8
      · subst bytes
        exact good_byteVector hp byteVector length xs
      · exact good_vector hp vectorOf sequenceErrors bytes length fun x mem => ih x mem elem
    | list elem limit =>
      by_cases bytes : elem = .basic .uint8
      · subst bytes
        exact good_byteList hp byteList limit xs
      · exact good_list hp listOf sequenceErrors bytes limit fun x mem => ih x mem elem
    | progressiveList elem =>
      by_cases bytes : elem = .basic .uint8
      · subst bytes
        exact good_progressiveByteList hp progressiveByteList xs
      · exact good_progressiveList hp progressiveListOf sequenceErrors bytes
          fun x mem => ih x mem elem
    | _ => exact good_of_none (by simp [build]) (by simp [merkleRoot])
  | bits bs =>
    intro t
    cases t with
    | basic kind =>
      cases kind <;> exact good_of_none (by simp [build]) (by simp [merkleRoot, basicValue])
    | bitvector length => exact good_bitvector hp bitvector length bs
    | bitlist limit => exact good_bitlist hp bitlist limit bs
    | progressiveBitlist => exact good_progressiveBitlist hp progressiveBitlist bs
    | _ => exact good_of_none (by simp [build]) (by simp [merkleRoot])
  | container xs ih =>
    intro t
    cases t with
    | basic kind =>
      cases kind <;> exact good_of_none (by simp [build]) (by simp [merkleRoot, basicValue])
    | container types => exact good_container hp containerOf containerErrors types ih
    | progressiveContainer activeFields types =>
      exact good_progressiveContainer hp newProgressiveContainerLegal progressiveContainerOf
        progressiveContainerErrors activeFields types ih
    | _ => exact good_of_none (by simp [build]) (by simp [merkleRoot])
  | unionNone selector =>
    intro t
    cases t with
    | basic kind =>
      cases kind <;> exact good_of_none (by simp [build]) (by simp [merkleRoot, basicValue])
    | union options => exact good_unionNone hp newUnion unionOf options selector
    | _ => exact good_of_none (by simp [build]) (by simp [merkleRoot])
  | unionSome selector x ih =>
    intro t
    cases t with
    | basic kind =>
      cases kind <;> exact good_of_none (by simp [build]) (by simp [merkleRoot, basicValue])
    | union options => exact good_unionSome hp newUnion unionOf unionErrors options selector ih
    | compatibleUnion options =>
      exact good_compatibleUnion hp newCompatibleUnion compatibleUnionOf unionErrors options
        selector ih
    | _ => exact good_of_none (by simp [build]) (by simp [merkleRoot])

-- The statement lists `Claims.NewProgressiveContainerPanics` with the other statements about the
-- exported functions. The proof does not use it: `Claims.BuildSound` is about legal types only.
set_option linter.unusedVariables false in
/-- Hashing a value of a legal type with the functions of the package gives the `hash_tree_root`
of the specification, and the functions return no root for anything else. -/
theorem build (hp : Model.HashPairs) (basics : Claims.Basics)
    (byteVector : Claims.ByteVector hp) (byteList : Claims.ByteList hp)
    (progressiveByteList : Claims.ProgressiveByteList hp) (bitvector : Claims.Bitvector hp)
    (bitlist : Claims.Bitlist hp) (progressiveBitlist : Claims.ProgressiveBitlist hp)
    (listOf : Claims.ListOf) (vectorOf : Claims.VectorOf)
    (progressiveListOf : Claims.ProgressiveListOf) (sequenceErrors : Claims.SequenceErrors)
    (containerOf : Claims.ContainerOf) (containerErrors : Claims.ContainerErrors)
    (newProgressiveContainerLegal : Claims.NewProgressiveContainerLegal)
    (newProgressiveContainerPanics : Claims.NewProgressiveContainerPanics)
    (progressiveContainerOf : Claims.ProgressiveContainerOf)
    (progressiveContainerErrors : Claims.ProgressiveContainerErrors)
    (newUnion : Claims.NewUnion) (newCompatibleUnion : Claims.NewCompatibleUnion)
    (unionOf : Claims.UnionOf) (compatibleUnionOf : Claims.CompatibleUnionOf)
    (unionErrors : Claims.UnionErrors) :
    Claims.Build hp ∧ Claims.BuildSound hp := by
  have all := good hp basics byteVector byteList progressiveByteList bitvector bitlist
    progressiveBitlist listOf vectorOf progressiveListOf sequenceErrors containerOf containerErrors
    newProgressiveContainerLegal progressiveContainerOf progressiveContainerErrors newUnion
    newCompatibleUnion unionOf compatibleUnionOf unionErrors
  constructor
  · intro t x root param lengths spec
    obtain ⟨legal, inner⟩ := hashTreeRoot_eq_some.mp spec
    obtain ⟨v, built, rep⟩ := (all x t legal lengths).1 param ⟨root, inner⟩
    refine ⟨v, built, err_of_represents rep, rep.1, ?_⟩
    have same := rep.2
    rw [spec] at same
    exact (Option.some.inj same).symm
  · intro t x v legal lengths built noError
    exact ((all x t legal lengths).2 v built noError).2

end FvSsz2.Proofs
