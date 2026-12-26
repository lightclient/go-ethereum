import FvSsz2.Proofs.Bridge
import FvSsz2.Proofs.Sequences.Elements
import FvSsz2.Proofs.Sequences.Value

/-!
# `Sequences.Lists`: vectors, lists and progressive lists

The laws of `Claims.BinaryTree` and `Claims.ProgressiveTree` give the trees that `Sequences.Append`
and `Sequences.Value` ask for (`binaryChunkTree`, `progressiveChunkTree`). The rest joins what
`Value()` returns to the specification.
-/

namespace FvSsz2.Proofs.Sequences

open EthLib.Serialization.Ssz (depthFor padded subtreeRoot progressiveRoot)
open Spec (SszType SszValue)
open Model (Root Value Kind Tree Sequence rootEnv composite fail)
open Claims (RepresentAll IsRootOf appendAll appendError sequenceValue)

/-! ## The trees -/

/-- The root of a binary tree of the given depth over the chunks, which are padded with zeroed
ones. -/
def binaryRoot (depth : Nat) (chunks : List Root) : Root :=
  subtreeRoot Model.hash depth (padded Root.zero chunks.toArray)

/-- The tree of a vector or list. -/
theorem binaryChunkTree (lawful : Claims.EnvLawful rootEnv) (binaryTree : Claims.BinaryTree) :
    ∃ Holds : Tree Root → List Root → Prop,
      ChunkTree Holds binaryRoot ∧ Holds (Tree.new Root.zero 64) [] := by
  obtain ⟨Holds, laws⟩ := binaryTree Root rootEnv lawful
  refine ⟨Holds, ⟨?_, laws.root⟩, laws.new⟩
  intro t chunks chunk hholds hroom
  obtain ⟨t', hadd, hholds'⟩ := laws.add t chunks [chunk] 0 hholds (by omega) (Nat.mod_one _)
    (Nat.le_refl 1) hroom
  exact ⟨t', hadd, by simpa using hholds'⟩

/-- The tree of a progressive list. -/
theorem progressiveChunkTree (lawful : Claims.EnvLawful rootEnv)
    (progressiveTree : Claims.ProgressiveTree) :
    ∃ Holds : Tree Root → List Root → Prop,
      ChunkTree Holds (fun _ chunks => progressiveRoot Model.hash Root.zero chunks) ∧
        Holds (Tree.new Root.zero 96 true) [] := by
  obtain ⟨Holds, laws⟩ := progressiveTree Root rootEnv lawful
  refine ⟨fun t chunks => Holds t chunks ∧ t.stack.size = 96,
    ⟨?_, fun t chunks depth hholds _ _ => laws.root t chunks depth hholds.1⟩,
    laws.new96, by simp [Tree.new]⟩
  intro t chunks chunk hholds hroom
  obtain ⟨t', hadd, hholds', hstack⟩ := laws.add t chunks chunk hholds.1 (.inl ⟨hholds.2, hroom⟩)
  exact ⟨t', hadd, hholds', hstack.trans hholds.2⟩

/-! ## Values of valid elements -/

/-- `NewList(kind, limit)` with the elements of a list returns the value of the list. -/
theorem listOf_spec (hash : Claims.Hash) (lawful : Claims.EnvLawful rootEnv)
    (chunkCount : Claims.ChunkCount) (treeDepth : Claims.TreeDepth) (mixIn : Claims.MixIn)
    (binaryTree : Claims.BinaryTree) : Claims.ListOf := by
  intro elem limit vs xs legal hrep
  have hsize := size_kindOf_ne_zero elem
  have hlen := length_of_representAll hrep
  obtain ⟨Holds, tree, hnew⟩ := binaryChunkTree lawful binaryTree
  obtain ⟨v, hv, hresult⟩ := sequenceValue_spec chunkCount treeDepth tree
    (s := Model.NewList (kindOf elem) limit) hsize (by simp [Model.NewList])
    (Packed.new _ hsize rfl rfl rfl rfl hnew) vs
  refine ⟨v, hv, ?_⟩
  simp only [Model.NewList, appendError_representAll hrep _ _ 0 (Nat.zero_le _), Nat.zero_add,
    Bool.false_eq_true, false_and, ite_false] at hresult
  by_cases hlimit : limit.toNat < xs.length
  · rw [ite_eq_left hlimit] at hresult ⊢
    exact hresult
  · rw [ite_eq_right hlimit] at hresult ⊢
    obtain ⟨chunks, count, hchunks, hcount, rfl⟩ := hresult
    refine ⟨_, rfl, ?_⟩
    have hfits : (seqChunks (kindOf elem) vs).length ≤
        limit.toNat.ceilDiv (40 / (kindOf elem).size) := by
      rw [length_seqChunks]
      exact ceilDiv_le_ceilDiv _ (by omega)
    rw [hashTreeRoot_list elem limit.toNat xs legal hlimit, elementChunks_eq legal hrep,
      Option.bind_some, merkleize_some _ _ hfits, Option.map_some, (mixIn _ _).1, binaryRoot,
      subtreeRoot_toList hash, hchunks, hcount, hlen]
    rfl

/-- `NewVector(kind, length)` with the elements of a vector returns the value of the vector. -/
theorem vectorOf_spec (hash : Claims.Hash) (lawful : Claims.EnvLawful rootEnv)
    (chunkCount : Claims.ChunkCount) (treeDepth : Claims.TreeDepth)
    (binaryTree : Claims.BinaryTree) : Claims.VectorOf := by
  intro elem length vs xs legal hrep
  have hsize := size_kindOf_ne_zero elem
  have hlen := length_of_representAll hrep
  obtain ⟨Holds, tree, hnew⟩ := binaryChunkTree lawful binaryTree
  have hpacked : Packed Holds (Model.NewVector (kindOf elem) length) [] :=
    Packed.new _ hsize rfl rfl rfl rfl hnew
  by_cases hzero : length = 0
  · obtain ⟨s', hs', htype, _⟩ := appendAll_spec tree hsize vs hpacked
    exact ⟨_, sequenceValue_illegal ⟨s', hs', htype⟩ (.inr ⟨rfl, hzero⟩),
      by rw [ite_eq_left hzero]⟩
  · obtain ⟨v, hv, hresult⟩ := sequenceValue_spec chunkCount treeDepth tree hsize
      (fun h => hzero h.2) hpacked vs
    refine ⟨v, hv, ?_⟩
    rw [ite_eq_right hzero]
    simp only [Model.NewVector, appendError_representAll hrep _ _ 0 (Nat.zero_le _), Nat.zero_add,
      true_and, ite_true, hlen] at hresult
    by_cases hlong : length.toNat < xs.length
    · rw [ite_eq_left hlong] at hresult
      rw [ite_eq_left (Nat.ne_of_gt hlong)]
      exact hresult
    · rw [ite_eq_right hlong] at hresult
      by_cases hshort : xs.length ≠ length.toNat
      · simp only [ite_eq_left hshort] at hresult ⊢
        exact hresult
      · simp only [ite_eq_right hshort] at hresult ⊢
        obtain ⟨chunks, count, hchunks, _, rfl⟩ := hresult
        have hlength : xs.length = length.toNat := Decidable.not_not.mp hshort
        have hzero' : length.toNat ≠ 0 := fun h => hzero (UInt64.toNat_inj.mp h)
        refine ⟨_, rfl, ?_⟩
        rw [hashTreeRoot_vector elem length.toNat xs legal hzero' hlength,
          elementChunks_eq legal hrep, Option.bind_some, merkleize_none, length_seqChunks, hlen,
          hlength, binaryRoot, subtreeRoot_toList hash, hchunks]
        rfl

/-- `NewProgressiveList(kind)` with the elements of a list returns the value of the list. -/
theorem progressiveListOf_spec (hash : Claims.Hash) (lawful : Claims.EnvLawful rootEnv)
    (chunkCount : Claims.ChunkCount) (treeDepth : Claims.TreeDepth) (mixIn : Claims.MixIn)
    (progressiveTree : Claims.ProgressiveTree) : Claims.ProgressiveListOf := by
  intro elem vs xs legal hrep hmax
  have hsize := size_kindOf_ne_zero elem
  have hlen := length_of_representAll hrep
  obtain ⟨Holds, tree, hnew⟩ := progressiveChunkTree lawful progressiveTree
  obtain ⟨v, hv, hresult⟩ := sequenceValue_spec chunkCount treeDepth tree
    (s := Model.NewProgressiveList (kindOf elem)) hsize (by simp [Model.NewProgressiveList])
    (Packed.new _ hsize rfl rfl rfl rfl hnew) vs
  refine ⟨v, hv, ?_⟩
  have hlimit : ¬ Model.maxUint64.toNat < xs.length := by
    have : Model.maxUint64.toNat = 2 ^ 64 - 1 := by decide
    omega
  simp only [Model.NewProgressiveList, appendError_representAll hrep _ _ 0 (Nat.zero_le _),
    Nat.zero_add, Bool.false_eq_true, false_and, ite_false, hlimit] at hresult
  obtain ⟨chunks, count, hchunks, hcount, rfl⟩ := hresult
  refine ⟨_, rfl, ?_⟩
  rw [hashTreeRoot_progressiveList elem xs legal, elementChunks_eq legal hrep, Option.map_some,
    (mixIn _ _).1, progressiveRoot_toList hash, hchunks, hcount, hlen]

/-! ## Values of any elements -/

/-- A list or vector never panics, and returns the first error or a root. -/
theorem sequenceErrors_spec (lawful : Claims.EnvLawful rootEnv) (chunkCount : Claims.ChunkCount)
    (treeDepth : Claims.TreeDepth) (binaryTree : Claims.BinaryTree)
    (progressiveTree : Claims.ProgressiveTree) : Claims.SequenceErrors := by
  intro s vs hs
  -- Every new sequence has a tree without chunks.
  obtain ⟨Holds, treeRoot, tree, hpacked, hused⟩ :
      ∃ (Holds : Tree Root → List Root → Prop) (treeRoot : Nat → List Root → Root),
        ChunkTree Holds treeRoot ∧ (s.kind.size ≠ 0 → Packed Holds s []) ∧ s.used = 0 := by
    rcases hs with ⟨kind, max, rfl | rfl⟩ | ⟨kind, rfl⟩
    · obtain ⟨Holds, tree, hnew⟩ := binaryChunkTree lawful binaryTree
      exact ⟨Holds, _, tree, fun hsize => Packed.new _ hsize rfl rfl rfl rfl hnew, rfl⟩
    · obtain ⟨Holds, tree, hnew⟩ := binaryChunkTree lawful binaryTree
      exact ⟨Holds, _, tree, fun hsize => Packed.new _ hsize rfl rfl rfl rfl hnew, rfl⟩
    · obtain ⟨Holds, tree, hnew⟩ := progressiveChunkTree lawful progressiveTree
      exact ⟨Holds, _, tree, fun hsize => Packed.new _ hsize rfl rfl rfl rfl hnew, rfl⟩
  by_cases hillegal : s.kind.size = 0 ∨ (s.vector = true ∧ s.max = 0)
  · refine ⟨_, sequenceValue_illegal ?_ hillegal, by rw [ite_eq_left hillegal]⟩
    by_cases hsize : s.kind.size = 0
    · exact appendAll_unknown s vs hsize hused
    · obtain ⟨s', hs', htype, _⟩ := appendAll_spec tree hsize vs (hpacked hsize)
      exact ⟨s', hs', htype⟩
  · have hsize : s.kind.size ≠ 0 := fun h => hillegal (.inl h)
    obtain ⟨v, hv, hresult⟩ := sequenceValue_spec chunkCount treeDepth tree hsize
      (fun h => hillegal (.inr h)) (hpacked hsize) vs
    refine ⟨v, hv, ?_⟩
    rw [ite_eq_right hillegal]
    cases herr : appendError s.kind s.vector s.max.toNat vs 0 with
    | some err => simpa only [herr] using hresult
    | none =>
      simp only [herr] at hresult ⊢
      split at hresult
      · next hshort => rwa [ite_eq_left hshort]
      · next hlen =>
        obtain ⟨_, _, _, _, hroot⟩ := hresult
        rw [ite_eq_right hlen]
        exact ⟨_, hroot⟩

end FvSsz2.Proofs.Sequences
