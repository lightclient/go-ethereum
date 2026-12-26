import EthLib.Serialization.Proofs.Ssz.Merkle.Merkleize
import FvSsz2.Proofs.Sequences.Append

/-!
# `Sequences.Value`: what `Value()` returns after `Append`

`sequenceValue_spec` gives the result for a sequence of a known kind and any list of values: the
first error of `Append`, `ErrLength` for a vector that is too short, or the root of the tree over
the packed elements, with the number of elements mixed in unless it is a vector.
`sequenceValue_illegal` gives the result for an illegal type.
-/

namespace FvSsz2.Proofs.Sequences

open EthLib.Serialization.Ssz (depthFor le_two_pow_depthFor depthFor_le_of_le_two_pow)
open Model (Root Value Tree Sequence rootEnv composite fail)
open Claims (appendAll appendError sequenceValue)

/-- The depth of the tree of a sequence: that of a tree for the chunks of `max` elements. -/
def maxDepth (s : Sequence) : Nat :=
  depthFor (s.max.toNat.ceilDiv (40 / s.kind.size))

/-- The tree of a sequence is not deeper than 64. -/
theorem maxDepth_le (s : Sequence) : maxDepth s ≤ 64 := by
  have := ceilDiv_le_self s.max.toNat (40 / s.kind.size)
  have : s.max.toNat < 2 ^ 64 := s.max.toNat_lt
  exact depthFor_le_of_le_two_pow (by omega)

/-- The depth that `Value()` computes. -/
theorem treeDepth_chunkCount (chunkCount : Claims.ChunkCount) (treeDepth : Claims.TreeDepth)
    (s : Sequence) (hsize : s.kind.size ≠ 0) :
    (Model.chunkCount s.max (Model.chunkSize / s.kind.size).toUInt64).map Model.treeDepth =
      some (maxDepth s) := by
  have hpos : 0 < 40 / s.kind.size := Nat.div_pos (size_le s.kind) (by omega)
  have hle : 40 / s.kind.size ≤ 40 := Nat.div_le_self 40 _
  have hk : (40 / s.kind.size).toUInt64.toNat = 40 / s.kind.size := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat']
    omega
  have hne : (40 / s.kind.size).toUInt64 ≠ 0 := by
    intro h
    rw [h, UInt64.toNat_zero] at hk
    omega
  have := ceilDiv_le_self s.max.toNat (40 / s.kind.size)
  have : s.max.toNat < 2 ^ 64 := s.max.toNat_lt
  rw [chunkCount, Model.chunkSize, ite_eq_right hne, Option.map_some, treeDepth, hk,
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), maxDepth]

/-- The root of the tree, to which the last chunk is added unless it is empty, is the root of the
tree over the packed elements. -/
theorem Packed.root {Holds : Tree Root → List Root → Prop} {treeRoot : Nat → List Root → Root}
    (tree : ChunkTree Holds treeRoot) {s : Sequence} {vs : List Value} (h : Packed Holds s vs)
    (hsize : s.kind.size ≠ 0) :
    ∃ chunks : List Root, chunks.map Vector.toList = seqChunks s.kind vs ∧
      (if s.used = 0 then s.tree.root rootEnv (maxDepth s)
        else (s.tree.add rootEnv s.chunk 0).bind fun t => t.root rootEnv (maxDepth s)) =
        some (treeRoot (maxDepth s) chunks) := by
  obtain ⟨full, rest, chunks, hvs, hfull, hrest, hholds, hchunks, hchunk, hused⟩ := h.parts
  have hle := h.le_max
  have hlt : s.max.toNat < 2 ^ 64 := s.max.toNat_lt
  -- The tree is deep enough for the packed elements.
  have hfits (cs : List Root) (hcs : cs.map Vector.toList = seqChunks s.kind vs) :
      cs.length ≤ 2 ^ maxDepth s := by
    rw [← List.length_map Vector.toList, hcs, length_seqChunks]
    exact Nat.le_trans (ceilDiv_le_ceilDiv _ hle) (le_two_pow_depthFor _)
  split
  · next hzero =>
    have hnil : rest = [] := by
      rw [hused] at hzero
      exact List.eq_nil_of_length_eq_zero ((Nat.mul_eq_zero.mp hzero).resolve_right hsize)
    have hcs : chunks.map Vector.toList = seqChunks s.kind vs := by
      rw [hchunks, hvs, hnil, List.append_nil]
    exact ⟨chunks, hcs, tree.root _ _ _ hholds (maxDepth_le s) (hfits chunks hcs)⟩
  · next hzero =>
    have hpos : 0 < rest.length := by
      apply Nat.pos_of_ne_zero
      intro hnil
      rw [hused, hnil, Nat.zero_mul] at hzero
      exact hzero rfl
    have hroom : chunks.length + 1 < 2 ^ 64 := by
      have hnum : chunks.length = full.length.ceilDiv (40 / s.kind.size) := by
        rw [← length_seqChunks, ← hchunks, List.length_map]
      have := ceilDiv_le_self full.length (40 / s.kind.size)
      have : vs.length = full.length + rest.length := by rw [hvs, List.length_append]
      omega
    obtain ⟨t', hadd, hholds'⟩ := tree.add _ _ s.chunk hholds hroom
    have hcs : (chunks ++ [s.chunk]).map Vector.toList = seqChunks s.kind vs := by
      rw [hvs, seqChunks_append _ _ _ hfull hpos (Nat.le_of_lt hrest), List.map_append, hchunks,
        List.map_cons, hchunk, List.map_nil]
    refine ⟨_, hcs, ?_⟩
    rw [hadd, Option.bind_some, tree.root _ _ _ hholds' (maxDepth_le s) (hfits _ hcs)]

/-- `Value()` of a sequence that has all its elements. -/
theorem Packed.value {Holds : Tree Root → List Root → Prop} {treeRoot : Nat → List Root → Root}
    (chunkCount : Claims.ChunkCount) (treeDepth : Claims.TreeDepth)
    (tree : ChunkTree Holds treeRoot) {s : Sequence} {vs : List Value} (h : Packed Holds s vs)
    (hsize : s.kind.size ≠ 0) (hzero : ¬ (s.vector = true ∧ s.max = 0))
    (hlen : ¬ (s.vector = true ∧ vs.length ≠ s.max.toNat)) :
    ∃ chunks : List Root, chunks.map Vector.toList = seqChunks s.kind vs ∧
      s.Value = some (composite (if s.vector then treeRoot (maxDepth s) chunks
        else Model.mixIn (treeRoot (maxDepth s) chunks) s.count)) := by
  obtain ⟨chunks, hcs, hroot⟩ := h.root tree hsize
  refine ⟨chunks, hcs, ?_⟩
  have hdepth := treeDepth_chunkCount chunkCount treeDepth s hsize
  obtain ⟨n, hn, hn'⟩ := Option.map_eq_some_iff.mp hdepth
  have hcount : ¬ (s.vector = true ∧ s.count ≠ s.max) := by
    rwa [ne_eq, ← UInt64.toNat_inj, h.count]
  simp only [Sequence.Value, h.err]
  rw [ite_eq_right (by simp only [hsize, hzero, or_self, not_false_eq_true]), ite_eq_right hcount]
  simp only [hn, hn', Option.bind_eq_bind, Option.bind_some]
  split at hroot
  · next hused =>
    rw [ite_eq_left hused, hroot, Option.bind_some]
    cases s.vector <;> rfl
  · next hused =>
    rw [ite_eq_right hused, hroot, Option.bind_some]
    cases s.vector <;> rfl

/-- `Value()` of a sequence that fails. -/
theorem value_error {s : Sequence} (hsize : s.kind.size ≠ 0)
    (hzero : ¬ (s.vector = true ∧ s.max = 0)) {err : Model.Err} (h : s.err = some err) :
    s.Value = some (fail err) := by
  simp only [Sequence.Value, h]
  rw [ite_eq_right (by simp only [hsize, hzero, or_self, not_false_eq_true])]

/-- `Value()` of a vector that has not all its elements. -/
theorem value_short {s : Sequence} (hsize : s.kind.size ≠ 0)
    (hzero : ¬ (s.vector = true ∧ s.max = 0)) (h : s.err = none)
    (hshort : s.vector = true ∧ s.count ≠ s.max) : s.Value = some (fail .length) := by
  simp only [Sequence.Value, h]
  rw [ite_eq_right (by simp only [hsize, hzero, or_self, not_false_eq_true]), ite_eq_left hshort]

/-- `Value()` after `Append` of any values to a new sequence of a known kind, which is not a vector
of length zero. -/
theorem sequenceValue_spec {Holds : Tree Root → List Root → Prop}
    {treeRoot : Nat → List Root → Root} (chunkCount : Claims.ChunkCount)
    (treeDepth : Claims.TreeDepth) (tree : ChunkTree Holds treeRoot) {s : Sequence}
    (hsize : s.kind.size ≠ 0) (hzero : ¬ (s.vector = true ∧ s.max = 0)) (hnew : Packed Holds s [])
    (vs : List Value) :
    ∃ v, sequenceValue s vs = some v ∧
      match appendError s.kind s.vector s.max.toNat vs 0 with
      | some err => v = fail err
      | none =>
        if s.vector = true ∧ vs.length ≠ s.max.toNat then v = fail .length
        else ∃ (chunks : List Root) (count : UInt64),
          chunks.map Vector.toList = seqChunks s.kind vs ∧ count.toNat = vs.length ∧
          v = composite (if s.vector then treeRoot (maxDepth s) chunks
            else Model.mixIn (treeRoot (maxDepth s) chunks) count) := by
  obtain ⟨s', happend, htype, hs'⟩ := appendAll_spec tree hsize vs hnew
  have hsize' : s'.kind.size ≠ 0 := htype.kind ▸ hsize
  have hzero' : ¬ (s'.vector = true ∧ s'.max = 0) := by rwa [htype.vector, htype.max]
  have hdepth : maxDepth s' = maxDepth s := by rw [maxDepth, htype.max, htype.kind, maxDepth]
  simp only [sequenceValue, happend, Option.bind_some]
  simp only [List.length_nil, List.nil_append] at hs'
  cases herr : appendError s.kind s.vector s.max.toNat vs 0 with
  | some err =>
    simp only [herr] at hs' ⊢
    exact ⟨_, value_error hsize' hzero' hs', rfl⟩
  | none =>
    simp only [herr] at hs' ⊢
    by_cases hlen : s.vector = true ∧ vs.length ≠ s.max.toNat
    · refine ⟨_, value_short hsize' hzero' hs'.err ?_, by rw [ite_eq_left hlen]⟩
      rwa [htype.vector, htype.max, ne_eq, ← UInt64.toNat_inj, hs'.count]
    · have hlen' : ¬ (s'.vector = true ∧ vs.length ≠ s'.max.toNat) := by
        rwa [htype.vector, htype.max]
      obtain ⟨chunks, hcs, hvalue⟩ := hs'.value chunkCount treeDepth tree hsize' hzero' hlen'
      refine ⟨_, hvalue, ?_⟩
      rw [ite_eq_right hlen]
      refine ⟨chunks, s'.count, ?_, hs'.count, ?_⟩
      · rw [hcs, htype.kind]
      · rw [htype.vector, hdepth]

/-- A sequence of an illegal type fails with `ErrIllegalType`, whatever its elements are. -/
theorem sequenceValue_illegal {s : Sequence} {vs : List Value}
    (happend : ∃ s', appendAll s vs = some s' ∧ SameType s s')
    (h : s.kind.size = 0 ∨ (s.vector = true ∧ s.max = 0)) :
    sequenceValue s vs = some (fail .illegalType) := by
  obtain ⟨s', happend, htype⟩ := happend
  rw [← htype.kind, ← htype.vector, ← htype.max] at h
  simp only [sequenceValue, happend, Option.bind_some, Sequence.Value]
  rw [ite_eq_left h]

end FvSsz2.Proofs.Sequences
