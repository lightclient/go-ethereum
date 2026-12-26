import EthLib.Serialization.Proofs.Ssz.Merkle.Merkleize
import FvSsz2.Claims

/-!
# `Proofs.Bridge`: from trees of roots to trees of byte strings

The models hash nodes of type `Model.Root`, a vector of 40 bytes, with `Model.hash`. The
specification hashes byte strings with `Spec.hash`. `Claims.Hash` says that the two functions agree,
and the lemmas of this module carry that agreement from a node to a tree: a function that commutes
with the hash commutes with `subtreeRoot`, `zeroRoot` and `progressiveRoot`.
-/

namespace FvSsz2.Proofs

open EthLib.Serialization.Ssz

variable {α β : Type}

/-- A function that commutes with the hash commutes with the roots of zeroed trees. -/
theorem zeroRoot_map (f : α → β) (h : α → α → α) (h' : β → β → β)
    (hf : ∀ a b, f (h a b) = h' (f a) (f b)) (zero : α) (d : Nat) :
    f (zeroRoot h zero d) = zeroRoot h' (f zero) d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [zeroRoot_succ, zeroRoot_succ, hf, ih]

/-- A function that commutes with the hash commutes with the root of a binary tree. -/
theorem subtreeRoot_map (f : α → β) (h : α → α → α) (h' : β → β → β)
    (hf : ∀ a b, f (h a b) = h' (f a) (f b)) (d : Nat) (leaves : Nat → α) :
    f (subtreeRoot h d leaves) = subtreeRoot h' d (fun i => f (leaves i)) := by
  induction d generalizing leaves with
  | zero => rfl
  | succ d ih => rw [subtreeRoot_halves, subtreeRoot_halves, hf, ih, ih]

/-- Mapping the leaves that are read from an array is reading from the mapped array. -/
theorem padded_map (f : α → β) (zero : α) (chunks : Array α) :
    (fun i => f (padded zero chunks i)) = padded (f zero) (chunks.map f) := by
  funext i
  simp only [padded, Array.getElem?_map]
  cases chunks[i]? <;> rfl

/-- A function that commutes with the hash commutes with the root of a progressive tree. -/
theorem progressiveRoot_map (f : α → β) (h : α → α → α) (h' : β → β → β)
    (hf : ∀ a b, f (h a b) = h' (f a) (f b)) (zero : α) (chunks : List α) (level : Nat) :
    f (progressiveRoot h zero chunks level) = progressiveRoot h' (f zero) (chunks.map f) level := by
  induction hn : chunks.length using Nat.strongRecOn generalizing chunks level with
  | _ n ih =>
    rw [progressiveRoot_unfold h, progressiveRoot_unfold h']
    cases chunks with
    | nil => rfl
    | cons c cs =>
      have hpos : 0 < 4 ^ level := Nat.pos_of_neZero _
      simp only [List.isEmpty_cons, List.map_cons, Bool.false_eq_true, ↓reduceIte]
      rw [hf, subtreeRoot_map f h h' hf, padded_map]
      rw [ih ((c :: cs).drop (4 ^ level)).length
        (by simp only [List.length_drop, List.length_cons] at hn ⊢; omega) _ _ rfl]
      simp only [← List.map_cons, List.map_take, List.map_drop, List.map_toArray]

/-- The bytes of the zero root are a zeroed chunk. -/
theorem zero_toList : Model.Root.zero.toList = Spec.zeroChunk := by
  simp [Model.Root.zero, Spec.zeroChunk, Spec.bytesPerChunk]

/-- The bytes of the root of a binary tree of roots, as the specification computes them. -/
theorem subtreeRoot_toList (hash : Claims.Hash) (d : Nat) (chunks : List Model.Root) :
    (subtreeRoot Model.hash d (padded Model.Root.zero chunks.toArray)).toList =
      subtreeRoot Spec.hash d (padded Spec.zeroChunk (chunks.map Vector.toList).toArray) := by
  rw [subtreeRoot_map Vector.toList Model.hash Spec.hash hash, padded_map, zero_toList]
  simp only [List.map_toArray]

/-- The bytes of the root of a zeroed tree of roots, as the specification computes them. -/
theorem zeroRoot_toList (hash : Claims.Hash) (d : Nat) :
    (zeroRoot Model.hash Model.Root.zero d).toList = zeroRoot Spec.hash Spec.zeroChunk d := by
  rw [zeroRoot_map Vector.toList Model.hash Spec.hash hash, zero_toList]

/-- The bytes of the root of a progressive tree of roots, as the specification computes them. -/
theorem progressiveRoot_toList (hash : Claims.Hash) (chunks : List Model.Root) :
    (progressiveRoot Model.hash Model.Root.zero chunks).toList =
      Spec.merkleizeProgressive (chunks.map Vector.toList) := by
  rw [progressiveRoot_map Vector.toList Model.hash Spec.hash hash, zero_toList]
  rfl

/-- `merkleize(chunks, limit)` of the specification, for chunks within the limit. -/
theorem merkleize_some (chunks : List Spec.Bytes) (limit : Nat) (h : chunks.length ≤ limit) :
    Spec.merkleize chunks (some limit) =
      some (subtreeRoot Spec.hash (depthFor limit) (padded Spec.zeroChunk chunks.toArray)) := by
  simp only [Spec.merkleize, Option.getD_some]
  rw [ite_eq_right (by omega)]

/-- `merkleize(chunks)` of the specification, without a limit. -/
theorem merkleize_none (chunks : List Spec.Bytes) :
    Spec.merkleize chunks none =
      some (subtreeRoot Spec.hash (depthFor chunks.length) (padded Spec.zeroChunk chunks.toArray)) := by
  simp [Spec.merkleize]

end FvSsz2.Proofs
