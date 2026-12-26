import FvSsz2.Proofs.Trees.Root

/-!
# `Proofs.Trees.Binary`: the laws of a binary `tree[S]`

The invariant of a `tree[binaryStack]` or `tree[vectorStack]`: it is not progressive, it has 64
slots, and it is the binary tree of all its chunks, with nothing below it on the stack.
-/

namespace FvSsz2.Proofs.Trees

open EthLib.Serialization.Ssz
open Model (Env Tree)
open Claims (EnvLawful)

variable {α : Type}

/-- The invariant of a binary tree that holds the given chunks. -/
def BinaryHolds (env : Env α) (t : Tree α) (chunks : List α) : Prop :=
  t.progressive = false ∧ t.stack.size = 64 ∧ Frontier env [] t.count t.nodes t.stack chunks

/-- The zero value of a binary tree holds no chunks. -/
theorem binaryHolds_new (env : Env α) : BinaryHolds env (Tree.new env.zero 64) [] :=
  ⟨rfl, Array.size_replicate, Frontier.empty env (StackIs.nil _)⟩

/-- `add(node, d)` appends the chunks below a node of depth `d` to a binary tree whose size is a
multiple of `2 ^ d`, and does not panic below `2 ^ 64` chunks. -/
theorem binaryHolds_add (env : Env α) {t : Tree α} {chunks : List α} (block : List α) {d : Nat}
    (h : BinaryHolds env t chunks) (aligned : chunks.length % 2 ^ d = 0)
    (short : block.length ≤ 2 ^ d) (fits : chunks.length + 2 ^ d < 2 ^ 64) :
    ∃ t', t.add env (subtreeRoot env.hash d (padded env.zero block.toArray)) d = some t' ∧
      BinaryHolds env t' (chunks ++ block ++ List.replicate (2 ^ d - block.length) env.zero) := by
  obtain ⟨flat, size, frontier⟩ := h
  have room : t.nodes < t.stack.size := by
    have pos := Nat.two_pow_pos d
    have bits := popCount_lt (n := chunks.length) (k := 64) (by omega)
    rw [size, frontier.nodes, List.length_nil, Nat.zero_add]
    exact bits
  obtain ⟨nodes, stack, loop, size', frontier'⟩ := frontier.add env block aligned short fits room
  refine ⟨_, add_eq env t _ d room loop, ?_⟩
  rw [ite_eq_right (by rw [flat]; simp)]
  exact ⟨flat, size'.trans size, frontier'⟩

/-- `root(depth)` of a binary tree is the root of the tree of that depth over its chunks. -/
theorem binaryHolds_root [DecidableEq α] (env : Env α) (law : EnvLawful env) {t : Tree α}
    {chunks : List α} {depth : Nat} (h : BinaryHolds env t chunks) (deep : depth ≤ 64)
    (fits : chunks.length ≤ 2 ^ depth) :
    t.root env depth = some (subtreeRoot env.hash depth (padded env.zero chunks.toArray)) := by
  obtain ⟨flat, _, frontier⟩ := h
  unfold Tree.root
  rw [ite_eq_left (by rw [flat]; simp)]
  exact binaryRoot_spec env law frontier deep fits

end FvSsz2.Proofs.Trees
