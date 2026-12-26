import FvSsz2.Proofs.Trees.Progressive

/-!
# `Proofs.Trees.Frontier`: when a progressive tree of 64 slots is full

The comment of `binaryStack` and `progressiveStack` (tree.go:28-29) says:

> With only 64 slots, adding chunk 10,262,108,525,909 would be the first to need slot 64: 22
> complete trees and 42 pending nodes are live before it.

It is right, counting chunks from 1. `frontier` says that a `tree[binaryStack]{progressive: true}`
takes every list of at most 10,262,108,525,908 chunks, and panics on chunk 10,262,108,525,909 of
every longer list. `frontier_live` says that the tree then has 22 complete trees (`t.depth` is 44)
and 64 nodes, 42 of them in the tree that is being filled, so that `add` writes to slot 64.

The numbers: 22 complete trees hold `(4 ^ 22 - 1) / 3 = 5,864,062,014,805` chunks, and the first
count with 42 set bits is `2 ^ 42 - 1 = 4,398,046,511,103`. With 21 complete trees or fewer the
count is below `4 ^ 21 = 2 ^ 42`, which leaves at most 21 + 42 nodes.

`liveSlots n` is the number of nodes of a progressive tree of `n` chunks as a function, and
`ProgressiveHolds.nodes_eq_liveSlots` says that it is `t.nodes` of the model. `liveSlots_eq_95`
says that the 96 slots of `progressiveStack` are all needed.
-/

namespace FvSsz2.Proofs.Trees

open Model (Env Tree)

variable {α : Type}

/-! ## The arithmetic -/

/-- `k` complete trees and `n` chunks after them, which are fewer than 10,262,108,525,908 chunks
together, need fewer than 64 nodes. -/
theorem live_lt_64 {k n len : Nat} (small : n < 4 ^ k) (total : 3 * len + 1 = 4 ^ k + 3 * n)
    (lt : len < 10262108525908) : k + popCount n < 64 := by
  by_cases few : k ≤ 21
  · rw [four_pow] at small
    have bits := popCount_le small
    omega
  · by_cases eq : k = 22
    · subst eq
      have bits := popCount_lt (n := n) (k := 42) (by omega)
      omega
    · have big : 4 ^ 23 ≤ 4 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega

/-- 10,262,108,525,908 chunks are 22 complete trees and a count of `2 ^ 42 - 1`, with 42 set
bits. -/
theorem live_eq_64 {k n len : Nat} (small : n < 4 ^ k) (total : 3 * len + 1 = 4 ^ k + 3 * n)
    (eq : len = 10262108525908) : k = 22 ∧ popCount n = 42 := by
  have trees : k = 22 := by
    apply Decidable.byContradiction
    intro ne
    by_cases few : k ≤ 21
    · have le : 4 ^ k ≤ 4 ^ 21 := Nat.pow_le_pow_right (by omega) few
      omega
    · have big : 4 ^ 23 ≤ 4 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  subst trees
  refine ⟨rfl, ?_⟩
  rw [show n = 2 ^ 42 - 1 by omega, popCount_two_pow_sub_one]

/-! ## The model -/

/-- A progressive tree of fewer than 10,262,108,525,908 chunks has fewer than 64 nodes. -/
theorem ProgressiveHolds.nodes_lt_64 {env : Env α} {t : Tree α} {chunks : List α}
    (h : ProgressiveHolds env t chunks) (lt : chunks.length < 10262108525908) : t.nodes < 64 := by
  obtain ⟨k, n, _, small, total, _, nodes⟩ := h.shape
  rw [nodes]
  exact live_lt_64 small total lt

/-- "22 complete trees and 42 pending nodes are live before it": a progressive tree of
10,262,108,525,908 chunks has a depth of 44, which is 22 complete trees, and 64 nodes. -/
theorem ProgressiveHolds.nodes_eq_64 {env : Env α} {t : Tree α} {chunks : List α}
    (h : ProgressiveHolds env t chunks) (eq : chunks.length = 10262108525908) :
    t.depth = 2 * 22 ∧ t.nodes = 22 + 42 := by
  obtain ⟨k, n, _, small, total, depth, nodes⟩ := h.shape
  obtain ⟨rfl, bits⟩ := live_eq_64 small total eq
  exact ⟨depth, by rw [nodes, bits]⟩

/-- With 64 slots, `add` does not panic for a tree of fewer than 10,262,108,525,908 chunks. -/
theorem frontier_add_some (env : Env α) {t : Tree α} {chunks : List α} (chunk : α)
    (h : ProgressiveHolds env t chunks) (size : t.stack.size = 64)
    (lt : chunks.length < 10262108525908) :
    ∃ t', t.add env chunk 0 = some t' ∧ ProgressiveHolds env t' (chunks ++ [chunk]) ∧
      t'.stack.size = 64 := by
  obtain ⟨t', run, h', size'⟩ := progressiveHolds_add env chunk h
    (by rw [size]; exact h.nodes_lt_64 lt) (by omega)
  exact ⟨t', run, h', size'.trans size⟩

/-- With 64 slots, `add` panics for a tree of 10,262,108,525,908 chunks: `t.stack[t.nodes]` is
slot 64. -/
theorem frontier_add_none (env : Env α) {t : Tree α} {chunks : List α} (chunk : α)
    (h : ProgressiveHolds env t chunks) (size : t.stack.size = 64)
    (eq : chunks.length = 10262108525908) : t.add env chunk 0 = none := by
  unfold Tree.add
  rw [ite_eq_left (by rw [size, (h.nodes_eq_64 eq).2]; omega)]

/-! ## From the zero value -/

/-- `add(chunk, 0)` for the chunks of a list, in order. -/
def addAll (env : Env α) (t : Tree α) : List α → Option (Tree α)
  | [] => some t
  | chunk :: chunks => (t.add env chunk 0).bind fun t' => addAll env t' chunks

/-- Adding two lists of chunks is adding the first and then the second. -/
theorem addAll_append (env : Env α) : ∀ (first second : List α) (t : Tree α),
    addAll env t (first ++ second)
      = (addAll env t first).bind fun t' => addAll env t' second
  | [], _, _ => rfl
  | chunk :: first, second, t => by
    show (t.add env chunk 0).bind (fun t' => addAll env t' (first ++ second))
      = ((t.add env chunk 0).bind fun t' => addAll env t' first).bind _
    cases t.add env chunk 0 with
    | none => rfl
    | some t' => exact addAll_append env first second t'

/-- With 64 slots, adding chunks does not panic up to 10,262,108,525,908 chunks in all. -/
theorem addAll_spec (env : Env α) : ∀ (chunks : List α) (t : Tree α) (before : List α),
    ProgressiveHolds env t before → t.stack.size = 64 →
    before.length + chunks.length ≤ 10262108525908 →
    ∃ t', addAll env t chunks = some t' ∧ ProgressiveHolds env t' (before ++ chunks) ∧
      t'.stack.size = 64
  | [], t, before, h, size, _ => ⟨t, rfl, by rwa [List.append_nil], size⟩
  | chunk :: chunks, t, before, h, size, le => by
    rw [List.length_cons] at le
    obtain ⟨t₁, run₁, h₁, size₁⟩ := frontier_add_some env chunk h size (by omega)
    obtain ⟨t', run, h', size'⟩ := addAll_spec env chunks t₁ (before ++ [chunk]) h₁ size₁
      (by rw [List.length_append, List.length_singleton]; omega)
    rw [List.append_assoc, List.singleton_append] at h'
    refine ⟨t', ?_, h', size'⟩
    rw [addAll, run₁]
    exact run

/-- tree.go:28: "With only 64 slots, adding chunk 10,262,108,525,909 would be the first to need
slot 64". A progressive tree of 64 slots that starts as the zero value takes every list of at most
10,262,108,525,908 chunks, and panics for every longer one. -/
theorem frontier (env : Env α) (chunks : List α) :
    addAll env (Tree.new env.zero 64 true) chunks = none ↔ 10262108525908 < chunks.length := by
  have new := progressiveHolds_new env 64
  have size : (Tree.new env.zero 64 true).stack.size = 64 := Array.size_replicate
  constructor
  · intro panic
    apply Decidable.byContradiction
    intro le
    obtain ⟨t, run, _⟩ := addAll_spec env chunks _ [] new size
      (by rw [List.length_nil]; omega)
    rw [run] at panic
    cases panic
  · intro lt
    have len : (chunks.take 10262108525908).length = 10262108525908 := by
      rw [List.length_take]
      omega
    obtain ⟨chunk, rest, tail⟩ : ∃ chunk rest, chunks.drop 10262108525908 = chunk :: rest := by
      cases tail : chunks.drop 10262108525908 with
      | nil =>
        have none := congrArg List.length tail
        rw [List.length_drop, List.length_nil] at none
        omega
      | cons chunk rest => exact ⟨chunk, rest, rfl⟩
    obtain ⟨t, run, h, size'⟩ := addAll_spec env (chunks.take 10262108525908) _ [] new size
      (by rw [List.length_nil, len]; omega)
    rw [← List.take_append_drop 10262108525908 chunks, tail, addAll_append, run]
    show (t.add env chunk 0).bind _ = none
    rw [frontier_add_none env chunk h size' len]
    rfl

/-- tree.go:29: "22 complete trees and 42 pending nodes are live before it". After
10,262,108,525,908 chunks the tree has a depth of 44, which is 22 complete trees, and 64 nodes, so
that the next `add` writes to `t.stack[64]` and panics. -/
theorem frontier_live (env : Env α) (chunks : List α) (chunk : α)
    (eq : chunks.length = 10262108525908) :
    ∃ t, addAll env (Tree.new env.zero 64 true) chunks = some t ∧ t.depth = 2 * 22 ∧
      t.nodes = 22 + 42 ∧ t.stack.size = 64 ∧ t.add env chunk 0 = none := by
  obtain ⟨t, run, h, size⟩ := addAll_spec env chunks _ [] (progressiveHolds_new env 64)
    Array.size_replicate (by rw [List.length_nil]; omega)
  rw [List.nil_append] at h
  obtain ⟨depth, nodes⟩ := h.nodes_eq_64 eq
  exact ⟨t, run, depth, nodes, size, frontier_add_none env chunk h size eq⟩

/-! ## The number of nodes as a function -/

/-- The number of nodes of a progressive tree of `n` chunks: one for every complete tree, and one
for every set bit of the number of chunks after them. `go fuel k m` is that number for `m` chunks
from tree `k` on, where `fuel` more trees can be complete. -/
def liveSlots (n : Nat) : Nat :=
  go 32 0 n
where
  /-- Tree `k` holds `4 ^ k` chunks. Tree 32 holds all that are left. -/
  go : Nat → Nat → Nat → Nat
    | 0, k, m => k + popCount m
    | fuel + 1, k, m => if m < 4 ^ k then k + popCount m else go fuel (k + 1) (m - 4 ^ k)

/-- `liveSlots.go` finds the complete trees: if `m` chunks from tree `j` on are the trees up to
tree `k` and `n` chunks in tree `k`, it returns `k` and the set bits of `n`. -/
theorem liveSlots_go {k n : Nat} (trees : k ≤ 32) (small : n < 4 ^ k) : ∀ (fuel j m : Nat),
    j + fuel = 32 → j ≤ k → 3 * m + 4 ^ j = 4 ^ k + 3 * n →
    liveSlots.go fuel j m = k + popCount n := by
  intro fuel
  induction fuel with
  | zero =>
    intro j m sum le total
    obtain rfl : j = k := by omega
    obtain rfl : m = n := by omega
    rfl
  | succ fuel ih =>
    intro j m sum le total
    rw [liveSlots.go]
    by_cases same : j = k
    · subst same
      obtain rfl : m = n := by omega
      rw [ite_eq_left small]
    · have next : 4 ^ (j + 1) ≤ 4 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.pow_succ] at next
      rw [ite_eq_right (by omega)]
      exact ih (j + 1) (m - 4 ^ j) (by omega) (by omega) (by rw [Nat.pow_succ]; omega)

/-- `liveSlots` is what the model uses: `t.nodes` of a progressive tree is `liveSlots` of the
number of its chunks. -/
theorem ProgressiveHolds.nodes_eq_liveSlots {env : Env α} {t : Tree α} {chunks : List α}
    (h : ProgressiveHolds env t chunks) : t.nodes = liveSlots chunks.length := by
  obtain ⟨k, n, trees, small, total, _, nodes⟩ := h.shape
  rw [nodes, liveSlots, liveSlots_go trees small 32 0 chunks.length rfl (Nat.zero_le k) (by omega)]

/-- Up to 10,262,108,525,908 chunks are at most 22 complete trees and the chunks of the next. -/
theorem trees_of_chunks : ∀ n, n ≤ 10262108525908 →
    ∃ k r, k ≤ 22 ∧ r < 4 ^ k ∧ 3 * n + 1 = 4 ^ k + 3 * r
  | 0, _ => ⟨0, 0, by omega, by omega, by omega⟩
  | n + 1, le => by
    obtain ⟨k, r, trees, small, total⟩ := trees_of_chunks n (by omega)
    by_cases full : r + 1 = 4 ^ k
    · have more : k ≠ 22 := by
        intro eq
        subst eq
        omega
      exact ⟨k + 1, 0, by omega, Nat.pow_pos (by omega), by rw [Nat.pow_succ]; omega⟩
    · exact ⟨k, r + 1, trees, by omega, by omega⟩

/-- Fewer than 10,262,108,525,908 chunks need fewer than 64 nodes. -/
theorem liveSlots_lt_64 {n : Nat} (lt : n < 10262108525908) : liveSlots n < 64 := by
  obtain ⟨k, r, trees, small, total⟩ := trees_of_chunks n (by omega)
  rw [liveSlots, liveSlots_go (by omega) small 32 0 n rfl (Nat.zero_le k) (by omega)]
  exact live_lt_64 small total lt

/-- 10,262,108,525,908 chunks need 64 nodes: slots 0 to 63. The next chunk needs slot 64. -/
theorem liveSlots_eq_64 : liveSlots 10262108525908 = 64 := by
  obtain ⟨k, r, trees, small, total⟩ := trees_of_chunks 10262108525908 (Nat.le_refl _)
  obtain ⟨rfl, bits⟩ := live_eq_64 small total rfl
  rw [liveSlots, liveSlots_go (by omega) small 32 0 _ rfl (Nat.zero_le _) (by omega), bits]

/-- "32 + 63 + 1 = 96" (tree.go:27) is not more than needed: 15,372,286,728,091,293,012 chunks are
32 complete trees and a count of `2 ^ 63 - 1`, which need 95 nodes, so that the next chunk needs
slot 95. -/
theorem liveSlots_eq_95 : liveSlots 15372286728091293012 = 95 := by
  rw [liveSlots, liveSlots_go (k := 32) (n := 2 ^ 63 - 1) (Nat.le_refl 32) (by omega) 32 0 _ rfl
    (by omega) (by omega), popCount_two_pow_sub_one]

end FvSsz2.Proofs.Trees
