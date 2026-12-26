import FvSsz2.Proofs.Trees.Root

/-!
# `Proofs.Trees.Progressive`: the laws of a progressive `tree[S]`

A progressive tree (EIP-7916) is a sequence of binary trees of 1, 4, 16, ... chunks. The invariant
of a progressive `tree[S]`: the chunks are those of `k` complete trees and of the tree of depth
`2 * k` that is being filled, `t.depth` is `2 * k`, the bottom of the stack holds the roots of the
complete trees, and the rest of it is the binary tree of the other chunks. There are at most 32
complete trees. With 32 of them the last tree has depth 64 and is never complete.
-/

namespace FvSsz2.Proofs.Trees

open EthLib.Serialization.Ssz
open Model (Env Tree shl)
open Claims (EnvLawful)

variable {α : Type}

/-! ## The complete trees -/

/-- `4 ^ k` chunks are a tree of depth `2 * k`. -/
theorem four_pow (k : Nat) : 4 ^ k = 2 ^ (2 * k) := by
  rw [Nat.pow_mul]

/-- `Complete hash zero k pre tops`: `pre` is the chunks of the first `k` trees of a progressive
tree, of 1, 4, ..., `4 ^ (k - 1)` chunks, and `tops` is their roots, in that order. -/
inductive Complete (hash : α → α → α) (zero : α) : Nat → List α → List α → Prop
  /-- No tree. -/
  | nil : Complete hash zero 0 [] []
  /-- One more tree, of the `4 ^ k` chunks of `window`. -/
  | snoc {k : Nat} {pre tops : List α} (window : List α) :
      Complete hash zero k pre tops → window.length = 4 ^ k →
      Complete hash zero (k + 1) (pre ++ window)
        (tops ++ [subtreeRoot hash (2 * k) (padded zero window.toArray)])

/-- There is one root for every complete tree. -/
theorem Complete.length_tops {hash : α → α → α} {zero : α} {k : Nat} {pre tops : List α}
    (h : Complete hash zero k pre tops) : tops.length = k := by
  induction h with
  | nil => rfl
  | snoc window _ _ ih => rw [List.length_append, ih, List.length_singleton]

/-- `k` complete trees hold `(4 ^ k - 1) / 3` chunks. -/
theorem Complete.length_pre {hash : α → α → α} {zero : α} {k : Nat} {pre tops : List α}
    (h : Complete hash zero k pre tops) : 3 * pre.length + 1 = 4 ^ k := by
  induction h with
  | nil => rfl
  | snoc window _ len ih =>
    rw [List.length_append, len, Nat.pow_succ]
    omega

/-- The root of a progressive tree that starts with complete trees: their roots, folded onto the
root of the rest. -/
theorem Complete.root {hash : α → α → α} {zero : α} {k : Nat} {pre tops : List α}
    (h : Complete hash zero k pre tops) :
    ∀ cur, progressiveRoot hash zero (pre ++ cur)
      = tops.foldr hash (progressiveRoot hash zero cur k) := by
  induction h with
  | nil => intro cur; rfl
  | @snoc k pre tops window _ len ih =>
    intro cur
    have nonempty : (window ++ cur).isEmpty = false := by
      have pos : 0 < 4 ^ k := Nat.pow_pos (by omega)
      rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, List.length_append]
      omega
    rw [List.append_assoc, ih (window ++ cur), List.foldr_append, progressiveRoot_unfold,
      nonempty, List.take_left' len, List.drop_left' len, four_pow, depthFor_pow]
    rfl

/-! ## The loop of `root` -/

/-- The loop of `root` folds the first nodes of the stack onto a node, the last of them first. -/
theorem rootLoop_spec (env : Env α) (stack : Array α) : ∀ (n : Nat) (node : α), n ≤ stack.size →
    Tree.rootLoop env stack n node = some ((stack.toList.take n).foldr env.hash node)
  | 0, _, _ => rfl
  | n + 1, node, le => by
    rw [Tree.rootLoop, List.take_add_one, List.foldr_append, Array.getElem?_toList,
      Array.getElem?_eq_getElem (by omega)]
    exact rootLoop_spec env stack n _ (by omega)

/-! ## The invariant -/

/-- The invariant of a progressive tree that holds the given chunks. -/
def ProgressiveHolds (env : Env α) (t : Tree α) (chunks : List α) : Prop :=
  t.progressive = true ∧
    ∃ (k : Nat) (pre tops cur : List α),
      chunks = pre ++ cur ∧ Complete env.hash env.zero k pre tops ∧ k ≤ 32 ∧ t.depth = 2 * k ∧
      cur.length < 4 ^ k ∧ Frontier env tops t.count t.nodes t.stack cur

/-- The numbers of a progressive tree: `k` complete trees, `n` chunks after them in a tree of
depth `2 * k`, and a node for every complete tree and every set bit of `n`. -/
theorem ProgressiveHolds.shape {env : Env α} {t : Tree α} {chunks : List α}
    (h : ProgressiveHolds env t chunks) :
    ∃ k n, k ≤ 32 ∧ n < 4 ^ k ∧ 3 * chunks.length + 1 = 4 ^ k + 3 * n ∧ t.depth = 2 * k ∧
      t.nodes = k + popCount n := by
  obtain ⟨_, k, pre, tops, cur, rfl, complete, le, depth, small, frontier⟩ := h
  refine ⟨k, cur.length, le, small, ?_, depth, ?_⟩
  · rw [List.length_append, ← complete.length_pre]
    omega
  · rw [frontier.nodes, complete.length_tops]

/-- A progressive tree of at most `2 ^ 64 - 2` chunks has at most 95 nodes: at most 32 complete
trees, and at most 63 set bits in the count of the last one. -/
theorem ProgressiveHolds.nodes_lt_96 {env : Env α} {t : Tree α} {chunks : List α}
    (h : ProgressiveHolds env t chunks) (fits : chunks.length + 1 < 2 ^ 64) : t.nodes < 96 := by
  obtain ⟨k, n, le, small, total, _, nodes⟩ := h.shape
  by_cases last : k = 32
  · subst last
    have bits := popCount_lt (n := n) (k := 64) (by omega)
    omega
  · rw [four_pow] at small
    have bits := popCount_le small
    omega

/-- A progressive tree of at most 340 chunks has at most 12 nodes: at most 4 complete trees, and
a count below 256. -/
theorem ProgressiveHolds.nodes_le_12 {env : Env α} {t : Tree α} {chunks : List α}
    (h : ProgressiveHolds env t chunks) (fits : chunks.length ≤ 340) : t.nodes ≤ 12 := by
  obtain ⟨k, n, _, small, total, _, nodes⟩ := h.shape
  have few : k ≤ 4 := by
    apply Decidable.byContradiction
    intro more
    have big : 4 ^ 5 ≤ 4 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [four_pow] at small
  have bits := popCount_le small
  omega

/-- `tree[S]{progressive: true}` holds no chunks, whatever the size of its stack. -/
theorem progressiveHolds_new (env : Env α) (size : Nat) :
    ProgressiveHolds env (Tree.new env.zero size true) [] :=
  ⟨rfl, 0, [], [], [], rfl, Complete.nil, by omega, rfl, Nat.pow_pos (by omega),
    Frontier.empty env (StackIs.nil _)⟩

/-! ## `add` -/

/-- `add(chunk, 0)` appends a chunk to a progressive tree, if the slot after its nodes is in range
and it holds fewer than `2 ^ 64 - 1` chunks. -/
theorem progressiveHolds_add (env : Env α) {t : Tree α} {chunks : List α} (chunk : α)
    (h : ProgressiveHolds env t chunks) (room : t.nodes < t.stack.size)
    (fits : chunks.length + 1 < 2 ^ 64) :
    ∃ t', t.add env chunk 0 = some t' ∧ ProgressiveHolds env t' (chunks ++ [chunk]) ∧
      t'.stack.size = t.stack.size := by
  obtain ⟨prog, k, pre, tops, cur, rfl, complete, le, depth, small, frontier⟩ := h
  rw [List.length_append] at fits
  obtain ⟨nodes, stack, loop, size, frontier'⟩ := frontier.add env [chunk] (d := 0)
    (Nat.mod_one _) (Nat.le_refl 1) (by omega) room
  rw [show cur ++ [chunk] ++ List.replicate (2 ^ 0 - [chunk].length) env.zero = cur ++ [chunk]
    from List.append_nil _] at frontier'
  rw [show subtreeRoot env.hash 0 (padded env.zero [chunk].toArray) = chunk from rfl] at loop
  have count := frontier'.count
  refine ⟨_, add_eq env t chunk 0 room loop, ?_⟩
  split
  · rename_i cond
    have full : (cur ++ [chunk]).length = 4 ^ k := by
      rw [← count, cond.2.2, depth, toNat_shl_one (by omega), four_pow]
    have top := frontier'.stack
    have live := frontier'.nodes
    rw [full, four_pow, ← Nat.one_mul (2 ^ (2 * k)), stackOf_chunks, stackOf_one,
      blockRoot_root] at top
    rw [full, four_pow, ← Nat.one_mul (2 ^ (2 * k)), popCount_mul_two_pow] at live
    refine ⟨⟨prog, k + 1, pre ++ (cur ++ [chunk]), _, [], ?_, complete.snoc _ full, by omega, ?_,
      Nat.pow_pos (by omega), rfl, ?_, ?_⟩, size⟩
    · rw [List.append_nil, List.append_assoc]
    · show t.depth + 2 = 2 * (k + 1)
      omega
    · show nodes + 1 = _
      rw [live, List.length_append, List.length_singleton, List.length_nil, popCount_zero,
        popCount_one]
    · show StackIs stack _
      rw [List.length_nil, stackOf_zero, List.append_nil]
      exact top
  · rename_i cond
    refine ⟨⟨prog, k, pre, tops, cur ++ [chunk], List.append_assoc _ _ _, complete, le,
      depth, ?_, frontier'⟩, size⟩
    rw [List.length_append, List.length_singleton]
    by_cases last : k = 32
    · subst last
      omega
    · have differ : cur.length + 1 ≠ 4 ^ k := by
        intro eq
        apply cond
        refine ⟨prog, by omega, UInt64.toNat_inj.mp ?_⟩
        rw [count, depth, toNat_shl_one (by omega), ← four_pow, ← eq, List.length_append,
          List.length_singleton]
      omega

/-! ## `root` -/

/-- The root of a progressive tree whose chunks all fit into the tree of one level. -/
theorem progressiveRoot_last (hash : α → α → α) (zero : α) {cur : List α} {k : Nat}
    (some_ : cur ≠ []) (small : cur.length ≤ 4 ^ k) :
    progressiveRoot hash zero cur k
      = hash (subtreeRoot hash (2 * k) (padded zero cur.toArray)) zero := by
  rw [progressiveRoot_unfold, List.isEmpty_eq_false_iff.mpr some_, List.take_of_length_le small,
    List.drop_of_length_le small, progressiveRoot_unfold, four_pow, depthFor_pow]
  rfl

/-- `root(depth)` of a progressive tree is `merkleize_progressive` of its chunks, whatever the
argument is. -/
theorem progressiveHolds_root [DecidableEq α] (env : Env α) (law : EnvLawful env) {t : Tree α}
    {chunks : List α} (depth : Nat) (h : ProgressiveHolds env t chunks) :
    t.root env depth = some (progressiveRoot env.hash env.zero chunks) := by
  obtain ⟨prog, k, pre, tops, cur, rfl, complete, le, hdepth, small, frontier⟩ := h
  have fold : ∀ node,
      Tree.rootLoop env t.stack (t.depth / 2) node = some (tops.foldr env.hash node) := by
    intro node
    have fits := frontier.stack.left.length_le
    have take := frontier.stack.left.take
    rw [complete.length_tops] at fits take
    rw [hdepth, show 2 * k / 2 = k by omega, rootLoop_spec env t.stack k node fits, take]
  unfold Tree.root
  rw [ite_eq_right (by rw [prog]; simp), complete.root]
  dsimp only
  by_cases empty : t.count = 0
  · have none : cur = [] := List.eq_nil_of_length_eq_zero (by rw [← frontier.count, empty]; rfl)
    rw [empty, ite_eq_right (by decide)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [fold, none, progressiveRoot_unfold]
    rfl
  · have pos : 0 < cur.length := by
      have nonzero : t.count.toNat ≠ 0 := fun eq => empty ((toNat_eq_zero t.count).mp eq)
      rw [← frontier.count]
      omega
    rw [ite_eq_left (UInt64.lt_iff_toNat_lt.mpr (by rw [frontier.count]; exact pos)),
      binaryRoot_spec env law frontier (by omega) (by rw [hdepth, ← four_pow]; omega)]
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
    rw [fold, progressiveRoot_last env.hash env.zero (List.length_pos_iff.mp pos) (by omega),
      hdepth]

end FvSsz2.Proofs.Trees
