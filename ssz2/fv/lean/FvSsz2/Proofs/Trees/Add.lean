import FvSsz2.Claims
import FvSsz2.Proofs.Trees.Blocks
import FvSsz2.Proofs.Trees.Stack

/-!
# `Proofs.Trees.Add`: the loop of `tree.add`

`Frontier` is the invariant of the binary tree that a `tree[S]` is filling: its count is the
number of chunks, and its stack holds `stackOf` of them, on top of the nodes that the tree does not
touch (none in a binary tree, the roots of the complete trees in a progressive one).
`Frontier.add` says that the loop of `add` keeps it.
-/

namespace FvSsz2.Proofs.Trees

open EthLib.Serialization.Ssz
open Model (Env Tree shr shl)

variable {α : Type}

/-! ## The loop -/

/-- An iteration of the loop of `add`: the two nodes on top become their parent. -/
theorem addLoop_merge (env : Env α) (fuel : Nat) {c : UInt64} {nodes : Nat} {stack : Array α}
    {a b : α} (odd : c.toNat % 2 = 1) (left : stack[nodes]? = some a)
    (right : stack[nodes + 1]? = some b) :
    Tree.addLoop env (fuel + 1) c (nodes + 1) stack
      = Tree.addLoop env fuel (c >>> 1) nodes (stack.setIfInBounds nodes (env.hash a b)) := by
  rw [Tree.addLoop, and_one_beq_one, decide_eq_true odd]
  simp [left, right]

/-- The loop of `add` ends at an unset bit. -/
theorem addLoop_done (env : Env α) (fuel : Nat) {c : UInt64} (nodes : Nat) (stack : Array α)
    (even : ¬ c.toNat % 2 = 1) :
    Tree.addLoop env (fuel + 1) c nodes stack = some (nodes, stack) := by
  cases nodes <;> rw [Tree.addLoop, and_one_beq_one, decide_eq_false even] <;> simp

/-- The loop of `add` at an unset bit: the new node stays on top. -/
theorem addLoop_spec_even (env : Env α) (f : Nat → α) (base : List α) (fuel l : Nat) (c : UInt64)
    (stack : Array α) (even : ¬ c.toNat % 2 = 1)
    (is : StackIs stack
      (base ++ stackOf env.hash f l c.toNat ++ [blockRoot env.hash f l c.toNat])) :
    ∃ nodes stack',
      Tree.addLoop env (fuel + 1) c (base.length + popCount c.toNat) stack = some (nodes, stack') ∧
      nodes + 1 = base.length + popCount (c.toNat + 1) ∧
      stack'.size = stack.size ∧
      StackIs stack' (base ++ stackOf env.hash f l (c.toNat + 1)) := by
  obtain ⟨m, hm⟩ : ∃ m, c.toNat = 2 * m := ⟨c.toNat / 2, by omega⟩
  refine ⟨_, _, addLoop_done env fuel _ stack even, ?_, rfl, ?_⟩
  · rw [hm, popCount_double, popCount_double_succ, Nat.add_assoc]
  · rw [hm, stackOf_double] at is
    rw [hm, stackOf_double_succ, ← List.append_assoc]
    exact is

/-- The loop of `add`. Above the nodes `base`, the stack holds the nodes of the first `c` nodes of
level `l`, and node `c` on top of them. The loop leaves the nodes of the first `c + 1`. It needs
one check of its condition for every bit of `c`, and one more. -/
theorem addLoop_spec (env : Env α) (f : Nat → α) (base : List α) (fuel : Nat) :
    ∀ (l : Nat) (c : UInt64) (stack : Array α),
      c.toNat < 2 ^ fuel →
      base.length + popCount c.toNat < stack.size →
      StackIs stack (base ++ stackOf env.hash f l c.toNat ++ [blockRoot env.hash f l c.toNat]) →
      ∃ nodes stack',
        Tree.addLoop env (fuel + 1) c (base.length + popCount c.toNat) stack
          = some (nodes, stack') ∧
        nodes + 1 = base.length + popCount (c.toNat + 1) ∧
        stack'.size = stack.size ∧
        StackIs stack' (base ++ stackOf env.hash f l (c.toNat + 1)) := by
  induction fuel with
  | zero =>
    intro l c stack lt _ is
    exact addLoop_spec_even env f base 0 l c stack (by simp at lt; omega) is
  | succ fuel ih =>
    intro l c stack lt room is
    by_cases odd : c.toNat % 2 = 1
    · obtain ⟨m, hm⟩ : ∃ m, c.toNat = 2 * m + 1 := ⟨c.toNat / 2, by omega⟩
      have half : (c >>> 1).toNat = m := by rw [toNat_shiftRight_one]; omega
      have len : (base ++ stackOf env.hash f (l + 1) m).length = base.length + popCount m := by
        rw [List.length_append, length_stackOf]
      rw [hm, stackOf_double_succ, ← List.append_assoc] at is
      rw [hm, popCount_double_succ] at room
      have left := is.left.get
      have right := is.get
      rw [len] at left
      rw [List.length_append, List.length_singleton, len] at right
      have pushed := is.left.left.push (by rw [len]; omega)
        (env.hash (blockRoot env.hash f l (2 * m)) (blockRoot env.hash f l (2 * m + 1)))
      rw [len, ← blockRoot_succ env.hash f l m] at pushed
      have step := ih (l + 1) (c >>> 1) (stack.setIfInBounds (base.length + popCount m)
        (blockRoot env.hash f (l + 1) m))
      rw [half] at step
      obtain ⟨nodes, stack', run, count, size, is'⟩ := step (by rw [two_pow_succ] at lt; omega)
        (by rw [Array.size_setIfInBounds]; omega) pushed
      refine ⟨nodes, stack', ?_, ?_, size.trans Array.size_setIfInBounds, ?_⟩
      · rw [hm, popCount_double_succ, ← Nat.add_assoc, addLoop_merge env (fuel + 1) odd left right,
          ← blockRoot_succ env.hash f l m]
        exact run
      · rw [hm, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, popCount_double]
        exact count
      · rw [hm, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, stackOf_double]
        exact is'
    · exact addLoop_spec_even env f base (fuel + 1) l c stack odd is

/-! ## The invariant of a binary tree -/

/-- A binary tree with the given count, number of nodes and stack holds the chunks `cur`, on top
of the nodes `base` at the bottom of its stack. -/
structure Frontier (env : Env α) (base : List α) (count : UInt64) (nodes : Nat) (stack : Array α)
    (cur : List α) : Prop where
  /-- `t.count` is the number of chunks. -/
  count : count.toNat = cur.length
  /-- `t.nodes` is the number of nodes at the bottom and one for every set bit of the count. -/
  nodes : nodes = base.length + popCount cur.length
  /-- The stack holds the nodes at the bottom and the roots of the complete subtrees. -/
  stack : StackIs stack (base ++ stackOf env.hash (padded env.zero cur.toArray) 0 cur.length)

/-- A tree with a count of zero holds no chunks. -/
theorem Frontier.empty (env : Env α) {base : List α} {stack : Array α} (is : StackIs stack base) :
    Frontier env base 0 base.length stack [] :=
  ⟨rfl, by simp, by simpa using is⟩

/-- `add(node, d)`, up to the update of the count: the tree holds `2 ^ d` chunks more, those of
the block and zeroed chunks after them, if its count was a multiple of `2 ^ d`. -/
theorem Frontier.add (env : Env α) {base : List α} {count : UInt64} {nodes : Nat}
    {stack : Array α} {cur : List α} (h : Frontier env base count nodes stack cur)
    (block : List α) {d : Nat} (aligned : cur.length % 2 ^ d = 0) (short : block.length ≤ 2 ^ d)
    (fits : cur.length + 2 ^ d < 2 ^ 64) (room : nodes < stack.size) :
    ∃ nodes' stack',
      Tree.addLoop env 65 (shr count d) nodes
          (stack.setIfInBounds nodes (subtreeRoot env.hash d (padded env.zero block.toArray)))
        = some (nodes', stack') ∧
      stack'.size = stack.size ∧
      Frontier env base (count + shl 1 d) (nodes' + 1) stack'
        (cur ++ block ++ List.replicate (2 ^ d - block.length) env.zero) := by
  obtain ⟨hcount, hnodes, hstack⟩ := h
  obtain ⟨c, hc⟩ : ∃ c, cur.length = c * 2 ^ d :=
    ⟨cur.length / 2 ^ d, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero aligned)).symm⟩
  have len : (cur ++ block ++ List.replicate (2 ^ d - block.length) env.zero).length
      = (c + 1) * 2 ^ d := by
    rw [List.length_append, List.length_append, List.length_replicate, hc, Nat.add_mul,
      Nat.one_mul]
    omega
  have shifted : (shr count d).toNat = c := by
    rw [toNat_shr, hcount, hc, Nat.mul_div_cancel _ (Nat.two_pow_pos d)]
  have agree : ∀ i, i < c * 2 ^ d → padded env.zero cur.toArray i
      = padded env.zero
        (cur ++ block ++ List.replicate (2 ^ d - block.length) env.zero).toArray i := by
    intro i lt
    unfold padded
    rw [List.getElem?_toArray, List.getElem?_toArray, List.append_assoc,
      List.getElem?_append_left (by omega)]
  have node : subtreeRoot env.hash d (padded env.zero block.toArray)
      = blockRoot env.hash
        (padded env.zero (cur ++ block ++ List.replicate (2 ^ d - block.length) env.zero).toArray)
        d c := by
    refine subtreeRoot_congr env.hash d fun i lt => ?_
    unfold padded
    rw [List.getElem?_toArray, List.getElem?_toArray, ← hc, List.append_assoc,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append]
    split
    · rfl
    · rw [List.getElem?_eq_none (by omega), List.getElem?_replicate, ite_eq_left (by omega)]
      rfl
  rw [hc, popCount_mul_two_pow] at hnodes
  rw [hc, stackOf_chunks, stackOf_congr env.hash c d agree] at hstack
  subst hnodes
  have pushed := hstack.push (by rw [List.length_append, length_stackOf]; exact room)
    (subtreeRoot env.hash d (padded env.zero block.toArray))
  rw [List.length_append, length_stackOf] at pushed
  rw [node] at pushed ⊢
  have spec := addLoop_spec env
    (padded env.zero (cur ++ block ++ List.replicate (2 ^ d - block.length) env.zero).toArray)
    base 64 d (shr count d) (stack.setIfInBounds (base.length + popCount c)
      (blockRoot env.hash
        (padded env.zero (cur ++ block ++ List.replicate (2 ^ d - block.length) env.zero).toArray)
        d c))
  rw [shifted] at spec
  obtain ⟨nodes', stack', run, count', size, is⟩ := spec (shifted ▸ (shr count d).toNat_lt)
    (by rw [Array.size_setIfInBounds]; exact room) pushed
  refine ⟨nodes', stack', run, size.trans Array.size_setIfInBounds, ?_, ?_, ?_⟩
  · rw [toNat_add_shl_one (by rw [hcount]; exact fits), hcount, len, hc, Nat.add_mul, Nat.one_mul]
  · rw [len, popCount_mul_two_pow]
    exact count'
  · rw [len, stackOf_chunks]
    exact is

/-! ## `add` -/

/-- `add(node, d)`, given what its loop returns: the slot was in range, and the tree that is
complete, if it is progressive, makes room for the next one. -/
theorem add_eq (env : Env α) (t : Tree α) (node : α) (d : Nat) {nodes : Nat} {stack : Array α}
    (room : t.nodes < t.stack.size)
    (loop : Tree.addLoop env 65 (shr t.count d) t.nodes (t.stack.setIfInBounds t.nodes node)
      = some (nodes, stack)) :
    t.add env node d =
      some (if t.progressive = true ∧ t.depth < 64 ∧ t.count + shl 1 d = shl 1 t.depth then
        { t with depth := t.depth + 2, count := 0, nodes := nodes + 1, stack := stack }
      else { t with count := t.count + shl 1 d, nodes := nodes + 1, stack := stack }) := by
  unfold Tree.add
  rw [ite_eq_right (by omega)]
  simp only [loop, Option.bind_eq_bind, Option.bind_some]
  split <;> rfl

end FvSsz2.Proofs.Trees
