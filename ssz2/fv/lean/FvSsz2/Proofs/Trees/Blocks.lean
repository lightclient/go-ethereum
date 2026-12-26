import EthLib.Serialization.Proofs.Ssz.Merkle.Merkleize
import FvSsz2.Proofs.Trees.Bits

/-!
# `Proofs.Trees.Blocks`: the nodes of a binary tree, and the ones that `tree[S]` keeps

`blockRoot hash f l c` is node `c` of level `l` of the binary tree over the leaves `f`: the root of
the complete subtree over the `2 ^ l` leaves from `c * 2 ^ l` on. `stackOf hash f l n` lists the
nodes that a tree keeps on its stack when it has seen the first `n` nodes of level `l`: one node
for every set bit of `n`, the one of the lowest bit on top.
-/

namespace FvSsz2.Proofs.Trees

open EthLib.Serialization.Ssz

variable {α : Type}

/-! ## Nodes -/

/-- Node `c` of level `l` of the tree over the leaves `f`: the root of the subtree of depth `l`
over the leaves from `c * 2 ^ l` on. -/
def blockRoot (hash : α → α → α) (f : Nat → α) (l c : Nat) : α :=
  subtreeRoot hash l fun i => f (c * 2 ^ l + i)

/-- A node of level 0 is a leaf. -/
theorem blockRoot_leaf (hash : α → α → α) (f : Nat → α) (c : Nat) : blockRoot hash f 0 c = f c := by
  simp [blockRoot, subtreeRoot_zero]

/-- Node 0 of level `l` is the root of the tree of depth `l`. -/
theorem blockRoot_root (hash : α → α → α) (f : Nat → α) (l : Nat) :
    blockRoot hash f l 0 = subtreeRoot hash l f := by
  simp [blockRoot]

/-- A node is the hash of its two children. -/
theorem blockRoot_succ (hash : α → α → α) (f : Nat → α) (l c : Nat) :
    blockRoot hash f (l + 1) c
      = hash (blockRoot hash f l (2 * c)) (blockRoot hash f l (2 * c + 1)) := by
  have left : c * 2 ^ (l + 1) = 2 * c * 2 ^ l := by
    rw [two_pow_succ, Nat.mul_left_comm, Nat.mul_assoc]
  have right : ∀ i, 2 * c * 2 ^ l + (i + 2 ^ l) = (2 * c + 1) * 2 ^ l + i := by
    intro i
    rw [Nat.add_mul, Nat.one_mul]
    omega
  unfold blockRoot
  rw [subtreeRoot_halves]
  simp only [left, right]

/-- A node depends on the leaves below it only. -/
theorem blockRoot_congr (hash : α → α → α) {f g : Nat → α} {l c : Nat}
    (agree : ∀ i, c * 2 ^ l ≤ i → i < (c + 1) * 2 ^ l → f i = g i) :
    blockRoot hash f l c = blockRoot hash g l c := by
  refine subtreeRoot_congr hash l fun i lt => agree _ (Nat.le_add_right _ _) ?_
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- A node over zeroed leaves is the root of a zeroed tree. -/
theorem blockRoot_zeros (hash : α → α → α) (zero : α) {f : Nat → α} {l c : Nat}
    (zeros : ∀ i, c * 2 ^ l ≤ i → i < (c + 1) * 2 ^ l → f i = zero) :
    blockRoot hash f l c = zeroRoot hash zero l := by
  rw [← subtreeRoot_const_zero hash zero l]
  refine subtreeRoot_congr hash l fun i lt => zeros _ (Nat.le_add_right _ _) ?_
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- A tree of depth `l + e` is the tree of depth `e` over the nodes of level `l`. -/
theorem subtreeRoot_blocks (hash : α → α → α) (l : Nat) : ∀ (e : Nat) (f : Nat → α),
    subtreeRoot hash (l + e) f = subtreeRoot hash e fun k => blockRoot hash f l k := by
  intro e
  induction e with
  | zero =>
    intro f
    rw [subtreeRoot_zero, blockRoot_root]
    rfl
  | succ e ih =>
    intro f
    rw [← Nat.add_assoc, subtreeRoot_halves, subtreeRoot_halves, ih, ih]
    congr 1
    refine subtreeRoot_congr hash e fun k _ => ?_
    refine subtreeRoot_congr hash l fun i _ => ?_
    show f (k * 2 ^ l + i + 2 ^ (l + e)) = f ((k + 2 ^ e) * 2 ^ l + i)
    congr 1
    rw [Nat.add_mul, Nat.pow_add, Nat.mul_comm (2 ^ l)]
    omega

/-! ## Leaves cut off at a position -/

/-- The leaves `f` before position `n`, and zeroed leaves from there on. -/
def cut (zero : α) (f : Nat → α) (n : Nat) : Nat → α :=
  fun i => if i < n then f i else zero

/-- Cutting off leaves that are zeroed already changes nothing. -/
theorem cut_eq_self (zero : α) {f : Nat → α} {n : Nat} (zeros : ∀ i, n ≤ i → f i = zero) :
    cut zero f n = f := by
  funext i
  unfold cut
  split
  · rfl
  · exact (zeros i (by omega)).symm

/-- A subtree at the end of the leaves whose root is that of a zeroed tree can be cut off: the
root of the whole tree stays the same. -/
theorem subtreeRoot_cut_block (hash : α → α → α) (zero : α) (f : Nat → α) {m z depth : Nat}
    (le : z ≤ depth) (isZero : blockRoot hash f z (2 * m) = zeroRoot hash zero z) :
    subtreeRoot hash depth (cut zero f (2 * m * 2 ^ z))
      = subtreeRoot hash depth (cut zero f ((2 * m + 1) * 2 ^ z)) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [subtreeRoot_blocks, subtreeRoot_blocks]
  refine subtreeRoot_congr hash e fun k _ => ?_
  have step : 2 * m * 2 ^ z ≤ (2 * m + 1) * 2 ^ z := Nat.mul_le_mul_right _ (by omega)
  rcases Nat.lt_trichotomy k (2 * m) with lt | eq | gt
  · have below : (k + 1) * 2 ^ z ≤ 2 * m * 2 ^ z := Nat.mul_le_mul_right _ (by omega)
    refine blockRoot_congr hash fun i _ hi => ?_
    unfold cut
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  · subst eq
    rw [blockRoot_zeros hash zero (f := cut zero f (2 * m * 2 ^ z)), ← isZero]
    · refine blockRoot_congr hash fun i _ hi => ?_
      unfold cut
      rw [ite_eq_left hi]
    · intro i lo _
      unfold cut
      rw [ite_eq_right (by omega)]
  · have above : (2 * m + 1) * 2 ^ z ≤ k * 2 ^ z := Nat.mul_le_mul_right _ (by omega)
    refine blockRoot_congr hash fun i lo _ => ?_
    unfold cut
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-! ## The nodes on the stack -/

/-- The nodes that a binary tree keeps when it has seen the first `n` nodes of level `l` of the
leaves `f`, from the bottom of the stack: one node for every set bit of `n`, the highest bit
first. A set bit `j` of `n` stands for a node of level `l + j`. -/
def stackOf (hash : α → α → α) (f : Nat → α) (l n : Nat) : List α :=
  if n = 0 then []
  else stackOf hash f (l + 1) (n / 2) ++ (if n % 2 = 1 then [blockRoot hash f l (n - 1)] else [])
termination_by n
decreasing_by omega

/-- A tree that has seen nothing keeps nothing. -/
@[simp] theorem stackOf_zero (hash : α → α → α) (f : Nat → α) (l : Nat) :
    stackOf hash f l 0 = [] := by
  rw [stackOf, ite_eq_left rfl]

/-- An even number of nodes are nodes of the level above. -/
theorem stackOf_double (hash : α → α → α) (f : Nat → α) (l m : Nat) :
    stackOf hash f l (2 * m) = stackOf hash f (l + 1) m := by
  by_cases h : m = 0
  · subst h
    rw [stackOf_zero, stackOf_zero]
  · rw [stackOf, ite_eq_right (by omega), show 2 * m / 2 = m by omega,
      ite_eq_right (by omega), List.append_nil]

/-- An odd number of nodes are nodes of the level above and the last node, which is on top. -/
theorem stackOf_double_succ (hash : α → α → α) (f : Nat → α) (l m : Nat) :
    stackOf hash f l (2 * m + 1) = stackOf hash f (l + 1) m ++ [blockRoot hash f l (2 * m)] := by
  rw [stackOf, ite_eq_right (by omega), show (2 * m + 1) / 2 = m by omega,
    ite_eq_left (by omega), Nat.add_sub_cancel]

/-- The stack holds one node for every set bit. -/
theorem length_stackOf (hash : α → α → α) (f : Nat → α) (n : Nat) :
    ∀ l, (stackOf hash f l n).length = popCount n := by
  induction n using binary_induction with
  | zero => intro l; simp
  | even m ih => intro l; rw [stackOf_double, popCount_double, ih]
  | odd m ih =>
    intro l
    rw [stackOf_double_succ, popCount_double_succ, List.length_append, ih, List.length_singleton]

/-- The stack depends on the leaves that the tree has seen only. -/
theorem stackOf_congr (hash : α → α → α) {f g : Nat → α} (n : Nat) :
    ∀ l, (∀ i, i < n * 2 ^ l → f i = g i) → stackOf hash f l n = stackOf hash g l n := by
  induction n using binary_induction with
  | zero => intro l _; rw [stackOf_zero, stackOf_zero]
  | even m ih =>
    intro l agree
    rw [stackOf_double, stackOf_double, ih (l + 1)]
    intro i lt
    exact agree i (by rw [two_pow_succ, Nat.mul_left_comm, ← Nat.mul_assoc] at lt; exact lt)
  | odd m ih =>
    intro l agree
    have half : m * 2 ^ (l + 1) = 2 * m * 2 ^ l := by
      rw [two_pow_succ, Nat.mul_left_comm, Nat.mul_assoc]
    have whole : (2 * m + 1) * 2 ^ l = 2 * m * 2 ^ l + 2 ^ l := by rw [Nat.add_mul, Nat.one_mul]
    have pos := Nat.two_pow_pos l
    rw [stackOf_double_succ, stackOf_double_succ, ih (l + 1), blockRoot_congr hash]
    · intro i _ hi
      exact agree i hi
    · intro i lt
      exact agree i (by omega)

/-- Nodes of a level are nodes of the levels below, two to the power of the difference each. -/
theorem stackOf_mul_two_pow (hash : α → α → α) (f : Nat → α) (c : Nat) :
    ∀ e l, stackOf hash f l (c * 2 ^ e) = stackOf hash f (l + e) c := by
  intro e
  induction e with
  | zero => intro l; simp
  | succ e ih =>
    intro l
    rw [show c * 2 ^ (e + 1) = 2 * (c * 2 ^ e) by rw [two_pow_succ, Nat.mul_left_comm],
      stackOf_double, ih, Nat.add_right_comm, Nat.add_assoc]

/-- A multiple of `2 ^ z` chunks are nodes of level `z`. -/
theorem stackOf_chunks (hash : α → α → α) (f : Nat → α) (c z : Nat) :
    stackOf hash f 0 (c * 2 ^ z) = stackOf hash f z c := by
  rw [stackOf_mul_two_pow, Nat.zero_add]

/-- A tree that has seen one node keeps it. -/
theorem stackOf_one (hash : α → α → α) (f : Nat → α) (l : Nat) :
    stackOf hash f l 1 = [blockRoot hash f l 0] := by
  have h := stackOf_double_succ hash f l 0
  rwa [stackOf_zero, List.nil_append] at h

end FvSsz2.Proofs.Trees
