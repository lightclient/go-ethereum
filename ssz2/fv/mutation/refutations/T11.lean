import FvSsz2.Claims
import EthLib.Serialization.Proofs.Ssz.Merkle.Merkleize

/-! `ProgressiveTree` for 6,148,914,691,236,517,206 chunks, one more than the 32 trees of depths 0 to
62 hold: the root folds 33 trees. The mutant never leaves the tree of depth 62, so that its root folds
at most 32. The hash function of this proof counts them. -/

open FvSsz2 FvSsz2.Model EthLib.Serialization.Ssz

/-- The value of a node is one more than that of its right child. -/
def counting : Env Nat :=
  { hash := fun _ right => right + 1, zero := 0, zeroRoots := Vector.ofFn fun d => d.val }

theorem counting_lawful : Claims.EnvLawful counting := by
  intro d h
  have roots : ∀ d, zeroRoot counting.hash counting.zero d = d := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih => rw [zeroRoot_succ, ih]; rfl
  rw [roots]
  simp [counting]

/-- `m` trees are not enough for more chunks than they hold, the first of them being tree `k`. -/
theorem progressiveRoot_gt (m : Nat) : ∀ (chunks : List Nat) (k : Nat),
    4 ^ (k + m) < 3 * chunks.length + 4 ^ k →
    m < progressiveRoot counting.hash counting.zero chunks k := by
  induction m with
  | zero =>
    intro chunks k many
    have nonempty : chunks.isEmpty = false := by
      rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff]
      rw [Nat.add_zero] at many
      omega
    rw [progressiveRoot_unfold, nonempty]
    exact Nat.succ_pos _
  | succ m ih =>
    intro chunks k many
    have le : 4 ^ (k + 1) ≤ 4 ^ (k + (m + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    have four : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have nonempty : chunks.isEmpty = false := by
      rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff]
      omega
    rw [progressiveRoot_unfold, nonempty]
    refine Nat.succ_lt_succ (ih (chunks.drop (4 ^ k)) (k + 1) ?_)
    rw [List.length_drop, show k + 1 + m = k + (m + 1) by omega]
    omega

/-- The loop of `root` adds one for every tree. -/
theorem rootLoop_eq (stack : Array Nat) (n : Nat) : ∀ node root,
    Tree.rootLoop counting stack n node = some root → root = node + n := by
  induction n with
  | zero =>
    intro node root run
    exact (Option.some.inj run).symm
  | succ n ih =>
    intro node root run
    obtain ⟨left, _, rest⟩ := Option.bind_eq_some_iff.mp run
    have := ih _ _ rest
    simp only [counting] at this
    omega

theorem root_le {t : Tree Nat} {root : Nat} (progressive : t.progressive = true)
    (depth : t.depth < 64) (run : t.root counting 0 = some root) : root ≤ 32 := by
  rw [Tree.root, ite_eq_right (by simp [progressive])] at run
  dsimp only at run
  split at run
  · obtain ⟨node, last, rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp last
    have := rootLoop_eq _ _ _ _ rest
    simp only [counting] at this
    omega
  · have := rootLoop_eq _ _ _ _ run
    simp only [counting] at this
    omega

/-- The depth of the mutant stays below 64. -/
theorem add_depth {t t' : Tree Nat} (depth : t.depth < 64) (run : t.add counting 0 0 = some t') :
    t'.depth < 64 ∧ t'.progressive = t.progressive := by
  unfold Tree.add at run
  split at run
  · cases run
  · obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp run
    dsimp only at rest
    split at rest
    · rename_i complete
      have := complete.2.1
      cases rest
      exact ⟨by dsimp only; omega, rfl⟩
    · cases rest
      exact ⟨depth, rfl⟩

/-- What the claim says about a tree that `add` fills with zeroed chunks. -/
theorem reach {Holds : Tree Nat → List Nat → Prop} (laws : Claims.ProgressiveTreeLaws counting Holds)
    (n : Nat) (fits : n < 2 ^ 64) :
    ∃ t, Holds t (List.replicate n 0) ∧ t.stack.size = 96 ∧ t.progressive = true ∧ t.depth < 64 := by
  induction n with
  | zero => exact ⟨_, laws.new96, by simp [Tree.new], rfl, Nat.zero_lt_succ _⟩
  | succ n ih =>
    obtain ⟨t, holds, size, progressive, depth⟩ := ih (by omega)
    obtain ⟨t', run, holds', size'⟩ :=
      laws.add t _ 0 holds (.inl ⟨size, by rwa [List.length_replicate]⟩)
    obtain ⟨depth', progressive'⟩ := add_depth depth run
    exact ⟨t', List.replicate_succ' ▸ holds', size'.trans size, progressive'.trans progressive, depth'⟩

theorem not_ProgressiveTree : ¬ Claims.ProgressiveTree := by
  intro claim
  obtain ⟨Holds, laws⟩ := claim Nat counting counting_lawful
  obtain ⟨t, holds, _, progressive, depth⟩ := reach laws 6148914691236517206 (by decide)
  have := root_le progressive depth (laws.root t _ 0 holds)
  have := progressiveRoot_gt 32 (List.replicate 6148914691236517206 0) 0
    (by rw [List.length_replicate]; decide)
  omega

#print axioms not_ProgressiveTree
