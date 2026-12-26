import FvSsz2.Proofs.Trees.Add

/-!
# `Proofs.Trees.Root`: `tree.binaryRoot`

`binaryRoot` has two loops. The first one drops the subtrees at the end whose roots are those of
zeroed trees (`trimLoop_spec`): the root of the whole tree is the same without them. The second
one goes up from the last subtree that is left to the root (`foldLoop_spec`): a set bit of the
count is a node on the stack to the left, and an unset bit is zero padding to the right.
-/

namespace FvSsz2.Proofs.Trees

open EthLib.Serialization.Ssz
open Model (Env Tree shr trailingZeros64 getInt)
open Claims (EnvLawful)

variable {α : Type}

/-- `zeroRoots[d]` for a depth of at most 64. -/
theorem zeroRoots_get {env : Env α} (law : EnvLawful env) {d : Nat} (h : d < 65) :
    env.zeroRoots[d]? = some (zeroRoot env.hash env.zero d) := by
  rw [Vector.getElem?_eq_getElem h, law d h]

/-! ## The first loop -/

/-- The first loop of `binaryRoot` ends at a count of zero. -/
theorem trimLoop_zero [DecidableEq α] (env : Env α) (stack : Array α) (fuel : Nat) (top : Int) :
    Tree.trimLoop env stack (fuel + 1) top 0 = some (top, 0) := by
  rw [Tree.trimLoop, ite_eq_left rfl]

/-- An iteration of the first loop of `binaryRoot`. -/
theorem trimLoop_step [DecidableEq α] (env : Env α) {stack : Array α} (fuel : Nat) {top : Nat}
    {count : UInt64} {node zero : α} (nonzero : count ≠ 0) (get : stack[top]? = some node)
    (table : env.zeroRoots[trailingZeros64 count]? = some zero) :
    Tree.trimLoop env stack (fuel + 1) (top : Int) count
      = if node = zero then
          Tree.trimLoop env stack fuel ((top : Int) - 1) (count &&& (count - 1))
        else some ((top : Int), count) := by
  rw [Tree.trimLoop, ite_eq_right nonzero, getInt_natCast, get, table]
  rfl

/-- The first loop of `binaryRoot`. It leaves a count whose chunks have the same root as all of
them, and the nodes of that count on the stack. It needs one check of its condition for every set
bit of the count, and one more. -/
theorem trimLoop_spec [DecidableEq α] (env : Env α) (law : EnvLawful env) (f : Nat → α)
    (base : List α) (stack : Array α) (depth fuel : Nat) :
    ∀ count : UInt64,
      popCount count.toNat < fuel →
      count.toNat ≤ 2 ^ depth →
      StackIs stack (base ++ stackOf env.hash f 0 count.toNat) →
      ∃ count' : UInt64,
        Tree.trimLoop env stack fuel (((base.length + popCount count.toNat : Nat) : Int) - 1) count
          = some (((base.length + popCount count'.toNat : Nat) : Int) - 1, count') ∧
        count'.toNat ≤ 2 ^ depth ∧
        StackIs stack (base ++ stackOf env.hash f 0 count'.toNat) ∧
        subtreeRoot env.hash depth (cut env.zero f count'.toNat)
          = subtreeRoot env.hash depth (cut env.zero f count.toNat) := by
  induction fuel with
  | zero => intro count lt; omega
  | succ fuel ih =>
    intro count lt fits is
    by_cases zero : count = 0
    · subst zero
      exact ⟨0, trimLoop_zero env stack fuel _, fits, is, rfl⟩
    · obtain ⟨m, hm⟩ := trailingZeros64_spec zero
      obtain ⟨z, hz⟩ : ∃ z, trailingZeros64 count = z := ⟨_, rfl⟩
      rw [hz] at hm
      have level := (odd_mul_le (hm ▸ fits)).1
      have small : z < 64 := lt_of_odd_mul (hm ▸ count.toNat_lt)
      have pc : popCount count.toNat = popCount m + 1 := by
        rw [hm, popCount_mul_two_pow, popCount_double_succ]
      have top : ((base.length + popCount count.toNat : Nat) : Int) - 1
          = ((base.length + popCount m : Nat) : Int) := by
        rw [pc]
        omega
      have is' := is
      rw [hm, stackOf_chunks, stackOf_double_succ, ← List.append_assoc] at is'
      have get := is'.get
      rw [List.length_append, length_stackOf] at get
      have table : env.zeroRoots[trailingZeros64 count]? = some (zeroRoot env.hash env.zero z) := by
        rw [hz]
        exact zeroRoots_get law (by omega)
      rw [top, trimLoop_step env fuel zero get table]
      by_cases isZero : blockRoot env.hash f z (2 * m) = zeroRoot env.hash env.zero z
      · have step := ih (count &&& (count - 1))
        rw [toNat_and_pred hm, popCount_mul_two_pow, popCount_double, stackOf_chunks,
          stackOf_double] at step
        have smaller : 2 * m * 2 ^ z ≤ (2 * m + 1) * 2 ^ z := Nat.mul_le_mul_right _ (by omega)
        obtain ⟨count', run, fits', is'', root⟩ := step (by omega) (by omega) is'.left
        refine ⟨count', ?_, fits', is'', root.trans ?_⟩
        · rw [ite_eq_left isZero]
          exact run
        · rw [hm]
          exact subtreeRoot_cut_block env.hash env.zero f level isZero
      · refine ⟨count, ?_, fits, is, rfl⟩
        rw [ite_eq_right isZero, top]

/-! ## The second loop -/

/-- An iteration of the second loop of `binaryRoot` at a set bit: the node on top of the stack is
to the left. -/
theorem foldLoop_left (env : Env α) {stack : Array α} (steps level : Nat) {c : UInt64}
    {top : Nat} {left : α} (node : α) (odd : c.toNat % 2 = 1) (get : stack[top]? = some left) :
    Tree.foldLoop env stack (steps + 1) level c ((top + 1 : Nat) : Int) node
      = Tree.foldLoop env stack steps (level + 1) (c >>> 1) (top : Int) (env.hash left node) := by
  have pred : ((top + 1 : Nat) : Int) - 1 = (top : Int) := by omega
  rw [Tree.foldLoop, and_one_beq_one, decide_eq_true odd, pred, getInt_natCast, get]
  rfl

/-- An iteration of the second loop of `binaryRoot` at an unset bit: zero padding is to the
right. -/
theorem foldLoop_right (env : Env α) (stack : Array α) (steps : Nat) {level : Nat} {c : UInt64}
    (top : Int) (node : α) {zero : α} (even : ¬ c.toNat % 2 = 1)
    (table : env.zeroRoots[level]? = some zero) :
    Tree.foldLoop env stack (steps + 1) level c top node
      = Tree.foldLoop env stack steps (level + 1) (c >>> 1) top (env.hash node zero) := by
  rw [Tree.foldLoop, and_one_beq_one, decide_eq_false even, table]
  rfl

/-- The second loop of `binaryRoot`. It starts at node `c` of a level, with the nodes of the
first `c` nodes of that level on the stack and zeroed leaves after the node, and goes up `steps`
levels. -/
theorem foldLoop_spec (env : Env α) (law : EnvLawful env) (g : Nat → α) (base : List α)
    (stack : Array α) (steps : Nat) :
    ∀ (level : Nat) (c : UInt64),
      level + steps ≤ 64 →
      (∀ i, (c.toNat + 1) * 2 ^ level ≤ i → g i = env.zero) →
      StackIs stack (base ++ stackOf env.hash g level c.toNat) →
      Tree.foldLoop env stack steps level c ((base.length + popCount c.toNat : Nat) : Int)
          (blockRoot env.hash g level c.toNat)
        = some (blockRoot env.hash g (level + steps) (c.toNat / 2 ^ steps)) := by
  induction steps with
  | zero =>
    intro level c _ _ _
    rw [Tree.foldLoop, Nat.pow_zero, Nat.div_one]
    rfl
  | succ steps ih =>
    intro level c deep zeros is
    have half : (c >>> 1).toNat = c.toNat / 2 := toNat_shiftRight_one c
    have result : c.toNat / 2 ^ (steps + 1) = c.toNat / 2 / 2 ^ steps := by
      rw [Nat.div_div_eq_div_mul, two_pow_succ]
    have step := ih (level + 1) (c >>> 1) (by omega)
    rw [half] at step
    rw [result, show level + (steps + 1) = level + 1 + steps by omega]
    by_cases odd : c.toNat % 2 = 1
    · obtain ⟨m, hm⟩ : ∃ m, c.toNat = 2 * m + 1 := ⟨c.toNat / 2, by omega⟩
      rw [hm] at zeros is step ⊢
      rw [show (2 * m + 1) / 2 = m by omega] at step ⊢
      rw [stackOf_double_succ, ← List.append_assoc] at is
      have get := is.get
      rw [List.length_append, length_stackOf] at get
      rw [popCount_double_succ, ← Nat.add_assoc, foldLoop_left env steps level _ odd get,
        ← blockRoot_succ env.hash g level m]
      refine step (fun i le => zeros i ?_) is.left
      rw [two_pow_succ, ← Nat.mul_assoc, show (m + 1) * 2 = 2 * m + 1 + 1 by omega] at le
      exact le
    · obtain ⟨m, hm⟩ : ∃ m, c.toNat = 2 * m := ⟨c.toNat / 2, by omega⟩
      rw [hm] at zeros is step ⊢
      rw [show 2 * m / 2 = m by omega] at step ⊢
      rw [stackOf_double] at is
      have next : (2 * m + 1) * 2 ^ level ≤ (m + 1) * 2 ^ (level + 1) := by
        rw [two_pow_succ, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega)
      have padding : blockRoot env.hash g level (2 * m + 1) = zeroRoot env.hash env.zero level :=
        blockRoot_zeros env.hash env.zero fun i le _ => zeros i le
      rw [popCount_double, foldLoop_right env stack steps _ _ odd (zeroRoots_get law (by omega)),
        ← padding, ← blockRoot_succ env.hash g level m]
      exact step (fun i le => zeros i (by omega)) is

/-! ## `binaryRoot` -/

/-- Chunks past the end of a list read as zero. -/
theorem padded_of_length_le (zero : α) (chunks : List α) {i : Nat} (le : chunks.length ≤ i) :
    padded zero chunks.toArray i = zero := by
  unfold padded
  rw [List.getElem?_toArray, List.getElem?_eq_none le]
  rfl

/-- `binaryRoot(depth)` "returns the root of the current binary tree, padded with zeroed chunks to
the given depth", and does not touch the nodes at the bottom of the stack. -/
theorem binaryRoot_spec [DecidableEq α] (env : Env α) (law : EnvLawful env) {base : List α}
    {t : Tree α} {cur : List α} (h : Frontier env base t.count t.nodes t.stack cur) {depth : Nat}
    (deep : depth ≤ 64) (fits : cur.length ≤ 2 ^ depth) :
    t.binaryRoot env depth = some (subtreeRoot env.hash depth (padded env.zero cur.toArray)) := by
  obtain ⟨hcount, hnodes, hstack⟩ := h
  have trim := trimLoop_spec env law (padded env.zero cur.toArray) base t.stack depth 65 t.count
  rw [hcount] at trim
  obtain ⟨count', run, fits', is, root⟩ := trim
    (by have := popCount_le (hcount ▸ t.count.toNat_lt); omega) fits hstack
  rw [cut_eq_self env.zero fun i le => padded_of_length_le env.zero cur le] at root
  rw [← root]
  unfold Tree.binaryRoot
  rw [hnodes, run]
  simp only [Option.bind_eq_bind, Option.bind_some]
  by_cases zero : count' = 0
  · subst zero
    rw [ite_eq_left rfl, zeroRoots_get law (by omega), ← subtreeRoot_const_zero]
    rfl
  · obtain ⟨m, hm⟩ := trailingZeros64_spec zero
    obtain ⟨z, hz⟩ : ∃ z, trailingZeros64 count' = z := ⟨_, rfl⟩
    rw [hz] at hm
    obtain ⟨level, small⟩ := odd_mul_le (hm ▸ fits')
    have top : ((base.length + popCount count'.toNat : Nat) : Int) - 1
        = ((base.length + popCount (2 * m) : Nat) : Int) := by
      rw [hm, popCount_mul_two_pow, popCount_double_succ, popCount_double]
      omega
    rw [hm, stackOf_chunks, stackOf_double_succ, ← List.append_assoc] at is
    have get := is.get
    rw [List.length_append, length_stackOf, ← popCount_double m] at get
    have smaller : 2 * m * 2 ^ z ≤ (2 * m + 1) * 2 ^ z := Nat.mul_le_mul_right _ (by omega)
    have node : blockRoot env.hash (padded env.zero cur.toArray) z (2 * m)
        = blockRoot env.hash (cut env.zero (padded env.zero cur.toArray) ((2 * m + 1) * 2 ^ z))
          z (2 * m) := by
      refine blockRoot_congr env.hash fun i _ lt => ?_
      unfold cut
      rw [ite_eq_left lt]
    have below : StackIs t.stack (base ++ stackOf env.hash
        (cut env.zero (padded env.zero cur.toArray) ((2 * m + 1) * 2 ^ z)) z (2 * m)) := by
      rw [stackOf_double, ← stackOf_congr env.hash m (z + 1)
        (f := padded env.zero cur.toArray)]
      · exact is.left
      · intro i lt
        rw [two_pow_succ, Nat.mul_left_comm, ← Nat.mul_assoc] at lt
        unfold cut
        rw [ite_eq_left (by omega)]
    have fold := foldLoop_spec env law
      (cut env.zero (padded env.zero cur.toArray) ((2 * m + 1) * 2 ^ z)) base t.stack (depth - z) z
      (shr count' z - 1)
    rw [toNat_shr_pred hm] at fold
    rw [ite_eq_right zero, top, getInt_natCast, get, hz, hm, node]
    simp only [Option.bind_some]
    rw [fold (by omega) (fun i le => by unfold cut; rw [ite_eq_right (by omega)]) below,
      Nat.div_eq_of_lt (by omega), blockRoot_root, show z + (depth - z) = depth by omega]

end FvSsz2.Proofs.Trees
