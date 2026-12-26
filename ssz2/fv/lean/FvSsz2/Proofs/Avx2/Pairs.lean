import FvSsz2.Proofs.Avx2.Batch

/-!
# In-place hashing of pairs

The vector stores and the scalar loop extend the same prefix of completed parents.
Each batch is loaded before its first store, and both children of every remaining
parent lie in the untouched suffix.
-/

namespace FvSsz2.Proofs.Avx2

open Model

/-- Exactly the first `d` destinations have been filled, relative to the original array. -/
private structure Written (src nodes : Array Root) (d : Nat) : Prop where
  size : nodes.size = src.size
  parents : ∀ i, i < d → nodes[i]? = some (parent src i)
  rest : ∀ i, d ≤ i → nodes[i]? = src[i]?

/-- The next in-bounds store extends the prefix by one and preserves the rest. -/
private theorem Written.write {src nodes : Array Root} {d : Nat} (w : Written src nodes d)
    (r : Root) (hd : d < nodes.size) (hr : r = parent src d) :
    Written src (nodes.setIfInBounds d r) (d + 1) := by
  refine ⟨by rw [Array.size_setIfInBounds, w.size], ?_, ?_⟩
  · intro i hi
    by_cases he : d = i
    · subst i
      rw [Array.getElem?_setIfInBounds_self_of_lt hd, hr]
    · rw [Array.getElem?_setIfInBounds_ne he, w.parents i (by omega)]
  · intro i hi
    rw [Array.getElem?_setIfInBounds_ne (by omega : d ≠ i), w.rest i (by omega)]

/-- No earlier destination has overwritten either child of a remaining parent. -/
private theorem Written.parent_eq {src nodes : Array Root} {d : Nat} (w : Written src nodes d)
    (k : Nat) (hk : d ≤ k) : parent nodes k = parent src k := by
  have read (i : Nat) (hi : d ≤ i) : nodes.getD i Root.zero = src.getD i Root.zero := by
    rw [Array.getD_eq_getD_getElem?, w.rest i hi, Array.getD_eq_getD_getElem?]
  change Model.hash (nodes.getD (2 * k) Root.zero) (nodes.getD (2 * k + 1) Root.zero) = _
  rw [read (2 * k) (by omega), read (2 * k + 1) (by omega)]
  rfl

/-- The store loop consumes the remaining words of a batch and extends the prefix to `d+m`. -/
private theorem store (src : Array Root) (d m : Nat) (h : d + m ≤ src.size) (a : Lanes4)
    (ha : ∀ i, i < m → output a i = parent src (d + i))
    (todo i : Nat) (hi : i + todo = m) (nodes : Array Root) (w : Written src nodes (d + i)) :
    ∃ out, x4Store a d todo i nodes = some out ∧ Written src out (d + m) := by
  induction todo generalizing i nodes with
  | zero =>
    have : i = m := hi
    subst i
    exact ⟨nodes, rfl, w⟩
  | succ todo ih =>
    have hs := w.size
    rw [x4Store, ite_eq_right (show ¬nodes.size ≤ d + i by omega)]
    exact ih (i + 1) (by omega) _ (w.write (output a i) (by omega) (ha i (by omega)))

/-- The scalar loop completes the untouched suffix, including when AVX2 is disabled. -/
private theorem scalar (src : Array Root) (n : Nat) (h : 2 * n ≤ src.size)
    (todo d : Nat) (hd : d + todo = n) (nodes : Array Root) (w : Written src nodes d) :
    ∃ out, hashPairsGeneric.go rootEnv todo d nodes = some out ∧ Written src out n := by
  induction todo generalizing d nodes with
  | zero =>
    have : d = n := hd
    subst d
    exact ⟨nodes, rfl, w⟩
  | succ todo ih =>
    have hs := w.size
    have hl := get_node nodes (2 * d) (by omega)
    have hr := get_node nodes (2 * d + 1) (by omega)
    rw [hashPairsGeneric.go]
    simp only [hl, hr, Option.bind_eq_bind, Option.bind_some, ite_eq_right (show ¬nodes.size ≤ d by omega)]
    exact ih (d + 1) (by omega) _ (w.write (parent nodes d) (by omega) (w.parent_eq d (Nat.le_refl d)))

/-- One unit of fuel handles the final zero or one parent; earlier units handle four each. -/
private theorem loop (perm : Claims.KeccakF1600x4) (useAVX2 : Bool)
    (src : Array Root) (n : Nat) (h : 2 * n ≤ src.size)
    (fuel d : Nat) (hd : d ≤ n) (hf : n - d + 3 ≤ 4 * fuel)
    (nodes : Array Root) (w : Written src nodes d) :
    ∃ out, hashPairsAvx2Loop useAVX2 n fuel d nodes = some out ∧ Written src out n := by
  induction fuel generalizing d nodes with
  | zero => omega
  | succ fuel ih =>
    rw [hashPairsAvx2Loop]
    split
    · rename_i avx2
      let m := min (n - d) 4
      have hs := w.size
      have hdm : d + m ≤ n := by omega
      obtain ⟨a, hload, ha⟩ := batch perm nodes d m (by omega) (by omega)
      have correct (i : Nat) (hi : i < m) :
          output (keccakF1600x4 a roundConstants) i = parent src (d + i) :=
        (ha i hi).trans (w.parent_eq (d + i) (by omega))
      obtain ⟨next, hstore, wn⟩ := store src d m (by omega) _ correct m 0 (by omega) nodes w
      dsimp only [m] at hload hstore
      have cpu : keccakF1600x4OnCpu useAVX2 a roundConstants =
          some (keccakF1600x4 a roundConstants) := by
        rw [keccakF1600x4OnCpu, avx2.1]
        rfl
      simp only [hload, cpu, hstore, Option.bind_eq_bind, Option.bind_some]
      rw [ite_eq_right (show ¬ n < d + min (n - d) 4 by omega)]
      exact ih (d + m) hdm (by omega) next wn
    · exact scalar src n h (n - d) d (by omega) nodes w

/-- Starting at zero with the model's fuel gives the required prefix and an unchanged suffix. -/
theorem hash_pairs (perm : Claims.KeccakF1600x4) (useAVX2 : Bool) :
    Claims.HashPairsCorrect (hashPairsAvx2 useAVX2) := by
  intro nodes n h
  have w : Written nodes nodes 0 := ⟨rfl, fun _ hi => by omega, fun _ _ => rfl⟩
  obtain ⟨out, hout, wo⟩ := loop perm useAVX2 nodes n h (n / 4 + 2) 0 (by omega) (by omega) nodes w
  exact ⟨out, hout, wo.size, wo.parents, wo.rest⟩

end FvSsz2.Proofs.Avx2
