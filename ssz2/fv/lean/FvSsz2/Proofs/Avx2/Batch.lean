import FvSsz2.Claims
import FvSsz2.Proofs.Avx2.Rows

/-! # One batch of up to four parent hashes, before writing the results in place -/

namespace FvSsz2.Proofs.Avx2

open Model

/-- The two children of parent `k` in the source array. -/
private def children (nodes : Array Root) (k : Nat) : Root × Root :=
  (nodes.getD (2 * k) Root.zero, nodes.getD (2 * k + 1) Root.zero)

/-- The value required at output index `k`. -/
def parent (nodes : Array Root) (k : Nat) : Root :=
  Model.hash (children nodes k).1 (children nodes k).2

/-- A checked array read within the source slice succeeds with the value used in the claim. -/
theorem get_node (nodes : Array Root) (k : Nat) (hk : k < nodes.size) :
    nodes[k]? = some (nodes.getD k Root.zero) :=
  Array.getElem?_eq_some_iff.mpr ⟨hk, Array.getElem_eq_getD Root.zero⟩

/-- The checked reads in the first inner loop return the requested pairs in order. -/
private theorem read_pairs (nodes : Array Root) (d : Nat) (is : List Nat)
    (h : ∀ i ∈ is, 2 * (d + i) + 1 < nodes.size) :
    (is.mapM fun i => do
      let l ← nodes[2 * (d + i)]?
      let r ← nodes[2 * (d + i) + 1]?
      pure (l, r)) = some (is.map fun i => children nodes (d + i)) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have hi := h i (by simp)
    rw [List.mapM_cons, ih (fun k hk => h k (List.mem_cons_of_mem i hk))]
    simp only [get_node nodes (2 * (d + i)) (by omega), get_node nodes _ hi,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.map_cons, children]

/-- The ten message lanes and the two padding lanes supplied by the load loop. -/
private def input (l r : Root) : Lanes :=
  Vector.ofFn fun k : Fin 25 =>
    if k.val < 5 then l.lane k.val
    else if k.val < 10 then r.lane (k.val - 5)
    else if k.val = 10 then 0x1f
    else if k.val = 16 then (1 : UInt64) <<< 63
    else 0

/-- Only the first five lanes of the permutation are stored. -/
private def digest (s : Lanes) : Root := Root.ofLanes s[0] s[1] s[2] s[3] s[4]

/-- This layout has exactly the same message and padding as the scalar hash. -/
private theorem digest_input (l r : Root) : digest (f1600 (input l r)) = Model.hash l r := by
  unfold Model.hash
  apply congrArg digest
  apply congrArg f1600
  apply Vector.ext
  intro i hi
  simp only [input, Vector.getElem_ofFn, Vector.getElem_set, Vector.getElem_replicate]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14
  | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 => rfl
  | _ + 25 => omega

/-- Each active state is loaded from its own pair, including the two padding words. -/
private theorem load (nodes : Array Root) (d m : Nat) (h : 2 * (d + m) ≤ nodes.size) :
    ∃ a, x4Load nodes d m = some a ∧ ∀ j : Fin 4, j.val < m →
      column j a = input (children nodes (d + j.val)).1 (children nodes (d + j.val)).2 := by
  have hr := read_pairs nodes d (List.range m) (by
    intro i hi
    have := List.mem_range.mp hi
    omega)
  unfold x4Load
  rw [hr]
  simp only [Option.bind_eq_bind, Option.bind_some]
  refine ⟨_, rfl, ?_⟩
  intro j hj
  apply Vector.ext
  intro i hi
  simp only [column_get, Fin.getElem_fin, Vector.getElem_ofFn, List.getElem?_map,
    List.getElem?_range hj, Option.map_some, children, input]

/-- The five words selected by the store loop at local index `i`. -/
def output (a : Lanes4) (i : Nat) : Root :=
  let word := fun j : Fin 25 => a[j].toArray.getD i 0
  Root.ofLanes (word 0) (word 1) (word 2) (word 3) (word 4)

/-- Inside a register the default value of `getD` is never used. -/
private theorem get_word (i : Nat) (hi : i < 4) (w : Ymm) :
    w.toArray.getD i 0 = w[i] :=
  (Array.getElem_eq_getD (xs := w.toArray) (i := i) (h := by simpa using hi) 0).symm

/-- An active store extracts the digest of the corresponding scalar state. -/
private theorem output_eq (a : Lanes4) (i : Nat) (hi : i < 4) :
    output a i = digest (column ⟨i, hi⟩ a) := by
  simp only [output, get_word i hi, digest, column_get, Fin.getElem_fin]
  rfl

/-- Loading and permuting a batch supplies the right parent to every active store. -/
theorem batch (perm : Claims.KeccakF1600x4) (nodes : Array Root) (d m : Nat)
    (h : 2 * (d + m) ≤ nodes.size) (hm : m ≤ 4) :
    ∃ a, x4Load nodes d m = some a ∧ ∀ i, i < m →
      output (keccakF1600x4 a roundConstants) i = parent nodes (d + i) := by
  obtain ⟨a, ha, hin⟩ := load nodes d m h
  refine ⟨a, ha, ?_⟩
  intro i hi
  have hi4 := Nat.lt_of_lt_of_le hi hm
  have hp : column ⟨i, hi4⟩ (keccakF1600x4 a roundConstants) = f1600 (column ⟨i, hi4⟩ a) :=
    perm a ⟨i, hi4⟩
  rw [output_eq _ i hi4, hp, hin ⟨i, hi4⟩ hi, digest_input]
  rfl

end FvSsz2.Proofs.Avx2
