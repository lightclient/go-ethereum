import FvSsz2.Proofs.Reader.Block
import FvSsz2.Proofs.Reader.Numbers

/-!
# `Proofs.Reader.Binary`: `binaryRoot` of `reader`

`binaryRoot(n, depth)` is the root of the tree of the given depth over the next `n` chunks. Above a
depth of 6 it adds blocks of 64 chunks to a `tree`, for which the module uses the laws of
`Claims.BinaryTree`. The last block can hold fewer chunks. Zeroed ones after them do not change the
root.
-/

namespace FvSsz2.Proofs.Reader

open EthLib.Serialization.Ssz
open Model (Root Reader HashPairs Tree)

/-- One iteration of the loop of `binaryRoot` adds the next block of up to 64 chunks to the tree,
padded with zeroed ones. -/
theorem blocksLoop_succ (lawful : Claims.EnvLawful Model.rootEnv) {hp : HashPairs}
    (hhp : Claims.HashPairsCorrect hp) {Stored : Tree Root → List Root → Prop}
    (laws : Claims.BinaryTreeLaws Model.rootEnv Stored) (fuel : Nat) {r : Reader} {b : List UInt8}
    (h : Holds r b) {t : Tree Root} {done : List Root} (ht : Stored t done) {n : UInt64}
    (hn : n ≠ 0) (haligned : done.length % 64 = 0) (hbound : done.length + 64 < 2 ^ 64) :
    ∃ r' t', Reader.blocksLoop hp (fuel + 1) r t n =
        Reader.blocksLoop hp fuel r' t' (n - min n (Model.shl 1 Model.blockDepth)) ∧
      Holds r' (b.drop (40 * min n.toNat 64)) ∧
      Stored t' (done ++ chunks (min n.toNat 64) b ++
        List.replicate (64 - min n.toNat 64) Root.zero) := by
  have hpos := toNat_pos hn
  have hsize : (min n (Model.shl 1 Model.blockDepth)).toNat = min n.toNat 64 :=
    min_shl_toNat n (by decide)
  obtain ⟨r', hblock, hr'⟩ := blockRoot_eq lawful hhp (n := min n.toNat 64)
    (depth := Model.blockDepth) h (by omega) (Nat.min_le_right _ _) (by decide)
  obtain ⟨t', hadd, ht'⟩ := laws.add t done (chunks (min n.toNat 64) b) Model.blockDepth ht
    (by decide) haligned (by rw [chunks_length]; exact Nat.min_le_right _ _) hbound
  rw [chunks_length] at ht'
  refine ⟨r', t', ?_, hr', ht'⟩
  rw [Reader.blocksLoop, ite_eq_left (UInt64.pos_iff_ne_zero.mpr hn)]
  simp only [hsize, Option.bind_eq_bind, hblock, Option.bind_some]
  exact congrArg (Option.bind · _) hadd

/-- The loop of `binaryRoot` adds the next `n` chunks to the tree, and zeroed ones up to the next
multiple of 64. -/
theorem blocksLoop_eq (lawful : Claims.EnvLawful Model.rootEnv) {hp : HashPairs}
    (hhp : Claims.HashPairsCorrect hp) {Stored : Tree Root → List Root → Prop}
    (laws : Claims.BinaryTreeLaws Model.rootEnv Stored) (fuel : Nat) {r : Reader} {b : List UInt8}
    (h : Holds r b) {t : Tree Root} {done : List Root} (ht : Stored t done) {n : UInt64}
    (hn : n ≠ 0) (haligned : done.length % 64 = 0) (hbound : done.length + n.toNat + 64 ≤ 2 ^ 64)
    (hfuel : (n.toNat + 63) / 64 < fuel) :
    ∃ r' t' free, Reader.blocksLoop hp fuel r t n = some (r', t') ∧
      Holds r' (b.drop (40 * n.toNat)) ∧
      Stored t' (done ++ chunks n.toNat b ++ List.replicate free Root.zero) ∧
      free < 64 ∧ (done.length + n.toNat + free) % 64 = 0 := by
  induction fuel generalizing r b t done n with
  | zero => omega
  | succ fuel ih =>
    have hpos := toNat_pos hn
    have hrest : (n - min n (Model.shl 1 Model.blockDepth)).toNat = n.toNat - min n.toNat 64 :=
      sub_min_shl_toNat n (by decide)
    obtain ⟨r₁, t₁, hstep, h₁, ht₁⟩ :=
      blocksLoop_succ lawful hhp laws fuel h ht hn haligned (by omega)
    rw [hstep]
    by_cases hlast : n.toNat ≤ 64
    · rw [Nat.min_eq_left hlast] at h₁ ht₁ hrest
      rw [(UInt64.toNat_inj (b := 0)).mp (hrest.trans (Nat.sub_self _))]
      obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      exact ⟨r₁, t₁, 64 - n.toNat, rfl, h₁, ht₁, by omega, by omega⟩
    · have hfull : n.toNat = 64 + (n.toNat - 64) := by omega
      rw [Nat.min_eq_right (by omega)] at h₁ ht₁ hrest
      rw [Nat.sub_self, List.replicate_zero, List.append_nil] at ht₁
      have hlen : (done ++ chunks 64 b).length = done.length + 64 := by
        rw [List.length_append, chunks_length]
      obtain ⟨r₂, t₂, free, hloop, h₂, ht₂, hfree, hmod⟩ := ih h₁ ht₁
        (n := n - min n (Model.shl 1 Model.blockDepth))
        (fun hz => by rw [hz, UInt64.toNat_zero] at hrest; omega) (by omega) (by omega) (by omega)
      rw [hrest, List.append_assoc done, ← chunks_add, ← hfull] at ht₂
      rw [hrest, List.drop_drop, ← Nat.mul_add, ← hfull] at h₂
      exact ⟨r₂, t₂, free, hloop, h₂, ht₂, hfree, by omega⟩

/-- `binaryRoot(n, depth)` above a depth of 6, for a number of chunks that the tree has room for. -/
theorem binaryRoot_blocks (lawful : Claims.EnvLawful Model.rootEnv) {hp : HashPairs}
    (hhp : Claims.HashPairsCorrect hp) (binaryTree : Claims.BinaryTree) {r : Reader}
    {b : List UInt8} (h : Holds r b) {n : UInt64} (hpos : n ≠ 0) {depth : Nat} (hblock : 6 < depth)
    (hdepth : depth ≤ 64) (hn : n.toNat ≤ 2 ^ depth) (hbound : n.toNat + 64 ≤ 2 ^ 64) :
    ∃ r', r.binaryRoot hp n depth =
        some (r', subtreeRoot Model.hash depth (padded Root.zero (chunks n.toNat b).toArray)) ∧
      Holds r' (b.drop (40 * n.toNat)) := by
  obtain ⟨Stored, laws⟩ := binaryTree Root Model.rootEnv lawful
  obtain ⟨r', t, free, hloop, hr', ht, hfree, hmod⟩ :=
    blocksLoop_eq lawful hhp laws (n.toNat / 64 + 2) h laws.new hpos rfl (by simpa using hbound)
      (by omega)
  have hroom : 2 ^ depth = 64 * 2 ^ (depth - 6) := by
    rw [show 64 = 2 ^ 6 from rfl, ← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hblock)]
  rw [List.nil_append] at ht
  rw [List.length_nil, Nat.zero_add] at hmod
  have hroot := laws.root t _ depth ht hdepth (by
    rw [List.length_append, chunks_length, List.length_replicate]
    omega)
  refine ⟨r', ?_, hr'⟩
  rw [Reader.binaryRoot, ite_eq_right hpos, ite_eq_right (by omega),
    ite_eq_right (show ¬depth ≤ Model.blockDepth from Nat.not_le.mpr hblock)]
  simp only [Option.bind_eq_bind, Option.bind_some, hroot,
    show Reader.blocksLoop hp (n.toNat / 2 ^ Model.blockDepth + 2) r (Tree.new Root.zero 64) n = _
      from hloop]
  rw [← List.append_toArray, List.toArray_replicate]
  exact congrArg (fun leaves => some (r', subtreeRoot Model.hash depth leaves))
    (padded_append_zeros Root.zero _ free)

/-- `binaryRoot(n, depth)` returns the root of the tree of the given depth over the next `n` chunks,
and does not panic, for a number of chunks that the tree has room for. -/
theorem binaryRoot_eq (lawful : Claims.EnvLawful Model.rootEnv) {hp : HashPairs}
    (hhp : Claims.HashPairsCorrect hp) (binaryTree : Claims.BinaryTree) {r : Reader}
    {b : List UInt8} (h : Holds r b) {n : UInt64} {depth : Nat} (hdepth : depth ≤ 64)
    (hn : n.toNat ≤ 2 ^ depth) (hbound : n.toNat + 64 ≤ 2 ^ 64) :
    ∃ r', r.binaryRoot hp n depth =
        some (r', subtreeRoot Model.hash depth (padded Root.zero (chunks n.toNat b).toArray)) ∧
      Holds r' (b.drop (40 * n.toNat)) := by
  by_cases hzero : n = 0
  · subst hzero
    refine ⟨r, ?_, by simpa using h⟩
    rw [Reader.binaryRoot, ite_eq_left rfl, zeroRoots_getElem? lawful hdepth, Option.map_some,
      ← subtreeRoot_const_zero]
    rfl
  have hpos := toNat_pos hzero
  by_cases hleaf : depth = 0
  · subst hleaf
    obtain ⟨r', hnext, hr'⟩ := next_eq h
    have hone : n.toNat = 1 := Nat.le_antisymm hn hpos
    refine ⟨r', ?_, by rwa [hone]⟩
    rw [Reader.binaryRoot, ite_eq_right hzero, ite_eq_left rfl, hnext, hone]
    rfl
  by_cases hblock : depth ≤ 6
  · have hfits : 2 ^ depth ≤ 64 := Nat.pow_le_pow_right (by decide) hblock
    rw [Reader.binaryRoot, ite_eq_right hzero, ite_eq_right hleaf,
      ite_eq_left (show depth ≤ Model.blockDepth from hblock)]
    exact blockRoot_eq lawful hhp h hpos (Nat.le_trans hn hfits) hdepth
  · exact binaryRoot_blocks lawful hhp binaryTree h hzero (Nat.not_le.mp hblock) hdepth hn hbound

end FvSsz2.Proofs.Reader
