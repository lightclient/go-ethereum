import EthLib.Serialization.Proofs.Ssz.Flat.Fold
import FvSsz2.Proofs.Reader.Next

/-!
# `Proofs.Reader.Block`: `blockRoot` of `reader`

`blockRoot` reads up to 64 chunks and hashes them level by level. The first `n` nodes of the buffer
are those of the level that the loop has reached. All nodes of the level after them are roots of
zeroed trees. One iteration computes the nodes of the level above, which are `levelFold` of these.
-/

namespace FvSsz2.Proofs.Reader

open EthLib.Serialization.Ssz
open Model (Root Reader HashPairs)

/-- A lookup in the table of zeroed trees does not panic up to a depth of 64. -/
theorem zeroRoots_getElem? (lawful : Claims.EnvLawful Model.rootEnv) {d : Nat} (hd : d ≤ 64) :
    Model.zeroRoots[d]? = some (zeroRoot Model.hash Root.zero d) := by
  rw [Vector.getElem?_eq_getElem (by omega)]
  exact congrArg some (lawful d (by omega))

/-- Reading the leaves of a tree from a list is reading them from the array of the list. -/
theorem paddedList_eq_padded (zero : Root) (nodes : List Root) :
    paddedList zero nodes = padded zero nodes.toArray := by
  funext i
  rw [paddedList, padded, List.getElem?_toArray]

/-- The buffer, with the root of a zeroed tree after the first `n` nodes if `n` is odd. -/
def paired (nodes : Array Root) (n : Nat) (zero : Root) : Array Root :=
  if n % 2 = 1 then nodes.setIfInBounds n zero else nodes

/-- `paired` does not change the size of the buffer. -/
theorem paired_size (nodes : Array Root) (n : Nat) (zero : Root) :
    (paired nodes n zero).size = nodes.size := by
  unfold paired
  split <;> simp

/-- The nodes that `hashPairs` reads: the first `n` of the buffer, and then a zeroed subtree. -/
theorem paired_getD {nodes : Array Root} {n i : Nat} (zero : Root) (hn : n ≤ nodes.size)
    (hpair : 2 * ((n + 1) / 2) ≤ nodes.size) (hi : i < 2 * ((n + 1) / 2)) :
    (paired nodes n zero).getD i Root.zero = paddedList zero (nodes.toList.take n) i := by
  simp only [paired, paddedList, Array.getD_eq_getD_getElem?, List.getElem?_take,
    Array.getElem?_toList]
  by_cases hlt : i < n
  · have hget : nodes[i]? = some nodes[i] := Array.getElem?_eq_getElem (by omega)
    rw [ite_eq_left hlt]
    split
    · rw [Array.getElem?_setIfInBounds_ne (by omega), hget]; rfl
    · rw [hget]; rfl
  · obtain rfl : i = n := by omega
    rw [ite_eq_left (by omega), Array.getElem?_setIfInBounds_self_of_lt (by omega),
      ite_eq_right hlt]
    rfl

/-- One iteration of the second loop of `blockRoot` passes the paired nodes to `hashPairs`, and does
not panic. -/
theorem levelLoop_succ (lawful : Claims.EnvLawful Model.rootEnv) (hp : HashPairs)
    {todo level n : Nat} {nodes : Array Root} (hlevel : level ≤ 64) (hn : n ≤ 64)
    (hsize : nodes.size = 64) :
    Reader.levelLoop hp (todo + 1) level n nodes =
      (hp (paired nodes n (zeroRoot Model.hash Root.zero level)) ((n + 1) / 2)).bind
        (Reader.levelLoop hp todo (level + 1) ((n + 1) / 2)) := by
  rw [Reader.levelLoop, paired]
  by_cases hodd : n % 2 = 1
  · simp only [hodd, ↓reduceIte, zeroRoots_getElem? lawful hlevel, Option.bind_eq_bind,
      Option.bind_some, hsize, Array.size_setIfInBounds]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · simp only [hodd, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, hsize]
    rw [show n / 2 = (n + 1) / 2 by omega, ite_eq_right (by omega)]

/-- What `hashPairs` leaves in the buffer are the nodes of the level above. -/
theorem hashPairs_level {hp : HashPairs} (hhp : Claims.HashPairsCorrect hp) {n level : Nat}
    {nodes : Array Root} (hn : n ≤ 64) (hsize : nodes.size = 64) :
    ∃ out, hp (paired nodes n (zeroRoot Model.hash Root.zero level)) ((n + 1) / 2) = some out ∧
      out.size = 64 ∧
      paddedList (zeroRoot Model.hash Root.zero (level + 1)) (out.toList.take ((n + 1) / 2)) =
        levelFold Model.hash
          (paddedList (zeroRoot Model.hash Root.zero level) (nodes.toList.take n)) := by
  obtain ⟨out, heq, hout, hpairs, -⟩ :=
    hhp (paired nodes n (zeroRoot Model.hash Root.zero level)) ((n + 1) / 2)
      (by rw [paired_size]; omega)
  refine ⟨out, heq, by rw [hout, paired_size, hsize], funext fun i => ?_⟩
  by_cases hi : i < (n + 1) / 2
  · rw [paddedList, List.getElem?_take, ite_eq_left hi, Array.getElem?_toList, hpairs i hi,
      paired_getD _ (by omega) (by omega) (by omega),
      paired_getD _ (by omega) (by omega) (by omega)]
    rfl
  · have hpast : ∀ j, n ≤ j →
        paddedList (zeroRoot Model.hash Root.zero level) (nodes.toList.take n) j =
          zeroRoot Model.hash Root.zero level := by
      intro j hj
      rw [paddedList, List.getElem?_take, ite_eq_right (by omega), Option.getD_none]
    rw [levelFold, hpast _ (by omega), hpast _ (by omega), paddedList, List.getElem?_take,
      ite_eq_right hi, Option.getD_none, zeroRoot_succ]

/-- The second loop of `blockRoot` leaves the root of the tree over the nodes of a level, padded
with zeroed subtrees, in `nodes[0]`. -/
theorem levelLoop_eq (lawful : Claims.EnvLawful Model.rootEnv) {hp : HashPairs}
    (hhp : Claims.HashPairsCorrect hp) (todo : Nat) {level n : Nat} {nodes : Array Root}
    (hlevel : level + todo ≤ 64) (hpos : 0 < n) (hn : n ≤ 64) (hsize : nodes.size = 64) :
    ∃ out, Reader.levelLoop hp todo level n nodes = some out ∧
      out[0]? = some (subtreeRoot Model.hash todo
        (paddedList (zeroRoot Model.hash Root.zero level) (nodes.toList.take n))) := by
  induction todo generalizing level n nodes with
  | zero =>
    refine ⟨nodes, rfl, ?_⟩
    rw [subtreeRoot_zero, paddedList, List.getElem?_take, ite_eq_left hpos, Array.getElem?_toList,
      Array.getElem?_eq_getElem (by omega), Option.getD_some]
  | succ todo ih =>
    obtain ⟨next, heq, hnext, hlevels⟩ := hashPairs_level (level := level) hhp hn hsize
    obtain ⟨out, hloop, hroot⟩ :=
      ih (level := level + 1) (n := (n + 1) / 2) (by omega) (by omega) (by omega) hnext
    refine ⟨out, ?_, ?_⟩
    · rw [levelLoop_succ lawful hp (by omega) hn hsize, heq, Option.bind_some, hloop]
    · rw [hroot, hlevels, ← subtreeRoot_succ]

/-- `blockRoot(n, depth)` returns the root of the tree of the given depth over the next `n` chunks,
for 1 to 64 chunks, and does not panic. -/
theorem blockRoot_eq (lawful : Claims.EnvLawful Model.rootEnv) {hp : HashPairs}
    (hhp : Claims.HashPairsCorrect hp) {r : Reader} {b : List UInt8} (h : Holds r b)
    {n depth : Nat} (hpos : 0 < n) (hn : n ≤ 64) (hdepth : depth ≤ 64) :
    ∃ r', r.blockRoot hp n depth =
        some (r', subtreeRoot Model.hash depth (padded Root.zero (chunks n b).toArray)) ∧
      Holds r' (b.drop (40 * n)) := by
  obtain ⟨r', hread, hr'⟩ := readLoop_eq n h [] (64 - n)
  rw [Nat.sub_add_cancel hn, List.nil_append, List.nil_append, List.toArray_replicate] at hread
  have hbuffer : (chunks n b ++ List.replicate (64 - n) Root.zero).toArray.size = 64 := by
    simp only [List.size_toArray, List.length_append, chunks_length, List.length_replicate]
    omega
  obtain ⟨out, hloop, hroot⟩ :=
    levelLoop_eq lawful hhp depth (level := 0) (by omega) hpos hn hbuffer
  refine ⟨r', ?_, hr'⟩
  rw [Reader.blockRoot, show 2 ^ Model.blockDepth = 64 from rfl]
  simp only [Option.bind_eq_bind, Option.bind_some, show Reader.readLoop n 0 r _ = _ from hread,
    hloop, hroot]
  rw [List.take_left' (chunks_length n b), zeroRoot_zero, paddedList_eq_padded]

end FvSsz2.Proofs.Reader
