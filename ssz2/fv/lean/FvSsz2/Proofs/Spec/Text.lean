import FvSsz2.Spec.Ssz
import EthLib.Serialization.Proofs.Ssz.Flat.Fold

/-!
Sentences of the texts as literal definitions, and proofs that the specification equals them for
every input, not only for the inputs of the differential run.
-/

open FvSsz2.Spec EthLib.Serialization.Ssz

namespace FvSsz2.Proofs.SpecText

/-! ## `next_pow_of_two` and `merkleize` -/

/-- "get the next power of 2 of `i`, if not already a power of 2, with 0 mapping to 1": the first
of 1, 2, 4, ... that is at least `i`. -/
def nextPowOfTwo (i : Nat) : Nat := go i 1
where
  go : Nat → Nat → Nat
    | 0, p => p
    | fuel + 1, p => if i ≤ p then p else go fuel (2 * p)

theorem nextPowOfTwo_eq (n : Nat) : nextPowOfTwo n = 2 ^ depthFor n := by
  have le : depthFor n ≤ n := depthFor_le_of_le_two_pow (Nat.le_of_lt Nat.lt_two_pow_self)
  suffices ∀ fuel k, k ≤ depthFor n → depthFor n ≤ k + fuel →
      nextPowOfTwo.go n fuel (2 ^ k) = 2 ^ depthFor n by
    simpa [nextPowOfTwo] using this n 0 (Nat.zero_le _) (by omega)
  intro fuel
  induction fuel with
  | zero => intro k h1 h2; rw [nextPowOfTwo.go]; congr 1; omega
  | succ fuel ih =>
    intro k h1 h2
    rw [nextPowOfTwo.go]
    split
    · next h => congr 1; have := depthFor_le_of_le_two_pow h; omega
    · next h =>
      rw [show 2 * 2 ^ k = 2 ^ (k + 1) by rw [Nat.pow_succ]; omega]
      refine ih (k + 1) ?_ (by omega)
      rcases Nat.lt_or_ge k (depthFor n) with h' | h'
      · exact h'
      · exact absurd (Nat.le_trans (le_two_pow_depthFor n) (Nat.pow_le_pow_right (by omega) h')) h

example : [0, 1, 2, 3, 4, 6, 9].map nextPowOfTwo = [1, 1, 2, 4, 4, 8, 16] := by decide

/-- One level up: "each parent node as `hash(left, right)` of its two child nodes". -/
def parents : List Bytes → List Bytes
  | left :: right :: rest => hash left right :: parents rest
  | _ => []

/-- "If `1` chunk: the root is the chunk itself. If `> 1` chunks: merkleize as binary tree." -/
def binaryTree : (levels : Nat) → List Bytes → Option Bytes
  | _, [chunk] => some chunk
  | 0, _ => none
  | levels + 1, chunks => binaryTree levels (parents chunks)

/-- `merkleize(chunks, limit=None)`, with the padding written out. -/
def merkleizeText (chunks : List Bytes) (limit : Option Nat) : Option Bytes :=
  match limit with
  | none => go (nextPowOfTwo chunks.length)
  | some limit => if limit < chunks.length then none else go (nextPowOfTwo limit)
where
  go (width : Nat) : Option Bytes :=
    binaryTree width (chunks ++ List.replicate (width - chunks.length) zeroChunk)

theorem parents_eq (fill : Bytes) : ∀ level : List Bytes, level.length % 2 = 0 →
    parents level = pairLevel hash fill level
  | [], _ => rfl
  | [_], h => by simp at h
  | l :: r :: rest, h => by
    rw [parents, pairLevel, parents_eq fill rest (by simp only [List.length_cons] at h; omega)]

theorem binaryTree_eq : ∀ (d levels : Nat) (fill : Bytes) (level : List Bytes),
    level.length = 2 ^ d → d ≤ levels →
    binaryTree levels level = some (subtreeRoot hash d (paddedList fill level)) := by
  intro d
  induction d with
  | zero =>
    intro levels fill level h _
    match level, h with
    | [c], _ => cases levels <;> rfl
  | succ d ih =>
    intro levels fill level h hl
    have two : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
    have pos : 0 < 2 ^ d := Nat.two_pow_pos d
    match levels, level, h with
    | levels + 1, l :: r :: rest, h =>
      rw [binaryTree, parents_eq fill _ (by omega), subtreeRoot_succ, ← paddedList_pairLevel]
      · exact ih levels _ _ (by rw [pairLevel_length]; omega) (by omega)
      · simp
    | _, [_], h => simp at h; omega
    | _, [], h => simp at h; omega
    | 0, _, _ => omega

theorem padded_eq (chunks : List Bytes) (n : Nat) :
    paddedList zeroChunk (chunks ++ List.replicate n zeroChunk) = padded zeroChunk chunks.toArray := by
  funext i
  simp only [paddedList, padded, List.getElem?_append, List.getElem?_toArray, List.getElem?_replicate]
  split
  · rfl
  · next h => rw [List.getElem?_eq_none (by omega)]; split <;> rfl

/-- `Spec.merkleize` is `merkleize` as the text says it, for all chunks and limits. -/
theorem merkleize_eq_text (chunks : List Bytes) (limit : Option Nat) :
    merkleize chunks limit = merkleizeText chunks limit := by
  have go : ∀ cap, chunks.length ≤ cap → merkleizeText.go chunks (nextPowOfTwo cap)
      = some (subtreeRoot hash (depthFor cap) (padded zeroChunk chunks.toArray)) := by
    intro cap h
    have := le_two_pow_depthFor cap
    rw [merkleizeText.go, nextPowOfTwo_eq, binaryTree_eq (depthFor cap) _ zeroChunk, padded_eq]
    · simp only [List.length_append, List.length_replicate]; omega
    · exact Nat.le_of_lt Nat.lt_two_pow_self
  cases limit with
  | none => simp [merkleize, merkleizeText, go]
  | some limit =>
    simp only [merkleize, merkleizeText, Option.getD_some]
    split
    · rfl
    · rw [go limit (by omega)]

/-! ## `merkleize_progressive` -/

/-- `merkleize_progressive(chunks, num_leaves=1)` of EIP-7916, sentence by sentence. -/
def progressiveText (chunks : List Bytes) (numLeaves : Nat) (pos : 0 < numLeaves) : Option Bytes :=
  if _h : chunks.length = 0 then some zeroChunk
  else do
    let a ← merkleizeText (chunks.take numLeaves) (some numLeaves)
    let b ← progressiveText (chunks.drop numLeaves) (numLeaves * 4) (by omega)
    return hash a b
termination_by chunks.length
decreasing_by simp only [List.length_drop]; omega

theorem progressive_eq (n : Nat) : ∀ (chunks : List Bytes) (level : Nat), chunks.length = n →
    progressiveText chunks (4 ^ level) (Nat.pow_pos (by omega))
      = some (progressiveRoot hash zeroChunk chunks level) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro chunks level hn
    have pos : 0 < 4 ^ level := Nat.pow_pos (by omega)
    rw [progressiveText, progressiveRoot_unfold]
    by_cases h : chunks.length = 0
    · simp [List.length_eq_zero_iff.mp h]
    · have ne : chunks.isEmpty = false := by cases chunks <;> simp_all
      have rec_ := ih (chunks.drop (4 ^ level)).length (by simp only [List.length_drop]; omega)
        (chunks.drop (4 ^ level)) (level + 1) rfl
      simp only [Nat.pow_succ] at rec_
      have fits : ¬ 4 ^ level < (chunks.take (4 ^ level)).length := by
        simp only [List.length_take]; omega
      simp only [h, ↓reduceDIte, ne, Bool.false_eq_true, ↓reduceIte, rec_, ← merkleize_eq_text,
        merkleize, Option.getD_some, fits]
      rfl

/-- `Spec.merkleizeProgressive` is `merkleize_progressive` as EIP-7916 says it, for all chunks. -/
theorem merkleizeProgressive_eq_text (chunks : List Bytes) :
    progressiveText chunks 1 (by omega) = some (merkleizeProgressive chunks) :=
  progressive_eq _ chunks 0 rfl

/-! ## `pack`, `pack_bits` and serialization -/

/-- "no values give no group". -/
theorem groups_nil {α : Type} (k : Nat) (pos : 0 < k) : groups k ([] : List α) = [] := by
  have : (0 + k - 1) / k = 0 := Nat.div_eq_of_lt (by omega)
  simp only [groups, Nat.ceilDiv, List.length_nil, this, List.range_zero, List.map_nil]

/-- "Partition `values` into groups of ... objects; the last group can hold fewer." -/
theorem groups_cons {α : Type} (k : Nat) (pos : 0 < k) (l : List α) (ne : l ≠ []) :
    groups k l = l.take k :: groups k (l.drop k) := by
  have len : 0 < l.length := List.length_pos_iff.mpr ne
  have count : l.length.ceilDiv k = (l.drop k).length.ceilDiv k + 1 := by
    simp only [Nat.ceilDiv, List.length_drop]
    rcases Nat.lt_or_ge l.length k with h | h
    · rw [show l.length - k + k - 1 = k - 1 by omega, Nat.div_eq_of_lt (show k - 1 < k by omega)]
      rw [show l.length + k - 1 = (l.length - 1) + k by omega, Nat.add_div_right _ pos,
        Nat.div_eq_of_lt (by omega)]
    · rw [show l.length + k - 1 = (l.length - k + k - 1) + k by omega, Nat.add_div_right _ pos]
  simp only [groups, count, List.range_succ_eq_map, List.map_cons, Nat.zero_mul, List.drop_zero,
    List.map_map, List.cons.injEq, true_and]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, List.drop_drop, Nat.succ_mul, Nat.add_comm k]

/-- "`value.to_bytes(N // BITS_PER_BYTE, "little")`": the least significant byte comes first. -/
theorem uintBytes_succ (size n : Nat) :
    uintBytes (size + 1) n = UInt8.ofNat (n % 256) :: uintBytes size (n / 256) := by
  simp only [uintBytes, List.range_succ_eq_map, List.map_cons, Nat.pow_zero, Nat.div_one,
    List.map_map, List.cons.injEq, true_and]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm 256]

theorem uintBytes_length (size n : Nat) : (uintBytes size n).length = size := by simp [uintBytes]

/-- Bit `i` of the packed byte, from the least significant one, is `bits[i]`. -/
theorem testBit_bitsValue : ∀ (bits : List Bool) (i : Nat),
    (bitsValue bits).testBit i = bits.getD i false
  | [], i => by simp [bitsValue]
  | b :: bs, 0 => by cases b <;> simp [bitsValue, Nat.testBit_zero] <;> omega
  | b :: bs, i + 1 => by
    have : (b.toNat + 2 * bitsValue bs) / 2 = bitsValue bs := by cases b <;> simp <;> omega
    rw [bitsValue, Nat.testBit_succ, this, testBit_bitsValue bs i]
    rfl

/-! ## The fields of a progressive container -/

/-- "`hash_tree_root(field)` for each active position and a zeroed chunk for each inactive
position", where "the `n`-th field has the `n`-th `1`". -/
theorem placeFields_getElem? : ∀ (active : List Bool) (roots : List Bytes) (i : Nat),
    active.count true = roots.length →
    (placeFields active roots)[i]? =
      active[i]?.map fun a => if a then roots.getD ((active.take i).count true) [] else zeroChunk
  | [], roots, i, _ => by simp [placeFields]
  | false :: active, roots, 0, _ => by simp [placeFields]
  | false :: active, roots, i + 1, h => by
    simp only [placeFields, List.getElem?_cons_succ, List.take_succ_cons]
    rw [placeFields_getElem? active roots i (by simpa using h)]
    simp
  | true :: active, [], i, h => by simp at h
  | true :: active, root :: roots, 0, _ => by simp [placeFields]
  | true :: active, root :: roots, i + 1, h => by
    simp only [placeFields, List.getElem?_cons_succ, List.take_succ_cons]
    rw [placeFields_getElem? active roots i (by simpa using h)]
    simp

/-! ## Which pattern of `merkleRoot` applies -/

/-- The type is not a basic one. -/
def Composite (t : SszType) : Prop := ∀ b, t ≠ .basic b

/-- "`merkleize(pack(value))` if `value` is ... a vector of basic objects." -/
theorem vector_basic (b : BasicType) (n : Nat) (es : List SszValue) :
    merkleRoot (.vector (.basic b) n) (.sequence es) =
      if es.length ≠ n then none
      else (basicValues b es).bind fun ns => merkleize (pack b.size ns) := by
  rw [merkleRoot]

/-- "`merkleize([hash_tree_root(element) for element in value])` if `value` is a vector of composite
objects". -/
theorem vector_composite (t : SszType) (h : Composite t) (n : Nat) (es : List SszValue) :
    merkleRoot (.vector t n) (.sequence es) =
      if es.length ≠ n then none else (elementRoots t es).bind fun roots => merkleize roots := by
  rw [merkleRoot]
  exact fun b hb => h b hb

theorem list_basic (b : BasicType) (n : Nat) (es : List SszValue) :
    merkleRoot (.list (.basic b) n) (.sequence es) =
      if n < es.length then none
      else (basicValues b es).bind fun ns =>
        (merkleize (pack b.size ns) (some (chunkCountBasic b.size n))).map
          fun root => mixInLength root es.length := by
  rw [merkleRoot]

theorem list_composite (t : SszType) (h : Composite t) (n : Nat) (es : List SszValue) :
    merkleRoot (.list t n) (.sequence es) =
      if n < es.length then none
      else (elementRoots t es).bind fun roots =>
        (merkleize roots (some n)).map fun root => mixInLength root es.length := by
  rw [merkleRoot]
  exact fun b hb => h b hb

theorem progressiveList_basic (b : BasicType) (es : List SszValue) :
    merkleRoot (.progressiveList (.basic b)) (.sequence es) =
      (basicValues b es).map fun ns =>
        mixInLength (merkleizeProgressive (pack b.size ns)) es.length := by
  rw [merkleRoot]

theorem progressiveList_composite (t : SszType) (h : Composite t) (es : List SszValue) :
    merkleRoot (.progressiveList t) (.sequence es) =
      (elementRoots t es).map fun roots => mixInLength (merkleizeProgressive roots) es.length := by
  rw [merkleRoot]
  exact fun b hb => h b hb

end FvSsz2.Proofs.SpecText

