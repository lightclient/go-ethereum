import FvSsz2.Proofs.Sequences.Append
import FvSsz2.Proofs.Sequences.Basics

/-!
# `Sequences.Elements`: the elements of a list or vector in the specification

The specification Merkleizes `pack(value)` for basic elements, and the roots of the elements for
composite ones. `elementChunks` is either of them. `elementChunks_eq` says that these are the
chunks that a sequence packs (`seqChunks`), if its elements represent the values.
-/

namespace FvSsz2.Proofs.Sequences

open Spec (BasicType SszType SszValue Bytes uintBytes padRight)
open Model (Value Kind kindComposite)
open Claims (Represents RepresentAll appendError)

/-! ## Kinds -/

/-- The root of a composite value fills a chunk. -/
theorem size_kindComposite : kindComposite.size = 40 := by
  decide

/-- A type is a basic one, or its values are composite. -/
theorem basic_or_composite (elem : SszType) :
    (∃ b, elem = .basic b) ∨
      ((∀ b, elem = .basic b → False) ∧ kindOf elem = kindComposite) := by
  cases elem with
  | basic b => exact .inl ⟨b, rfl⟩
  | _ => exact .inr ⟨fun _ hb => SszType.noConfusion hb, rfl⟩

/-- The kind of every type is one that the package knows. -/
theorem size_kindOf_ne_zero (elem : SszType) : (kindOf elem).size ≠ 0 := by
  rcases basic_or_composite elem with ⟨b, rfl⟩ | ⟨_, hkind⟩
  · cases b <;> decide
  · rw [hkind, size_kindComposite]
    decide

/-- The value of a type has no error, because its kind is not zero. -/
theorem Err_of_represents {v : Value} {t : SszType} {x : SszValue} (h : Represents v t x) :
    v.Err = none := by
  have hne : kindOf t ≠ 0 := by
    intro h0
    apply size_kindOf_ne_zero t
    rw [h0]
    decide
  rw [Value.Err, h.1, ite_eq_left hne]

/-- There is one value of the package for every element. -/
theorem length_of_representAll {vs : List Value} {elem : SszType} {xs : List SszValue}
    (h : RepresentAll vs elem xs) : vs.length = xs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [List.length_cons, List.length_cons, ih]

/-- The only error that values of the element type can lead to is that there are too many. -/
theorem appendError_representAll {vs : List Value} {elem : SszType} {xs : List SszValue}
    (h : RepresentAll vs elem xs) (vector : Bool) (max count : Nat) (hcount : count ≤ max) :
    appendError (kindOf elem) vector max vs count =
      if max < count + xs.length then some (if vector then .length else .limit) else none := by
  induction h generalizing count with
  | nil => rw [appendError, ite_eq_right (by simpa using hcount)]
  | @cons v elem x vs xs hv _ ih =>
    simp only [appendError, Err_of_represents hv, hv.1, ne_eq, not_true_eq_false, ite_false,
      List.length_cons]
    by_cases hmax : count = max
    · rw [ite_eq_left hmax, ite_eq_left (show max < count + (xs.length + 1) by omega)]
    · rw [ite_eq_right hmax, ih (count + 1) (by omega), Nat.add_assoc, Nat.add_comm 1]

/-! ## Chunks of elements -/

/-- The chunks that the specification Merkleizes for the elements of a list or vector: `pack(value)`
for basic elements, and `[hash_tree_root(element) for element in value]` for composite ones. -/
def elementChunks : SszType → List SszValue → Option (List Bytes)
  | .basic b, xs => (Spec.basicValues b xs).map (Spec.pack b.size)
  | elem, xs => Spec.elementRoots elem xs

/-- The values of basic elements hold the serialized elements. -/
theorem basicValues_eq {vs : List Value} {b : BasicType} {xs : List SszValue}
    (h : RepresentAll vs (.basic b) xs) :
    ∃ ns, Spec.basicValues b xs = some ns ∧
      vs.map (elemBytes b.size) = ns.map (uintBytes b.size) := by
  generalize ht : SszType.basic b = elem at h
  induction h with
  | nil => exact ⟨[], rfl, rfl⟩
  | @cons v elem x vs xs hv _ ih =>
    subst ht
    obtain ⟨ns, hns, hbytes⟩ := ih rfl
    have hroot := hv.2
    rw [hashTreeRoot_basic, Option.map_eq_some_iff] at hroot
    obtain ⟨n, hn, hn'⟩ := hroot
    have hv' : elemBytes b.size v = uintBytes b.size n := by
      have := take_padRight 40 (uintBytes b.size n)
      rwa [length_uintBytes, hn'] at this
    refine ⟨n :: ns, ?_, by rw [List.map_cons, List.map_cons, hv', hbytes]⟩
    rw [Spec.basicValues] at hns ⊢
    simp [List.mapM_cons, hn, hns]

/-- The values of elements hold the roots of the elements. -/
theorem elementRoots_eq {vs : List Value} {elem : SszType} {xs : List SszValue}
    (legal : elem.legal = true) (h : RepresentAll vs elem xs) :
    Spec.elementRoots elem xs = some (vs.map fun v => v.root.toList) := by
  induction h with
  | nil => rw [Spec.elementRoots, List.map_nil]
  | cons hv _ ih =>
    have hroot := hv.2
    rw [Spec.hashTreeRoot, ite_eq_left legal] at hroot
    rw [Spec.elementRoots, hroot, Option.bind_some, ih legal, Option.map_some, List.map_cons]

/-- The roots of composite elements are the chunks of a sequence. -/
theorem seqChunks_composite (vs : List Value) :
    seqChunks kindComposite vs = vs.map fun v => v.root.toList := by
  have hbytes : elemBytes 40 = fun v => v.root.toList := by
    funext v
    exact List.take_of_length_le (by simp)
  rw [seqChunks, size_kindComposite, hbytes]
  apply packBytes_one
  intro b hb
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
  exact v.root.length_toList

/-- The chunks that the specification Merkleizes are the chunks that a sequence packs. -/
theorem elementChunks_eq {vs : List Value} {elem : SszType} {xs : List SszValue}
    (legal : elem.legal = true) (h : RepresentAll vs elem xs) :
    elementChunks elem xs = some (seqChunks (kindOf elem) vs) := by
  rcases basic_or_composite elem with ⟨b, rfl⟩ | ⟨hne, hkind⟩
  · obtain ⟨ns, hns, hbytes⟩ := basicValues_eq h
    rw [elementChunks, hns, Option.map_some, pack_eq_packBytes, seqChunks, size_kindOf_basic,
      hbytes]
  · rw [elementChunks.eq_2 _ _ hne, elementRoots_eq legal h, hkind, seqChunks_composite]

/-! ## Roots of vectors and lists -/

/-- `hash_tree_root` of a vector is `merkleize` of the chunks of its elements. -/
theorem hashTreeRoot_vector (elem : SszType) (length : Nat) (xs : List SszValue)
    (legal : elem.legal = true) (hlength : length ≠ 0) (hlen : xs.length = length) :
    Spec.hashTreeRoot (.vector elem length) (.sequence xs) =
      (elementChunks elem xs).bind fun chunks => Spec.merkleize chunks := by
  have hlegal : (SszType.vector elem length).legal = true := by
    simp [SszType.legal, legal, hlength]
  have hlen' : ¬ xs.length ≠ length := not_not_intro hlen
  rw [Spec.hashTreeRoot, ite_eq_left hlegal]
  rcases basic_or_composite elem with ⟨b, rfl⟩ | ⟨hne, _⟩
  · rw [Spec.merkleRoot, ite_eq_right hlen', elementChunks, Option.bind_map]
    rfl
  · rw [Spec.merkleRoot, ite_eq_right hlen', elementChunks.eq_2 _ _ hne]
    exact hne

/-- `hash_tree_root` of a list is `merkleize` of the chunks of its elements, for the chunks that the
limit allows, with the number of elements mixed in. -/
theorem hashTreeRoot_list (elem : SszType) (limit : Nat) (xs : List SszValue)
    (legal : elem.legal = true) (hlimit : ¬ limit < xs.length) :
    Spec.hashTreeRoot (.list elem limit) (.sequence xs) =
      (elementChunks elem xs).bind fun chunks =>
        (Spec.merkleize chunks (some (limit.ceilDiv (40 / (kindOf elem).size)))).map
          fun root => Spec.mixInLength root xs.length := by
  have hlegal : (SszType.list elem limit).legal = true := by simp [SszType.legal, legal]
  rw [Spec.hashTreeRoot, ite_eq_left hlegal]
  rcases basic_or_composite elem with ⟨b, rfl⟩ | ⟨hne, hkind⟩
  · rw [Spec.merkleRoot, ite_eq_right hlimit, elementChunks, Option.bind_map, size_kindOf_basic]
    rfl
  · rw [Spec.merkleRoot, ite_eq_right hlimit, elementChunks.eq_2 _ _ hne, hkind, size_kindComposite,
      ceilDiv_one]
    exact hne

/-- `hash_tree_root` of a progressive list is `merkleize_progressive` of the chunks of its elements,
with the number of elements mixed in. -/
theorem hashTreeRoot_progressiveList (elem : SszType) (xs : List SszValue)
    (legal : elem.legal = true) :
    Spec.hashTreeRoot (.progressiveList elem) (.sequence xs) =
      (elementChunks elem xs).map fun chunks =>
        Spec.mixInLength (Spec.merkleizeProgressive chunks) xs.length := by
  have hlegal : (SszType.progressiveList elem).legal = true := by simp [SszType.legal, legal]
  rw [Spec.hashTreeRoot, ite_eq_left hlegal]
  rcases basic_or_composite elem with ⟨b, rfl⟩ | ⟨hne, _⟩
  · rw [Spec.merkleRoot, elementChunks, Option.map_map]
    rfl
  · rw [Spec.merkleRoot, elementChunks.eq_2 _ _ hne]
    exact hne

end FvSsz2.Proofs.Sequences
