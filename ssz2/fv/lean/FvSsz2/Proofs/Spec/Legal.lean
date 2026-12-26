import FvSsz2.Spec.Ssz

/-!
`SszType.legal` as the list of rules that it decides, for every type, not only for the small types of
the enumeration. The rules that the texts have in addition are named at the end.
-/

open FvSsz2.Spec

namespace FvSsz2.Proofs.SpecLegal

theorem typesLegal_iff (ts : List SszType) : typesLegal ts = true ↔ ∀ t ∈ ts, t.legal = true := by
  induction ts with
  | nil => simp [typesLegal]
  | cons t ts ih => simp [typesLegal, ih]

theorem pairsLegal_iff (os : List (Nat × SszType)) :
    pairsLegal os = true ↔ ∀ o ∈ os, o.2.legal = true := by
  induction os with
  | nil => simp [pairsLegal]
  | cons o os ih => simp [pairsLegal, ih]

theorem optionsLegal_rest (os : List (Option SszType)) :
    optionsLegal os true = true ↔ ∀ o ∈ os, ∃ t, o = some t ∧ t.legal = true := by
  induction os with
  | nil => simp [optionsLegal]
  | cons o os ih => cases o <;> simp [optionsLegal, ih]

/-- "Empty vector types (`Vector[type, 0]`, `BitVector[0]`) are illegal." Nothing else is asked of
vectors, lists and bitfields than legal elements: limits of zero are legal. -/
theorem sequences (t : SszType) (n : Nat) :
    ((SszType.vector t n).legal = true ↔ n ≠ 0 ∧ t.legal = true) ∧
    ((SszType.list t n).legal = t.legal) ∧ ((SszType.progressiveList t).legal = t.legal) ∧
    ((SszType.bitvector n).legal = true ↔ n ≠ 0) ∧ (SszType.bitlist n).legal = true ∧
    SszType.progressiveBitlist.legal = true ∧ ∀ b, (SszType.basic b).legal = true := by
  simp [SszType.legal]

/-- "Containers with no fields are illegal." -/
theorem container (fs : List SszType) :
    (SszType.container fs).legal = true ↔ fs ≠ [] ∧ ∀ t ∈ fs, t.legal = true := by
  simp [SszType.legal, typesLegal_iff]

/-- `ProgressiveContainer`: "with no fields", "of more than `8 * BYTES_PER_CHUNK` entries", "ending in
`0`", "with a different count of `1` than fields" are illegal. -/
theorem progressiveContainer (a : List Bool) (fs : List SszType) :
    (SszType.progressiveContainer a fs).legal = true ↔
      fs ≠ [] ∧ a.length ≤ 8 * 40 ∧ a.getLast? ≠ some false ∧ a.count true = fs.length ∧
        ∀ t ∈ fs, t.legal = true := by
  simp only [SszType.legal, activeFieldsLegal, typesLegal_iff, bytesPerChunk, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, ne_eq, List.length_eq_zero_iff, and_assoc]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, of_decide_eq_true h2, by simp [h3], h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, decide_eq_true h2, ?_, h4, h5⟩
    cases h : a.getLast? with
    | none =>
      rw [List.getLast?_eq_none_iff] at h
      subst h
      exact absurd (List.length_eq_zero_iff.mp (by simpa using h4.symm)) h1
    | some b => cases b <;> simp_all

/-- `Union`: "Must have at least 1 type option", `None` "is only legal as the first option (i.e. with
index zero)", "Must have at least 2 type options if the first is `None`", and at most 128 options. -/
theorem union (os : List (Option SszType)) :
    (SszType.union os).legal = true ↔
      1 ≤ os.length ∧ os.length ≤ 128 ∧ (∀ i, os[i]? = some none → i = 0) ∧
        (os[0]? = some none → 2 ≤ os.length) ∧ ∀ t, some t ∈ os → t.legal = true := by
  simp only [SszType.legal, Bool.and_eq_true, decide_eq_true_eq, ne_eq, and_assoc]
  cases os with
  | nil => simp
  | cons o os =>
    have rest : (∀ i, (o :: os)[i]? = some none → i = 0) ↔ none ∉ os := by
      constructor
      · intro h m
        obtain ⟨i, hi⟩ := List.getElem?_of_mem m
        exact absurd (h (i + 1) (by simpa using hi)) (by omega)
      · intro h i hi
        cases i with
        | zero => rfl
        | succ i => exact absurd (List.mem_of_getElem? (by simpa using hi)) h
    have all : optionsLegal os true = true ↔ none ∉ os ∧ ∀ t, some t ∈ os → t.legal = true := by
      rw [optionsLegal_rest]
      constructor
      · intro h
        refine ⟨fun m => ?_, fun t m => ?_⟩
        · obtain ⟨t, ht, _⟩ := h _ m; cases ht
        · obtain ⟨t', ht, hl⟩ := h _ m; cases ht; exact hl
      · rintro ⟨h1, h2⟩ o' m
        cases o' with
        | none => exact absurd m h1
        | some t => exact ⟨t, rfl, h2 t m⟩
    rw [rest]
    cases o with
    | none =>
      simp only [optionsLegal, Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, all]
      simp
      grind
    | some t =>
      simp only [optionsLegal, Bool.and_eq_true, all]
      simp
      grind

/-- `CompatibleUnion`: "without any type options", "with a selector outside `uint8(1)` through
`uint8(127)`" are illegal, and `{selector: type}` has every selector once. -/
theorem compatibleUnion (os : List (Nat × SszType)) :
    (SszType.compatibleUnion os).legal = true ↔
      os ≠ [] ∧ (∀ o ∈ os, 1 ≤ o.1 ∧ o.1 ≤ 127) ∧ (os.map Prod.fst).Nodup ∧
        ∀ o ∈ os, o.2.legal = true := by
  simp [SszType.legal, selectorsLegal, pairsLegal_iff, and_assoc]

/-! The rules of the texts that these statements do not have: "a type option that has incompatible
Merkleization with another type option", and the bound of 256 `active_fields` of
simple-serialize.md. The bound of 128 options is not a rule of a list of illegal types. -/

/-- `chunk_count(type)` of EIP-8526, by unfolding. -/
example (size n : Nat) : chunkCountBasic size n = (n + 40 / size - 1) / (40 / size) := rfl
example (n : Nat) : chunkCountBits n = (n + 8 * 40 - 1) / (8 * 40) := rfl


end FvSsz2.Proofs.SpecLegal
