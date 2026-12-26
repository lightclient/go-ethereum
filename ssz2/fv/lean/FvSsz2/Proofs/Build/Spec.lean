import FvSsz2.Proofs.Bridge

/-!
# `Proofs.Build.Spec`: what a root of the specification tells about a type and a value

`Spec.merkleRoot` gives a root to a value of a type only. The lemmas of this module read that
back: a vector that has a root has the length of its type, and its elements have roots. They also
carry `SszType.legal`, `Claims.maxParam` and `Claims.maxLength` from a type or a value to its
parts.
-/

namespace FvSsz2.Proofs

open Spec (SszType SszValue BasicType merkleRoot elementRoots fieldRoots basicValue basicValues)
open Claims (maxParam maxParamTypes maxParamOptions maxParamPairs maxLength maxLengthValues)

/-- `hash_tree_root` gives the root of `merkleRoot`, and for a legal type only. -/
theorem hashTreeRoot_eq_some {t : SszType} {x : SszValue} {root : Spec.Bytes} :
    Spec.hashTreeRoot t x = some root ↔ t.legal = true ∧ merkleRoot t x = some root := by
  unfold Spec.hashTreeRoot
  split <;> simp [*]

/-! ## Basic values -/

/-- An unsigned integer that has a root is in the range of its type. -/
theorem lt_of_merkleRoot_uint {b : BasicType} {n : Nat} {root : Spec.Bytes}
    (h : merkleRoot (.basic b) (.uint n) = some root) : n < 256 ^ b.size := by
  rw [merkleRoot] at h
  obtain ⟨m, value, _⟩ := Option.bind_eq_some_iff.mp h
  cases b <;> simp [basicValue] at value <;> exact value.1

/-- A basic object has a root. -/
theorem merkleRoot_of_basicValue {b : BasicType} {x : SszValue} {n : Nat}
    (h : basicValue b x = some n) : ∃ r, merkleRoot (.basic b) x = some r := by
  rw [merkleRoot, h, Option.bind_some, merkleize_none]
  exact ⟨_, rfl⟩

/-- Basic objects have roots. -/
theorem roots_of_basicValues {b : BasicType} {xs : List SszValue} {ns : List Nat}
    (h : basicValues b xs = some ns) : ∀ x ∈ xs, ∃ r, merkleRoot (.basic b) x = some r := by
  induction xs generalizing ns with
  | nil => simp
  | cons x xs ih =>
    simp only [basicValues, List.mapM_cons, Option.bind_eq_bind, Option.pure_def,
      Option.bind_eq_some_iff] at h
    obtain ⟨n, value, ms, values, _⟩ := h
    intro y mem
    cases mem with
    | head => exact merkleRoot_of_basicValue value
    | tail _ mem => exact ih values y mem

/-- Elements whose roots are listed have roots. -/
theorem roots_of_elementRoots {elem : SszType} {xs : List SszValue} {roots : List Spec.Bytes}
    (h : elementRoots elem xs = some roots) : ∀ x ∈ xs, ∃ r, merkleRoot elem x = some r := by
  induction xs generalizing roots with
  | nil => simp
  | cons x xs ih =>
    rw [elementRoots] at h
    obtain ⟨r, root, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rs, rootsRest, _⟩ := Option.map_eq_some_iff.mp rest
    intro y mem
    cases mem with
    | head => exact ⟨r, root⟩
    | tail _ mem => exact ih rootsRest y mem

/-! ## Vectors and lists -/

/-- A vector that has a root has the length of its type, and its elements have roots. -/
theorem merkleRoot_vector {elem : SszType} {length : Nat} {xs : List SszValue} {root : Spec.Bytes}
    (h : merkleRoot (.vector elem length) (.sequence xs) = some root) :
    xs.length = length ∧ ∀ x ∈ xs, ∃ r, merkleRoot elem x = some r := by
  by_cases basic : ∃ b, elem = .basic b
  · obtain ⟨b, rfl⟩ := basic
    rw [merkleRoot] at h
    split at h
    · cases h
    · obtain ⟨ns, values, _⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨by omega, roots_of_basicValues values⟩
  · rw [merkleRoot.eq_3 _ _ _ (fun b eq => basic ⟨b, eq⟩)] at h
    split at h
    · cases h
    · obtain ⟨roots, values, _⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨by omega, roots_of_elementRoots values⟩

/-- A list that has a root is within the limit of its type, and its elements have roots. -/
theorem merkleRoot_list {elem : SszType} {limit : Nat} {xs : List SszValue} {root : Spec.Bytes}
    (h : merkleRoot (.list elem limit) (.sequence xs) = some root) :
    ¬ limit < xs.length ∧ ∀ x ∈ xs, ∃ r, merkleRoot elem x = some r := by
  by_cases basic : ∃ b, elem = .basic b
  · obtain ⟨b, rfl⟩ := basic
    rw [merkleRoot] at h
    split at h
    · cases h
    · obtain ⟨ns, values, _⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨by omega, roots_of_basicValues values⟩
  · rw [merkleRoot.eq_5 _ _ _ (fun b eq => basic ⟨b, eq⟩)] at h
    split at h
    · cases h
    · obtain ⟨roots, values, _⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨by omega, roots_of_elementRoots values⟩

/-- The elements of a progressive list that has a root have roots. -/
theorem merkleRoot_progressiveList {elem : SszType} {xs : List SszValue} {root : Spec.Bytes}
    (h : merkleRoot (.progressiveList elem) (.sequence xs) = some root) :
    ∀ x ∈ xs, ∃ r, merkleRoot elem x = some r := by
  by_cases basic : ∃ b, elem = .basic b
  · obtain ⟨b, rfl⟩ := basic
    rw [merkleRoot] at h
    obtain ⟨ns, values, _⟩ := Option.map_eq_some_iff.mp h
    exact roots_of_basicValues values
  · rw [merkleRoot.eq_7 _ _ (fun b eq => basic ⟨b, eq⟩)] at h
    obtain ⟨roots, values, _⟩ := Option.map_eq_some_iff.mp h
    exact roots_of_elementRoots values

/-! ## The parts of a value and of a type -/

/-- A value of a list is no longer, at any depth, than the list says. -/
theorem maxLength_le_of_mem {xs : List SszValue} {x : SszValue} (mem : x ∈ xs) :
    maxLength x ≤ maxLengthValues xs := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    rw [maxLengthValues]
    cases mem with
    | head => omega
    | tail _ mem => have := ih mem; omega

/-- A type option of a legal union is legal. -/
theorem legal_of_option {options : List (Option SszType)} {rest : Bool} {i : Nat} {t : SszType}
    (legal : Spec.optionsLegal options rest = true) (at_ : options[i]? = some (some t)) :
    t.legal = true := by
  induction options generalizing rest i with
  | nil => simp at at_
  | cons o os ih =>
    cases o with
    | none =>
      simp only [Spec.optionsLegal, Bool.and_eq_true] at legal
      cases i with
      | zero => simp at at_
      | succ i => exact ih legal.2 (by simpa using at_)
    | some u =>
      simp only [Spec.optionsLegal, Bool.and_eq_true] at legal
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at at_
        exact at_ ▸ legal.1
      | succ i => exact ih legal.2 (by simpa using at_)

/-- A type option of a union has no larger parameter than the union. -/
theorem maxParam_le_of_option {options : List (Option SszType)} {i : Nat} {t : SszType}
    (at_ : options[i]? = some (some t)) : maxParam t ≤ maxParamOptions options := by
  induction options generalizing i with
  | nil => simp at at_
  | cons o os ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at at_
      subst at_
      rw [maxParamOptions]
      omega
    | succ i =>
      have := ih (i := i) (by simpa using at_)
      cases o <;> rw [maxParamOptions] <;> omega

/-- A type option that `lookup` finds for a selector is in the list, with that selector. -/
theorem mem_of_lookup {options : List (Nat × SszType)} {selector : Nat} {t : SszType}
    (found : options.lookup selector = some t) : (selector, t) ∈ options := by
  induction options with
  | nil => simp at found
  | cons o os ih =>
    obtain ⟨s, u⟩ := o
    rw [List.lookup_cons] at found
    split at found
    · rename_i eq
      cases found
      rw [eq_of_beq eq]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih found)

/-- A type option of a legal compatible union is legal. -/
theorem legal_of_pair {options : List (Nat × SszType)} {selector : Nat} {t : SszType}
    (legal : Spec.pairsLegal options = true) (mem : (selector, t) ∈ options) : t.legal = true := by
  induction options with
  | nil => cases mem
  | cons o os ih =>
    obtain ⟨s, u⟩ := o
    simp only [Spec.pairsLegal, Bool.and_eq_true] at legal
    cases mem with
    | head => exact legal.1
    | tail _ mem => exact ih legal.2 mem

/-- A type option of a compatible union has no larger parameter than the union. -/
theorem maxParam_le_of_pair {options : List (Nat × SszType)} {selector : Nat} {t : SszType}
    (mem : (selector, t) ∈ options) : maxParam t ≤ maxParamPairs options := by
  induction options with
  | nil => cases mem
  | cons o os ih =>
    obtain ⟨s, u⟩ := o
    rw [maxParamPairs]
    cases mem with
    | head => omega
    | tail _ mem => have := ih mem; omega

/-! ## Legal parameters -/

/-- What `activeFieldsLegal` says, as propositions. -/
theorem activeFieldsLegal_iff {activeFields : List Bool} {fieldCount : Nat} :
    Spec.activeFieldsLegal activeFields fieldCount = true ↔
      fieldCount ≠ 0 ∧ activeFields.length ≤ 320 ∧ activeFields.getLast? = some true ∧
        activeFields.count true = fieldCount := by
  simp only [Spec.activeFieldsLegal, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc]
  exact Iff.rfl

/-- What `selectorsLegal` says, as propositions. -/
theorem selectorsLegal_iff {selectors : List Nat} :
    Spec.selectorsLegal selectors = true ↔
      selectors.length ≠ 0 ∧ (∀ s ∈ selectors, 1 ≤ s ∧ s ≤ 127) ∧ selectors.Nodup := by
  simp [Spec.selectorsLegal, and_assoc]

end FvSsz2.Proofs
