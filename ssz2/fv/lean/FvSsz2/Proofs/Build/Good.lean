import FvSsz2.Proofs.Build.Spec

/-!
# `Proofs.Build.Good`: what is shown of `build`, and its elements and fields

`Good hp t x` is the statement that the induction over values carries: both `Claims.Build` and
`Claims.BuildSound` for the type `t` and the value `x`. This module defines it, and takes it from
the elements of a sequence and the fields of a container to the lists of values that `build`
gives for them.
-/

namespace FvSsz2.Proofs

open Spec (SszType SszValue merkleRoot)
open Model (Value HashPairs composite fail)
open Claims (Represents IsRootOf RepresentAll RepresentFields maxParam maxParamTypes maxLength
  maxLengthValues)

/-! ## Errors of values -/

/-- A value that failed has its error. -/
theorem fail_Err (err : Model.Err) : (fail err).Err = some err := by
  simp [Value.Err, fail]

/-- The kind of a type is not the kind of a value without a root. -/
theorem kindOf_ne_zero (t : SszType) : kindOf t ≠ 0 := by
  unfold kindOf
  split <;> decide

/-- The value of the package for a value of a type has no error. -/
theorem err_of_represents {v : Value} {t : SszType} {x : SszValue} (h : Represents v t x) :
    v.Err = none := by
  unfold Value.Err
  rw [ite_eq_left]
  rw [h.1]
  exact kindOf_ne_zero t

/-- A composite root of the specification is the value of the package, for a composite type. -/
theorem represents_of_isRootOf {v : Value} {t : SszType} {x : SszValue} (h : IsRootOf v t x)
    (kind : kindOf t = Model.kindComposite) : Represents v t x := by
  obtain ⟨root, rfl, spec⟩ := h
  exact ⟨kind.symm, spec⟩

/-- A value that failed is not the value of the package for anything. -/
theorem not_fail_of_Err {err : Model.Err} {P : Prop} (h : (fail err).Err = none) : P := by
  rw [fail_Err] at h
  cases h

/-- `UInt64.ofNat` of a number that is not zero and fits `uint64` is not zero. -/
theorem ofNat_ne_zero {n : Nat} (small : n < 2 ^ 64) (nonzero : n ≠ 0) : UInt64.ofNat n ≠ 0 := by
  intro zero
  have := congrArg UInt64.toNat zero
  rw [UInt64.toNat_ofNat_of_lt' small] at this
  exact nonzero this

/-! ## The statement of the induction -/

/-- What is shown of `build` for a type and a value. For a legal type and a value that Go can
hold, `build` gives the value of the package if the specification gives a root and the parameters
of the type fit `uint64`, and whatever `build` gives without an error is the value of the
package. -/
def Good (hp : HashPairs) (t : SszType) (x : SszValue) : Prop :=
  t.legal = true → maxLength x < 2 ^ 64 →
    (maxParam t < 2 ^ 64 → (∃ root, merkleRoot t x = some root) →
      ∃ v, build hp t x = some v ∧ Represents v t x) ∧
    (∀ v, build hp t x = some v → v.Err = none → Represents v t x)

/-- Where `build` gives nothing, and the specification gives no root for a type whose parameters
fit `uint64`, there is nothing to show. -/
theorem good_of_not_built {hp : HashPairs} {t : SszType} {x : SszValue}
    (built : build hp t x = none) (spec : maxParam t < 2 ^ 64 → merkleRoot t x = none) :
    Good hp t x := by
  intro _ _
  refine ⟨fun param ⟨root, h⟩ => ?_, fun v h => ?_⟩
  · rw [spec param] at h
    cases h
  · rw [built] at h
    cases h

/-- Where neither `build` nor the specification gives anything, there is nothing to show. -/
theorem good_of_none {hp : HashPairs} {t : SszType} {x : SszValue} (built : build hp t x = none)
    (spec : merkleRoot t x = none) : Good hp t x :=
  good_of_not_built built fun _ => spec

/-- `build` is good where it calls a function of the package that returns the root of the
specification for a value that fits the type, and fails for one that does not. -/
theorem good_of_claim {hp : HashPairs} {t : SszType} {x : SszValue} {Fits : Prop}
    {call : Option Value} (kind : kindOf t = Model.kindComposite) (built : build hp t x = call)
    (spec : ∀ root, merkleRoot t x = some root → Fits)
    (claim : ∃ v, call = some v ∧ (Fits → IsRootOf v t x) ∧ (¬ Fits → ∃ err, v = fail err)) :
    Good hp t x := by
  intro _ _
  obtain ⟨v, called, fits, fails⟩ := claim
  refine ⟨fun _ ⟨root, h⟩ =>
    ⟨v, built.trans called, represents_of_isRootOf (fits (spec root h)) kind⟩,
    fun w h noError => ?_⟩
  rw [built, called] at h
  cases h
  by_cases ok : Fits
  · exact represents_of_isRootOf (fits ok) kind
  · obtain ⟨err, rfl⟩ := fails ok
    exact not_fail_of_Err noError

/-! ## The elements of a sequence -/

/-- The values that `build` gives for elements of one type, if it gives one for each. -/
def buildAll (hp : HashPairs) (elem : SszType) : List SszValue → Option (List Value)
  | [] => some []
  | x :: xs => (build hp elem x).bind fun v => (buildAll hp elem xs).map fun vs => v :: vs

/-- `appendElements` builds the value of every element and appends them in order. -/
theorem appendElements_eq (hp : HashPairs) (elem : SszType) (s : Model.Sequence)
    (xs : List SszValue) :
    appendElements hp elem s xs = (buildAll hp elem xs).bind (Claims.appendAll s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [appendElements, buildAll]
    cases build hp elem x with
    | none => rfl
    | some v =>
      simp only [Option.bind_some, ih]
      cases buildAll hp elem xs with
      | none => simp
      | some vs => simp [Claims.appendAll]

/-- `Value()` after `appendElements` is `Claims.sequenceValue` of the values of the elements. -/
theorem appendElements_value (hp : HashPairs) (elem : SszType) (s : Model.Sequence)
    (xs : List SszValue) :
    (appendElements hp elem s xs).bind Model.Sequence.Value =
      (buildAll hp elem xs).bind (Claims.sequenceValue s) := by
  rw [appendElements_eq]
  cases buildAll hp elem xs <;> rfl

/-- `build` gives the values of the package for elements that have roots. -/
theorem buildAll_complete {hp : HashPairs} {elem : SszType} {xs : List SszValue}
    (ih : ∀ x ∈ xs, Good hp elem x) (legal : elem.legal = true) (param : maxParam elem < 2 ^ 64)
    (lengths : maxLengthValues xs < 2 ^ 64) (roots : ∀ x ∈ xs, ∃ r, merkleRoot elem x = some r) :
    ∃ vs, buildAll hp elem xs = some vs ∧ RepresentAll vs elem xs := by
  induction xs with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons x xs ihxs =>
    rw [maxLengthValues] at lengths
    obtain ⟨v, built, rep⟩ :=
      (ih x List.mem_cons_self legal (by omega)).1 param (roots x List.mem_cons_self)
    obtain ⟨vs, builtAll, reps⟩ := ihxs (fun y mem => ih y (List.mem_cons_of_mem _ mem))
      (by omega) (fun y mem => roots y (List.mem_cons_of_mem _ mem))
    exact ⟨v :: vs, by simp [buildAll, built, builtAll], .cons rep reps⟩

/-- The values that `build` gives for elements without an error are the values of the package. -/
theorem buildAll_sound {hp : HashPairs} {elem : SszType} {xs : List SszValue} {vs : List Value}
    (ih : ∀ x ∈ xs, Good hp elem x) (legal : elem.legal = true)
    (lengths : maxLengthValues xs < 2 ^ 64) (builtAll : buildAll hp elem xs = some vs)
    (errors : ∀ v ∈ vs, v.Err = none) : RepresentAll vs elem xs := by
  induction xs generalizing vs with
  | nil =>
    cases builtAll
    exact .nil
  | cons x xs ihxs =>
    rw [maxLengthValues] at lengths
    rw [buildAll] at builtAll
    obtain ⟨v, built, rest⟩ := Option.bind_eq_some_iff.mp builtAll
    obtain ⟨ws, builtRest, rfl⟩ := Option.map_eq_some_iff.mp rest
    exact .cons
      ((ih x List.mem_cons_self legal (by omega)).2 v built (errors v List.mem_cons_self))
      (ihxs (fun y mem => ih y (List.mem_cons_of_mem _ mem)) (by omega) builtRest
        (fun w mem => errors w (List.mem_cons_of_mem _ mem)))

/-- A sequence of values without an error of `Append` has no value with an error. -/
theorem errors_of_appendError {kind : Model.Kind} {vector : Bool} {max : Nat} {vs : List Value}
    {count : Nat} (h : Claims.appendError kind vector max vs count = none) :
    ∀ v ∈ vs, v.Err = none := by
  induction vs generalizing count with
  | nil => simp
  | cons w ws ih =>
    rw [Claims.appendError] at h
    intro v mem
    split at h
    · cases h
    · rename_i noError
      split at h
      · cases h
      · split at h
        · cases h
        · cases mem with
          | head => exact noError
          | tail _ mem => exact ih h v mem

/-! ## The fields of a container -/

/-- `build` gives the values of the package for fields that have roots. -/
theorem buildFields_complete {hp : HashPairs} {types : List SszType} {xs : List SszValue}
    {roots : List Spec.Bytes} (ih : ∀ x ∈ xs, ∀ t, Good hp t x)
    (legal : Spec.typesLegal types = true) (param : maxParamTypes types < 2 ^ 64)
    (lengths : maxLengthValues xs < 2 ^ 64) (spec : Spec.fieldRoots types xs = some roots) :
    ∃ vs, buildFields hp types xs = some vs ∧ RepresentFields vs types xs := by
  induction types generalizing xs roots with
  | nil =>
    cases xs with
    | nil => exact ⟨[], rfl, .nil⟩
    | cons x xs => simp [Spec.fieldRoots] at spec
  | cons t ts ihts =>
    cases xs with
    | nil => simp [Spec.fieldRoots] at spec
    | cons x xs =>
      rw [maxLengthValues] at lengths
      rw [maxParamTypes] at param
      rw [Spec.fieldRoots] at spec
      simp only [Spec.typesLegal, Bool.and_eq_true] at legal
      obtain ⟨r, root, rest⟩ := Option.bind_eq_some_iff.mp spec
      obtain ⟨rs, rootsRest, _⟩ := Option.map_eq_some_iff.mp rest
      obtain ⟨v, built, rep⟩ :=
        (ih x List.mem_cons_self t legal.1 (by omega)).1 (by omega) ⟨r, root⟩
      obtain ⟨vs, builtRest, reps⟩ := ihts (fun y mem => ih y (List.mem_cons_of_mem _ mem))
        legal.2 (by omega) (by omega) rootsRest
      exact ⟨v :: vs, by simp [buildFields, built, builtRest], .cons rep reps⟩

/-- The values that `build` gives for fields without an error are the values of the package. -/
theorem buildFields_sound {hp : HashPairs} {types : List SszType} {xs : List SszValue}
    {vs : List Value} (ih : ∀ x ∈ xs, ∀ t, Good hp t x) (legal : Spec.typesLegal types = true)
    (lengths : maxLengthValues xs < 2 ^ 64) (builtAll : buildFields hp types xs = some vs)
    (errors : Model.firstError vs = none) : RepresentFields vs types xs := by
  induction types generalizing xs vs with
  | nil =>
    cases xs with
    | nil =>
      cases builtAll
      exact .nil
    | cons x xs => simp [buildFields] at builtAll
  | cons t ts ihts =>
    cases xs with
    | nil => simp [buildFields] at builtAll
    | cons x xs =>
      rw [maxLengthValues] at lengths
      rw [buildFields] at builtAll
      simp only [Spec.typesLegal, Bool.and_eq_true] at legal
      obtain ⟨v, built, rest⟩ := Option.bind_eq_some_iff.mp builtAll
      obtain ⟨ws, builtRest, rfl⟩ := Option.map_eq_some_iff.mp rest
      rw [Model.firstError] at errors
      split at errors
      · cases errors
      · rename_i noError
        exact .cons ((ih x List.mem_cons_self t legal.1 (by omega)).2 v built noError)
          (ihts (fun y mem => ih y (List.mem_cons_of_mem _ mem)) legal.2 (by omega) builtRest
            errors)

/-- `build` gives one value for every field, and there is one field for every type. -/
theorem length_of_buildFields {hp : HashPairs} {types : List SszType} {xs : List SszValue}
    {vs : List Value} (builtAll : buildFields hp types xs = some vs) :
    vs.length = xs.length ∧ vs.length = types.length := by
  induction types generalizing xs vs with
  | nil =>
    cases xs with
    | nil =>
      cases builtAll
      exact ⟨rfl, rfl⟩
    | cons x xs => simp [buildFields] at builtAll
  | cons t ts ihts =>
    cases xs with
    | nil => simp [buildFields] at builtAll
    | cons x xs =>
      rw [buildFields] at builtAll
      obtain ⟨v, _, rest⟩ := Option.bind_eq_some_iff.mp builtAll
      obtain ⟨ws, builtRest, rfl⟩ := Option.map_eq_some_iff.mp rest
      have := ihts builtRest
      simp only [List.length_cons]
      omega

end FvSsz2.Proofs
