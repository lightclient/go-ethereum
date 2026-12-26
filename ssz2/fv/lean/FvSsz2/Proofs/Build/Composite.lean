import FvSsz2.Proofs.Build.Good

/-!
# `Proofs.Build.Composite`: `build` for containers and unions

`build` passes the values of the fields of a container to `Container`, and those of a progressive
container to the `Value` method of the type that `NewProgressiveContainer` returns. For a union it
calls `None` or `Value` of the type that `NewUnion` or `NewCompatibleUnion` returns.
-/

namespace FvSsz2.Proofs

open Spec (SszType SszValue merkleRoot)
open Model (Value HashPairs fail)
open Claims (Represents IsRootOf maxParam maxLength)

/-! ## Containers -/

/-- `build` is good for a container, which it passes the fields of to `Container`. -/
theorem good_container (hp : HashPairs) (containerOf : Claims.ContainerOf)
    (containerErrors : Claims.ContainerErrors) (types : List SszType) {xs : List SszValue}
    (ih : ∀ x ∈ xs, ∀ t, Good hp t x) : Good hp (.container types) (.container xs) := by
  intro legal lengths
  rw [maxLength] at lengths
  have parts := legal
  simp only [SszType.legal, Bool.and_eq_true, decide_eq_true_eq] at parts
  obtain ⟨nonempty, typesLegal⟩ := parts
  constructor
  · intro param ⟨root, spec⟩
    rw [maxParam] at param
    rw [merkleRoot] at spec
    obtain ⟨roots, fields, _⟩ := Option.bind_eq_some_iff.mp spec
    obtain ⟨vs, builtAll, rep⟩ :=
      buildFields_complete ih typesLegal (by omega) (by omega) fields
    obtain ⟨count, countTypes⟩ := length_of_buildFields builtAll
    obtain ⟨v, called, isRoot⟩ := containerOf types vs xs rep (by omega) (by omega)
    exact ⟨v, by rw [build, builtAll]; exact called, represents_of_isRootOf isRoot rfl⟩
  · intro v built noError
    rw [build] at built
    obtain ⟨vs, builtAll, called⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨count, countTypes⟩ := length_of_buildFields builtAll
    obtain ⟨v', called', claim⟩ := containerErrors vs (by omega)
    rw [called] at called'
    cases called'
    split at claim
    · rw [claim] at noError
      exact not_fail_of_Err noError
    · rename_i noErrors
      have rep := buildFields_sound ih typesLegal (by omega) builtAll noErrors
      obtain ⟨v', called', isRoot⟩ := containerOf types vs xs rep (by omega) (by omega)
      rw [called] at called'
      cases called'
      exact represents_of_isRootOf isRoot rfl

/-- `build` is good for a progressive container, which it passes the fields of to the `Value`
method of the type of `NewProgressiveContainer`. -/
theorem good_progressiveContainer (hp : HashPairs)
    (newProgressiveContainerLegal : Claims.NewProgressiveContainerLegal)
    (progressiveContainerOf : Claims.ProgressiveContainerOf)
    (progressiveContainerErrors : Claims.ProgressiveContainerErrors) (activeFields : List Bool)
    (types : List SszType) {xs : List SszValue} (ih : ∀ x ∈ xs, ∀ t, Good hp t x) :
    Good hp (.progressiveContainer activeFields types) (.container xs) := by
  intro legal lengths
  rw [maxLength] at lengths
  have parts := legal
  simp only [SszType.legal, Bool.and_eq_true] at parts
  obtain ⟨active, typesLegal⟩ := parts
  obtain ⟨_, short, last, ones⟩ := activeFieldsLegal_iff.mp active
  constructor
  · intro param ⟨root, spec⟩
    rw [maxParam] at param
    rw [merkleRoot] at spec
    obtain ⟨roots, fields, _⟩ := Option.bind_eq_some_iff.mp spec
    have nonempty : activeFields.length ≠ 0 := by
      intro empty
      rw [List.length_eq_zero_iff.mp empty] at last
      cases last
    obtain ⟨c, made, _⟩ := newProgressiveContainerLegal activeFields nonempty short last
    obtain ⟨vs, builtAll, rep⟩ :=
      buildFields_complete ih typesLegal (by omega) (by omega) fields
    obtain ⟨count, countTypes⟩ := length_of_buildFields builtAll
    obtain ⟨v, called, claim⟩ := progressiveContainerOf activeFields c types vs xs made rep
    rw [ite_eq_right (by omega)] at claim
    exact ⟨v, by rw [build, made, Option.bind_some, builtAll]; exact called,
      represents_of_isRootOf claim rfl⟩
  · intro v built noError
    rw [build] at built
    obtain ⟨c, made, rest⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨vs, builtAll, called⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨v', called', claim⟩ := progressiveContainerErrors c vs (Or.inr ⟨_, made⟩)
    rw [called] at called'
    cases called'
    split at claim
    · rw [claim] at noError
      exact not_fail_of_Err noError
    · rename_i noErrors
      have rep := buildFields_sound ih typesLegal (by omega) builtAll noErrors
      obtain ⟨v', called', isRoot⟩ := progressiveContainerOf activeFields c types vs xs made rep
      rw [called] at called'
      cases called'
      split at isRoot
      · rw [isRoot] at noError
        exact not_fail_of_Err noError
      · exact represents_of_isRootOf isRoot rfl

/-! ## Unions -/

/-- `NewUnion` returns a type for the type options of a legal union. -/
theorem newUnion_of_legal (newUnion : Claims.NewUnion) {options : List (Option SszType)}
    (legal : (SszType.union options).legal = true) :
    ∃ u, Model.NewUnion options.length (Claims.firstIsNone options) = some u := by
  simp only [SszType.legal, Bool.and_eq_true, decide_eq_true_eq] at legal
  obtain ⟨⟨nonempty, short⟩, optionsLegal⟩ := legal
  have claim := newUnion options.length (Claims.firstIsNone options)
  rw [ite_eq_left] at claim
  · obtain ⟨u, made, _⟩ := claim
    exact ⟨u, made⟩
  · refine ⟨by omega, by omega, fun ⟨isNone, one⟩ => ?_⟩
    cases options with
    | nil => simp at nonempty
    | cons o os =>
      cases os with
      | nil => cases o <;> simp [Claims.firstIsNone, Spec.optionsLegal] at isNone optionsLegal
      | cons => simp at one; omega

/-- `build` is good for a union that holds `None`, for which it calls `None` of the type of
`NewUnion`. -/
theorem good_unionNone (hp : HashPairs) (newUnion : Claims.NewUnion) (unionOf : Claims.UnionOf)
    (options : List (Option SszType)) (selector : Nat) :
    Good hp (.union options) (.union selector none) := by
  by_cases zero : selector = 0
  · subst zero
    intro legal lengths
    obtain ⟨u, made⟩ := newUnion_of_legal newUnion legal
    obtain ⟨_, _, claim⟩ := unionOf options u legal made
    have built : build hp (.union options) (.union 0 none) = some u.None := by
      rw [build, ite_eq_left rfl]
      show (Model.NewUnion options.length (Claims.firstIsNone options)).map _ = _
      rw [made]
      rfl
    refine good_of_claim (Fits := Claims.firstIsNone options = true) rfl built
      (fun root spec => ?_) ⟨_, rfl, fun fits => ?_, fun fits => ?_⟩ legal lengths
    · rw [merkleRoot] at spec
      split at spec
      · rename_i head
        simp [Claims.firstIsNone, head]
      · cases spec
    · rwa [ite_eq_left fits] at claim
    · rw [ite_eq_right fits] at claim
      exact ⟨_, claim⟩
  · exact good_of_none (by rw [build, ite_eq_right zero])
      (by rw [merkleRoot]; split <;> simp [zero])

/-- `build` is good for a union that holds a value, if it calls `Value` of a union type that
returns the root of the specification for the value of the package for what the union holds. -/
theorem good_selected {hp : HashPairs} {t option : SszType} {selector : Nat} {x : SszValue}
    {u : Model.UnionType} (unionErrors : Claims.UnionErrors) (ih : Good hp option x)
    (kind : kindOf t = Model.kindComposite) (optionLegal : option.legal = true)
    (optionParam : maxParam t < 2 ^ 64 → maxParam option < 2 ^ 64)
    (built : build hp t (.union selector (some x)) =
      (build hp option x).map fun v => u.Value (UInt64.ofNat selector) v)
    (spec : ∀ root, merkleRoot t (.union selector (some x)) = some root →
      ∃ r, merkleRoot option x = some r)
    (claim : ∀ v, Represents v option x →
      IsRootOf (u.Value (UInt64.ofNat selector) v) t (.union selector (some x))) :
    Good hp t (.union selector (some x)) := by
  intro _ lengths
  rw [maxLength] at lengths
  obtain ⟨complete, sound⟩ := ih optionLegal lengths
  constructor
  · intro param ⟨root, hroot⟩
    obtain ⟨v, builtInner, rep⟩ := complete (optionParam param) (spec root hroot)
    exact ⟨_, by rw [built, builtInner]; rfl, represents_of_isRootOf (claim v rep) kind⟩
  · intro w builtW noError
    rw [built] at builtW
    obtain ⟨v, builtInner, rfl⟩ := Option.map_eq_some_iff.mp builtW
    cases innerError : v.Err with
    | some err =>
      rw [unionErrors u _ v err innerError] at noError
      exact not_fail_of_Err noError
    | none => exact represents_of_isRootOf (claim v (sound v builtInner innerError)) kind

/-- `build` is good for a union that holds a value, for which it calls `Value` of the type of
`NewUnion`. -/
theorem good_unionSome (hp : HashPairs) (newUnion : Claims.NewUnion) (unionOf : Claims.UnionOf)
    (unionErrors : Claims.UnionErrors) (options : List (Option SszType)) (selector : Nat)
    {x : SszValue} (ih : ∀ t, Good hp t x) :
    Good hp (.union options) (.union selector (some x)) := by
  cases at_ : options[selector]? with
  | none => exact good_of_none (by rw [build, at_]) (by rw [merkleRoot, at_])
  | some o =>
    cases o with
    | none => exact good_of_none (by rw [build, at_]) (by rw [merkleRoot, at_])
    | some t =>
      intro legal lengths
      obtain ⟨u, made⟩ := newUnion_of_legal newUnion legal
      obtain ⟨claim, _, _⟩ := unionOf options u legal made
      have optionLegal : t.legal = true := by
        simp only [SszType.legal, Bool.and_eq_true] at legal
        exact legal_of_option legal.2 at_
      refine good_selected unionErrors (ih t) rfl optionLegal (fun param => ?_) ?_
        (fun root spec => ?_) (fun v rep => claim selector t v x at_ rep) legal lengths
      · have := maxParam_le_of_option at_
        rw [maxParam] at param
        omega
      · rw [build, at_]
        show (Model.NewUnion options.length (Claims.firstIsNone options)).bind _ = _
        rw [made]
        rfl
      · rw [merkleRoot, at_] at spec
        obtain ⟨r, inner, _⟩ := Option.map_eq_some_iff.mp spec
        exact ⟨r, inner⟩

/-- `NewCompatibleUnion` returns a type for the selectors of a legal compatible union. -/
theorem newCompatibleUnion_of_legal (newCompatibleUnion : Claims.NewCompatibleUnion)
    {options : List (Nat × SszType)}
    (selectors : Spec.selectorsLegal (options.map Prod.fst) = true) :
    ∃ u, Model.NewCompatibleUnion (options.map fun o => UInt8.ofNat o.1) = some u := by
  obtain ⟨nonempty, range, nodup⟩ := selectorsLegal_iff.mp selectors
  have bytes : (options.map fun o => UInt8.ofNat o.1) = (options.map Prod.fst).map UInt8.ofNat := by
    simp
  have claim := newCompatibleUnion (options.map fun o => UInt8.ofNat o.1)
  rw [ite_eq_left] at claim
  · obtain ⟨u, made, _⟩ := claim
    exact ⟨u, made⟩
  · rw [bytes]
    refine ⟨by simpa using nonempty, ?_, ?_⟩
    · rw [List.all_eq_true]
      intro b mem
      obtain ⟨s, memS, rfl⟩ := List.mem_map.mp mem
      have := range s memS
      simp only [UInt8.toNat_ofNat', Bool.and_eq_true, decide_eq_true_eq]
      omega
    · refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun memA memB ne eq => ne ?_) nodup)
      have := congrArg UInt8.toNat eq
      have := range _ memA
      have := range _ memB
      simp only [UInt8.toNat_ofNat'] at *
      omega

/-- `build` is good for a compatible union, for which it calls `Value` of the type of
`NewCompatibleUnion`. -/
theorem good_compatibleUnion (hp : HashPairs) (newCompatibleUnion : Claims.NewCompatibleUnion)
    (compatibleUnionOf : Claims.CompatibleUnionOf) (unionErrors : Claims.UnionErrors)
    (options : List (Nat × SszType)) (selector : Nat) {x : SszValue} (ih : ∀ t, Good hp t x) :
    Good hp (.compatibleUnion options) (.union selector (some x)) := by
  cases found : options.lookup selector with
  | none => exact good_of_none (by rw [build, found]; split <;> rfl) (by rw [merkleRoot, found])
  | some t =>
    intro legal lengths
    have parts := legal
    simp only [SszType.legal, Bool.and_eq_true] at parts
    obtain ⟨selectors, pairs⟩ := parts
    obtain ⟨_, range, _⟩ := selectorsLegal_iff.mp selectors
    have mem := mem_of_lookup found
    have small : (options.all fun o => decide (o.1 < 256)) = true ∧ selector < 2 ^ 64 := by
      refine ⟨List.all_eq_true.mpr fun o memO => ?_, ?_⟩
      · have := range o.1 (List.mem_map.mpr ⟨o, memO, rfl⟩)
        simp only [decide_eq_true_eq]
        omega
      · have := range selector (List.mem_map.mpr ⟨_, mem, rfl⟩)
        omega
    obtain ⟨u, made⟩ := newCompatibleUnion_of_legal newCompatibleUnion selectors
    obtain ⟨claim, _, _⟩ := compatibleUnionOf options u legal made
    refine good_selected unionErrors (ih t) rfl (legal_of_pair pairs mem) (fun param => ?_) ?_
      (fun root spec => ?_) (fun v rep => claim selector t v x found rep) legal lengths
    · have := maxParam_le_of_pair mem
      rw [maxParam] at param
      omega
    · rw [build, ite_eq_left small, found]
      show (Model.NewCompatibleUnion _).bind _ = _
      rw [made]
      rfl
    · rw [merkleRoot, found] at spec
      obtain ⟨r, inner, _⟩ := Option.map_eq_some_iff.mp spec
      exact ⟨r, inner⟩

end FvSsz2.Proofs
