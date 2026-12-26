import FvSsz2.Claims

/-!
# `Proofs.Surface`: what leaves the package

The statements of `Claims.lean`, "What leaves the package": the kinds, `Err()`, `Root()`,
`firstError`, `FromRoot`, the zero value of every type, and `Build` in terms of `Root()`.

Two reviews of the statements found that nothing fixed these: a model with a wrong `Root()`, a
`firstError` that returns the last error, or a `FromRoot` that drops its root satisfied every other
statement. Most proofs here are short, because the models are short. What they add is that the
statements now fail for such a model.
-/

namespace FvSsz2.Proofs

open Model (Value Root Err Kind fail composite)

theorem kinds : Claims.Kinds :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem kindSizes : Claims.KindSizes :=
  fun _ => rfl

theorem valueMethods : Claims.ValueMethods := by
  refine ⟨fun v kind => ?_, fun root => ?_, fun err => ?_, by decide, by decide⟩
  · simp [Value.Root, Value.Err, kind]
  · simp [Value.Root, Value.Err, composite, Model.kindComposite]
  · simp [Value.Root, Value.Err, fail]

theorem firstError : Claims.FirstError := by
  intro vs
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [Model.firstError, List.findSome?_cons, ih]
    cases v.Err <;> rfl

theorem fromRootOf : Claims.FromRootOf :=
  ⟨fun _ => rfl, fun _ _ _ kind spec => ⟨kind.symm, spec⟩⟩

/-- The zero `Union{}` has no selector. -/
theorem zero_has (selector : UInt64) : Model.UnionType.zero.has selector = false := by
  unfold Model.UnionType.has
  split
  · simp [Model.UnionType.zero]
  · rfl

theorem zeroUnion : Claims.ZeroUnion := by
  refine ⟨fun selector v noError => ?_, rfl⟩
  simp [Model.UnionType.Value, noError, zero_has]

/-- A sequence of kind 0 takes no element: every value has an error or another kind. -/
theorem append_kind_zero (s : Model.Sequence) (v : Value) (zero : s.kind = 0) :
    ∃ s', s.Append v = some s' ∧ s'.kind = 0 := by
  unfold Model.Sequence.Append
  split
  · unfold Model.Sequence.append
    cases noError : v.Err with
    | some err => exact ⟨_, rfl, zero⟩
    | none =>
      have kind : v.kind ≠ s.kind := by
        rw [zero]
        intro eq
        simp only [Value.Err, eq, ne_eq, not_true_eq_false, ite_false] at noError
        split at noError <;> simp_all
      simp only [kind, ne_eq, not_false_eq_true, ite_true]
      exact ⟨_, rfl, zero⟩
  · exact ⟨s, rfl, zero⟩

theorem zeroSequences : Claims.ZeroSequences := by
  intro slots vs
  suffices all : ∀ s : Model.Sequence, s.kind = 0 →
      ∃ s', Claims.appendAll s vs = some s' ∧ s'.kind = 0 by
    obtain ⟨s', run, zero⟩ := all (Claims.zeroSequence slots) rfl
    simp only [Claims.sequenceValue, run, Option.bind_some, Model.Sequence.Value, zero]
    rfl
  induction vs with
  | nil => exact fun s zero => ⟨s, rfl, zero⟩
  | cons v vs ih =>
    intro s zero
    obtain ⟨s₁, first, zero₁⟩ := append_kind_zero s v zero
    obtain ⟨s₂, rest, zero₂⟩ := ih s₁ zero₁
    exact ⟨s₂, by simp only [Claims.appendAll, first, Option.bind_some, rest], zero₂⟩

theorem sequenceNew : Claims.SequenceNew := by
  refine ⟨fun kind length => ⟨rfl, rfl, rfl, ?_⟩, fun kind limit => ⟨rfl, rfl, rfl, ?_⟩,
    fun kind => ⟨rfl, rfl, rfl, ?_⟩⟩
  · simp [Model.NewVector, Model.Tree.new]
  · simp [Model.NewList, Model.Tree.new]
  · simp [Model.NewProgressiveList, Model.Tree.new]

theorem buildRoot (hp : Model.HashPairs) (build : Claims.Build hp) : Claims.BuildRoot hp := by
  intro t x root param lengths spec
  obtain ⟨v, built, noError, _, eq⟩ := build t x root param lengths spec
  exact ⟨v, v.root, built, by rw [Value.Root, noError], eq⟩

theorem buildRootSound (hp : Model.HashPairs) (sound : Claims.BuildSound hp) :
    Claims.BuildRootSound hp := by
  intro t x v r legal lengths built root
  rw [Value.Root, Prod.mk.injEq] at root
  obtain ⟨rfl, noError⟩ := root
  exact sound t x v legal lengths built noError

end FvSsz2.Proofs
