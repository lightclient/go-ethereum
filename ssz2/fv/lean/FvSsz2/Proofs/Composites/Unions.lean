import FvSsz2.Proofs.Composites.Containers
import FvSsz2.Proofs.Composites.Selectors

/-! # Union values and selector errors -/

namespace FvSsz2.Proofs.Composites

open Model
open Spec (SszType SszValue)

/-- In a legal option list only the first position can denote `None`. -/
private theorem none_position (os : List (Option SszType)) (rest : Bool) (i : Nat)
    (legal : Spec.optionsLegal os rest = true) (h : os[i]? = some none) :
    rest = false ∧ i = 0 := by
  induction i generalizing os rest with
  | zero =>
    cases os with
    | nil => contradiction
    | cons o os =>
      have : o = none := Option.some.inj h
      subst o
      simp only [Spec.optionsLegal, Bool.and_eq_true_iff, Bool.not_eq_true'] at legal
      exact ⟨legal.1.1, rfl⟩
  | succ i ih =>
    cases os with
    | nil => contradiction
    | cons o os =>
      have tail : Spec.optionsLegal os true = true := by
        cases o <;> rw [Spec.optionsLegal, Bool.and_eq_true_iff] at legal <;> exact legal.2
      exact Bool.noConfusion (ih os true tail h).1

/-- The constructor's `None` flag tests for precisely the `None` head option. -/
private theorem first_none (os : List (Option SszType)) :
    Claims.firstIsNone os = true ↔ os.head? = some none := by
  rw [Claims.firstIsNone, beq_iff_eq]
  cases os.head? with
  | none => simp
  | some o => cases o <;> simp

/-- Ordinary union membership is successful indexing of a non-`None` type option. -/
private theorem union_membership (os : List (Option SszType)) (u : UnionType)
    (legal : Spec.optionsLegal os false = true)
    (made : NewUnion os.length (Claims.firstIsNone os) = some u) :
    u.hasNone = Claims.firstIsNone os ∧
      ∀ q : UInt64, u.has q = (os[q.toNat]?.bind id).isSome := by
  have result := newUnion os.length (Claims.firstIsNone os)
  split at result
  · obtain ⟨out, hout, flag, has⟩ := result
    have eq := Option.some.inj (hout.symm.trans made)
    subst out
    refine ⟨flag, ?_⟩
    intro q
    rw [has, Int.toNat_natCast]
    cases h : os[q.toNat]? with
    | none => simp [Nat.not_lt.mpr (List.getElem?_eq_none_iff.mp h)]
    | some o =>
      have bound := (List.getElem?_eq_some_iff.mp h).choose
      cases o with
      | none =>
        have zero := (none_position os false q.toNat legal h).2
        have first : Claims.firstIsNone os = true := by
          rw [first_none, List.head?_eq_getElem?, ← zero]; exact h
        have hq : q = 0 := UInt64.toNat_inj.mp zero
        simp [first, hq]
      | some t =>
        by_cases zero : q = 0
        · subst q
          have first : Claims.firstIsNone os = false := by
            simp [Claims.firstIsNone, List.head?_eq_getElem?, show os[0]? = some (some t) from h]
          simp only [decide_eq_true bound, first]; rfl
        · simp [bound, zero]
  · rw [made] at result; contradiction

/-- Every key of a legal compatible union fits in a selector byte. -/
private theorem compatible_bound (os : List (Nat × SszType))
    (legal : (SszType.compatibleUnion os).legal = true) : ∀ p ∈ os, p.1 < 128 := by
  simp only [SszType.legal, Spec.selectorsLegal, Bool.and_eq_true_iff, List.all_eq_true,
    decide_eq_true_eq] at legal
  intro p hp
  exact Nat.lt_succ_of_le (legal.1.1.2 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)).2

/-- Compatible union membership is successful lookup by the original, untruncated key. -/
private theorem compatible_membership (os : List (Nat × SszType)) (u : UnionType)
    (bound : ∀ p ∈ os, p.1 < 128)
    (made : NewCompatibleUnion (os.map fun p => UInt8.ofNat p.1) = some u) :
    u.hasNone = false ∧ ∀ q : UInt64, u.has q = (os.lookup q.toNat).isSome := by
  have result := newCompatibleUnion (os.map fun p => UInt8.ofNat p.1)
  split at result
  · obtain ⟨out, hout, flag, has⟩ := result
    have eq := Option.some.inj (hout.symm.trans made)
    subst out
    have cast : ∀ p ∈ os, (UInt8.ofNat p.1).toNat = p.1 := by
      intro p hp
      exact UInt8.toNat_ofNat_of_lt' (Nat.lt_trans (bound p hp) (by decide))
    refine ⟨flag, ?_⟩
    intro q
    rw [has, Bool.eq_iff_iff, List.any_eq_true, List.lookup_isSome_iff]
    constructor
    · rintro ⟨s, hs, hq⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
      rw [beq_iff_eq, cast p hp] at hq
      exact ⟨p, hp, beq_iff_eq.mpr hq.symm⟩
    · rintro ⟨p, hp, hq⟩
      refine ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
      rw [beq_iff_eq, cast p hp]
      exact (beq_iff_eq.mp hq).symm
  · rw [made] at result; contradiction

/-- A selected value has the root obtained by mixing its selector into the value root. -/
private theorem selected (mix : Claims.MixIn) (u : UnionType) (i : Nat) (v : Value)
    (t : SszType) (x : SszValue) (hi : i < 256) (has : u.has (UInt64.ofNat i) = true)
    (he : v.Err = none) (legal : t.legal = true)
    (root : Spec.merkleRoot t x = some (Spec.mixInSelector v.root.toList i)) :
    Claims.IsRootOf (u.Value (UInt64.ofNat i) v) t x := by
  have cast : (UInt64.ofNat i).toNat = i := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hi (by decide))
  have mixed := (mix v.root (UInt64.ofNat i)).2 (by rw [cast]; exact hi)
  refine ⟨mixIn v.root (UInt64.ofNat i), by simp [UnionType.Value, he, has], ?_⟩
  rw [Spec.hashTreeRoot, ite_eq_left legal, root, mixed, cast]

/-- An ordinary union hashes its selected value or `None`, rejecting unavailable selectors. -/
theorem unionOf (mix : Claims.MixIn) : Claims.UnionOf := by
  intro os u legal made
  have checks := legal
  simp only [SszType.legal, Bool.and_eq_true_iff, decide_eq_true_eq] at checks
  obtain ⟨flag, has⟩ := union_membership os u checks.2 made
  refine ⟨?_, ?_, ?_⟩
  · intro i t v x option hv
    have hi := (List.getElem?_eq_some_iff.mp option).choose
    have bound : i < 128 := Nat.lt_of_lt_of_le hi checks.1.2
    obtain ⟨he, _, root⟩ := represented hv
    refine selected mix u i v _ _ (by omega) ?_ he legal ?_
    · rw [has, UInt64.toNat_ofNat_of_lt' (Nat.lt_trans bound (by decide)), option]; rfl
    · simp only [Spec.merkleRoot, option, root, Option.map_some]
  · intro q v he missing
    rw [Option.isNone_iff_eq_none] at missing
    simp [UnionType.Value, he, has, missing]
  · split
    · rename_i first
      refine ⟨mixIn Root.zero 0, by simp [UnionType.None, flag, first], ?_⟩
      rw [Spec.hashTreeRoot, ite_eq_left legal, Spec.merkleRoot, (first_none os).mp first,
        (mix Root.zero 0).2 (by decide), zero_toList]
      rfl
    · rename_i first
      simp [UnionType.None, flag, first]

/-- A compatible union hashes exactly the values with an assigned selector and has no `None`. -/
theorem compatibleUnionOf (mix : Claims.MixIn) : Claims.CompatibleUnionOf := by
  intro os u legal made
  have bound := compatible_bound os legal
  obtain ⟨flag, has⟩ := compatible_membership os u bound made
  refine ⟨?_, ?_, by simp [UnionType.None, flag]⟩
  · intro i t v x option hv
    obtain ⟨p, hp, hi⟩ := List.lookup_isSome_iff.mp (show (os.lookup i).isSome by simp [option])
    have small : i < 128 := by rw [beq_iff_eq.mp hi]; exact bound p hp
    obtain ⟨he, _, root⟩ := represented hv
    refine selected mix u i v _ _ (by omega) ?_ he legal ?_
    · rw [has, UInt64.toNat_ofNat_of_lt' (Nat.lt_trans small (by decide)), option]; rfl
    · simp only [Spec.merkleRoot, option, root, Option.map_some]
  · intro q v he missing
    rw [Option.isNone_iff_eq_none] at missing
    simp [UnionType.Value, he, has, missing]

/-- Every union propagates the input error before looking at the selector. -/
theorem unionErrors : Claims.UnionErrors := by
  intro u q v err he
  simp only [UnionType.Value, he]

end FvSsz2.Proofs.Composites
