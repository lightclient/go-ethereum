import FvSsz2.Proofs.Avx2.Round

/-! # From the two-round AVX2 loop to the 24 rounds of Keccak-f[1600] -/

namespace FvSsz2.Proofs.Avx2

open Model
open EthLib.Cryptography.Hash.Keccak (State ROUNDS RC round keccakF)

/-- The model and EthLib use identical iota tables. -/
private theorem constants_eq : roundConstants = RC := rfl

/-- The loop's array lookup returns the round constant at the same index. -/
private theorem constant_at (i : Nat) (hi : i < ROUNDS) :
    roundConstants.toArray.getD i 0 = RC[(⟨i, hi⟩ : Fin ROUNDS)] := by
  rw [constants_eq]
  exact (Array.getElem_eq_getD (xs := RC.toArray) (i := i) (h := by simpa using hi) 0).symm

/-- A loop round advances the selected state and reestablishes the parity invariant. -/
private theorem round_step (j : Fin 4) (a tmp : Lanes4) (c : Parity) (i : Nat) (hi : i < ROUNDS)
    (s : State) (ha : (column j a).toState = s) (hc : pick j c = parity s) :
    let z := x4Round a tmp c (roundConstants.toArray.getD i 0)
    (column j z.1).toState = round ⟨i, hi⟩ s ∧ pick j z.2 = parity (round ⟨i, hi⟩ s) := by
  rw [constant_at i hi]
  have h := round_correct j a tmp c ⟨i, hi⟩ s ha hc
  exact ⟨congrArg (fun z => z.1.toState) h, congrArg Prod.snd h⟩

/-- EthLib rounds grouped in pairs, starting with round `2*k`. -/
private def pairs : (n k : Nat) → 2 * (k + n) ≤ ROUNDS → State → State
  | 0, _, _, s => s
  | n + 1, k, h, s =>
    pairs n (k + 1) (by omega) (round ⟨2 * k + 1, by omega⟩ (round ⟨2 * k, by omega⟩ s))

/-- Swapping the state and scratch buffer twice implements one pair of rounds. -/
private theorem loop_correct (j : Fin 4) (n k : Nat) (h : 2 * (k + n) ≤ ROUNDS)
    (a tmp : Lanes4) (c : Parity) (s : State)
    (ha : (column j a).toState = s) (hc : pick j c = parity s) :
    column j (x4Loop roundConstants n k a tmp c) = Lanes.ofState (pairs n k h s) := by
  induction n generalizing k a tmp c s with
  | zero => rw [x4Loop, pairs, ← ha, of_to]
  | succ n ih =>
    have h0 := round_step j a tmp c (2 * k) (by omega) s ha hc
    have h1 := round_step j _ a _ (2 * k + 1) (by omega) _ h0.1 h0.2
    rw [x4Loop, pairs]
    exact ih (k + 1) (by omega) _ _ _ _ h1.1 h1.2

/-- Twelve pairs run the same rounds, in order, as EthLib's three groups of eight. -/
private theorem pairs_eq (s : State) : pairs 12 0 (by decide) s = keccakF s := by
  unfold keccakF
  rw [keccakF.roundsFrom, dite_eq_left (show 0 + 8 ≤ ROUNDS by decide),
      keccakF.roundsFrom, dite_eq_left (show 8 + 8 ≤ ROUNDS by decide),
      keccakF.roundsFrom, dite_eq_left (show 16 + 8 ≤ ROUNDS by decide),
      keccakF.roundsFrom, dite_eq_right (show ¬24 + 8 ≤ ROUNDS by decide),
      dite_eq_right (show ¬24 < ROUNDS by decide)]
  rfl

/-- Starting with the PARITY macros, the loop permutes each state by Keccak-f[1600]. -/
theorem permutation (a : Lanes4) (j : Fin 4) :
    column j (keccakF1600x4 a roundConstants) = f1600 (column j a) := by
  have h := loop_correct j 12 0 (by decide) a (Vector.replicate 25 (Vector.replicate 4 0))
    _ _ rfl (initial_parity j a)
  rw [pairs_eq] at h
  exact h

end FvSsz2.Proofs.Avx2
