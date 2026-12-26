import FvSsz2.Claims

/-!
# `Proofs.Hash.Pairs`: the in-place loop of `hash_generic.go`

Iteration `i` reads the nodes `2 * i` and `2 * i + 1`, and writes node `i`. The iterations before it
have written the nodes below `i` only, so that it reads the nodes that the loop started with.
-/

namespace FvSsz2.Proofs.Hash

variable {α : Type}

/-- `todo` iterations from `i` on, for nodes that differ below `i` from those at the start: the loop
does not panic, writes the parents of the nodes at the start to `i` up to `i + todo - 1`, and
leaves the other nodes as they are. -/
theorem hashPairsGeneric_go (env : Model.Env α) (start : Array α) (zero : α) (todo : Nat) :
    ∀ (i : Nat) (nodes : Array α), nodes.size = start.size → 2 * (i + todo) ≤ start.size →
      (∀ j, i ≤ j → nodes[j]? = start[j]?) →
      ∃ out, Model.hashPairsGeneric.go env todo i nodes = some out ∧ out.size = start.size ∧
        (∀ j, i ≤ j → j < i + todo → out[j]? =
          some (env.hash (start.getD (2 * j) zero) (start.getD (2 * j + 1) zero))) ∧
        (∀ j, j < i ∨ i + todo ≤ j → out[j]? = nodes[j]?) := by
  induction todo with
  | zero =>
    intro i nodes hsize _ _
    exact ⟨nodes, rfl, hsize, fun j h1 h2 => by omega, fun _ _ => rfl⟩
  | succ todo ih =>
    intro i nodes hsize hroom hsame
    have hread (j : Nat) (hj : j < start.size) : start[j]? = some (start.getD j zero) := by
      simp [hj]
    obtain ⟨out, hgo, hout, hnew, hold⟩ :=
      ih (i + 1) (nodes.setIfInBounds i
          (env.hash (start.getD (2 * i) zero) (start.getD (2 * i + 1) zero)))
        (by simpa using hsize) (by omega) fun j hj => by
          rw [Array.getElem?_setIfInBounds_ne (by omega)]
          exact hsame j (by omega)
    refine ⟨out, ?_, hout, fun j h1 h2 => ?_, fun j hj => ?_⟩
    · rw [Model.hashPairsGeneric.go, hsame (2 * i) (by omega), hsame (2 * i + 1) (by omega),
        hread _ (by omega), hread _ (by omega)]
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [ite_eq_right (by omega), hgo]
    · by_cases hj : j = i
      · subst hj
        rw [hold j (by omega), Array.getElem?_setIfInBounds_self_of_lt (by omega)]
      · exact hnew j (by omega) (by omega)
    · rw [hold j (by omega), Array.getElem?_setIfInBounds_ne (by omega)]

/-- `hashPairs` of `hash_generic.go` is correct. -/
theorem hashPairsGeneric_correct : Claims.HashPairsGeneric := by
  intro nodes n h
  obtain ⟨out, hgo, hsize, hnew, hold⟩ :=
    hashPairsGeneric_go Model.rootEnv nodes Model.Root.zero n 0 nodes rfl (by omega) fun _ _ => rfl
  exact ⟨out, hgo, hsize, fun i hi => hnew i (by omega) (by omega), fun i hi => hold i (by omega)⟩

end FvSsz2.Proofs.Hash
