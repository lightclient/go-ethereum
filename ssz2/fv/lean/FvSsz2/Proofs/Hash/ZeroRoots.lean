import FvSsz2.Proofs.Bridge

/-!
# `Proofs.Hash.ZeroRoots`: the table `zeroRoots` of `hash.go`

`zeroRoots[d]` is the root of the tree of depth `d` whose chunks are all zero.
-/

namespace FvSsz2.Proofs.Hash

open EthLib.Serialization.Ssz (zeroRoot)

/-- `n` steps of the loop that fills the table, from the root of depth `d` on. -/
theorem go_zeroRoot (n d : Nat) :
    Model.zeroRoots.go n (zeroRoot Model.hash Model.Root.zero d) =
      zeroRoot Model.hash Model.Root.zero (d + n) := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    have step : Model.zeroRoots.go (n + 1) (zeroRoot Model.hash Model.Root.zero d) =
        Model.zeroRoots.go n (zeroRoot Model.hash Model.Root.zero (d + 1)) := rfl
    rw [step, ih, Nat.add_assoc, Nat.add_comm 1]

/-- Entry `d` of the table is the root of the zeroed tree of depth `d`. -/
theorem getElem_zeroRoots (d : Nat) (h : d < 65) :
    Model.zeroRoots[d] = zeroRoot Model.hash Model.Root.zero d := by
  rw [Model.zeroRoots, Vector.getElem_ofFn]
  exact (go_zeroRoot d 0).trans (by rw [Nat.zero_add])

/-- The table that the trees of the package use holds the roots of the zeroed trees. -/
theorem rootEnvLawful_correct : Claims.EnvLawful Model.rootEnv :=
  getElem_zeroRoots

/-- The table holds the roots of the specification, for a hash function that agrees with it. -/
theorem zeroRoots_correct (hash : Claims.Hash) : Claims.ZeroRoots := by
  intro d h
  rw [getElem_zeroRoots d h, zeroRoot_toList hash]

end FvSsz2.Proofs.Hash
