import FvSsz2.Proofs.Composites.Progressive
import FvSsz2.Proofs.Composites.Unions
import FvSsz2.Proofs.Composites.Signing

/-! # Containers, unions and signing hashes -/

namespace FvSsz2.Proofs

open Composites

/-- The composite constructors, values, errors and signing hashes satisfy their specifications. -/
theorem composites (hash : Claims.Hash) (shake256 : Claims.Shake256)
    (zeroRoots : Claims.ZeroRoots) (lawful : Claims.EnvLawful Model.rootEnv)
    (treeDepth : Claims.TreeDepth) (mixIn : Claims.MixIn) (binaryTree : Claims.BinaryTree)
    (progressiveTree : Claims.ProgressiveTree) :
    Claims.ContainerOf ∧ Claims.ContainerErrors ∧ Claims.NewProgressiveContainerLegal ∧
      Claims.NewProgressiveContainerPanics ∧ Claims.ProgressiveContainerOf ∧
      Claims.ProgressiveContainerErrors ∧ Claims.NewUnion ∧ Claims.NewCompatibleUnion ∧
      Claims.UnionOf ∧ Claims.CompatibleUnionOf ∧ Claims.UnionErrors ∧ Claims.SigningHash ∧
      Claims.SigHash :=
  ⟨containerOf hash lawful treeDepth binaryTree, containerErrors lawful treeDepth binaryTree,
    newProgressiveContainerLegal, newProgressiveContainerPanics,
    progressiveContainerOf hash zeroRoots lawful progressiveTree,
    progressiveContainerErrors zeroRoots lawful progressiveTree, newUnion, newCompatibleUnion,
    unionOf mixIn, compatibleUnionOf mixIn, unionErrors, signingHash shake256, sigHash shake256⟩

end FvSsz2.Proofs
