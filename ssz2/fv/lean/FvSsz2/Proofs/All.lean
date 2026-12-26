import FvSsz2.Proofs.Hash
import FvSsz2.Proofs.Trees
import FvSsz2.Proofs.Avx2
import FvSsz2.Proofs.Reader
import FvSsz2.Proofs.Sequences
import FvSsz2.Proofs.Composites
import FvSsz2.Proofs.Build
import FvSsz2.Proofs.Surface

/-!
# `Proofs.All`: every statement of `Claims.lean`, proved

The work packages prove their claims from the claims of other packages, taken as hypotheses. This
module joins them: no hypothesis is left.
-/

namespace FvSsz2.Proofs

/-- All statements hold for every correct model of `hashPairs`. -/
theorem all (hp : Model.HashPairs) (hhp : Claims.HashPairsCorrect hp) : Claims.All hp := by
  obtain ⟨byteVector, byteList, progressiveByteList, bitvector, bitlist, progressiveBitlist⟩ :=
    bytes hp hhp hash zeroRoots rootEnvLawful chunkCount treeDepth mixIn binaryTree
  obtain ⟨listOf, vectorOf, progressiveListOf, sequenceErrors⟩ :=
    sequences hash zeroRoots rootEnvLawful chunkCount treeDepth mixIn binaryTree progressiveTree
  obtain ⟨containerOf, containerErrors, newProgressiveContainerLegal,
      newProgressiveContainerPanics, progressiveContainerOf, progressiveContainerErrors, newUnion,
      newCompatibleUnion, unionOf, compatibleUnionOf, unionErrors, signingHash, sigHash⟩ :=
    composites hash shake256 zeroRoots rootEnvLawful treeDepth mixIn binaryTree progressiveTree
  obtain ⟨complete, sound⟩ :=
    build hp basics byteVector byteList progressiveByteList bitvector bitlist progressiveBitlist
      listOf vectorOf progressiveListOf sequenceErrors containerOf containerErrors
      newProgressiveContainerLegal newProgressiveContainerPanics progressiveContainerOf
      progressiveContainerErrors newUnion newCompatibleUnion unionOf compatibleUnionOf unionErrors
  exact
    { hash := hash
      shake256 := shake256
      zeroRoots := zeroRoots
      rootEnvLawful := rootEnvLawful
      hashPairs := hhp
      chunkCount := chunkCount
      treeDepth := treeDepth
      mixIn := mixIn
      binaryTree := binaryTree
      progressiveTree := progressiveTree
      basics := basics
      byteVector := byteVector
      byteList := byteList
      progressiveByteList := progressiveByteList
      bitvector := bitvector
      bitlist := bitlist
      progressiveBitlist := progressiveBitlist
      listOf := listOf
      vectorOf := vectorOf
      progressiveListOf := progressiveListOf
      sequenceErrors := sequenceErrors
      containerOf := containerOf
      containerErrors := containerErrors
      newProgressiveContainerLegal := newProgressiveContainerLegal
      newProgressiveContainerPanics := newProgressiveContainerPanics
      progressiveContainerOf := progressiveContainerOf
      progressiveContainerErrors := progressiveContainerErrors
      newUnion := newUnion
      newCompatibleUnion := newCompatibleUnion
      unionOf := unionOf
      compatibleUnionOf := compatibleUnionOf
      unionErrors := unionErrors
      signingHash := signingHash
      sigHash := sigHash
      build := complete
      buildSound := sound
      kinds := kinds
      kindSizes := kindSizes
      valueMethods := valueMethods
      firstError := firstError
      fromRootOf := fromRootOf
      zeroUnion := zeroUnion
      zeroSequences := zeroSequences
      sequenceNew := sequenceNew
      buildRoot := buildRoot hp complete
      buildRootSound := buildRootSound hp sound }

/-- The package is verified, as modelled: every statement of `Claims.lean` holds with `hashPairs`
of `hash_generic.go` and with `hashPairs` of `hash_amd64.go`, with and without AVX2, and the AVX2
kernel permutes four states. -/
theorem verified : Claims.Verified :=
  ⟨all Model.hashPairs hashPairsGeneric, keccakF1600x4,
    fun useAVX2 => all (Model.hashPairsAvx2 useAVX2) (hashPairsAvx2 useAVX2)⟩

end FvSsz2.Proofs
