import FvSsz2.Proofs.Composites.Bits

/-! # Signing hashes -/

namespace FvSsz2.Proofs.Composites

open Model

/-- The signing preimage is one prefix byte and two chunks, shorter than a SHAKE256 block. -/
theorem signingHash (shake : Claims.Shake256) : Claims.SigningHash := by
  intro v domain
  cases he : v.Err with
  | some err => simp only [SigningHash, Value.Root, he]
  | none =>
    have hs := shake (signingPrefix :: (v.root.toList ++ domain.toList))
    rw [ite_eq_left (by simp)] at hs
    obtain ⟨r, hr, hbytes⟩ := Option.map_eq_some_iff.mp hs
    exact ⟨r, by simp only [SigningHash, Value.Root, he, hr, Option.map_some], hbytes⟩

/-- Copying the four-byte domain type into a zero domain adds exactly 36 zero bytes. -/
private theorem domain_bytes (d : DomainType) :
    (Root.zero.copyAt 0 d.toList).toList = d.toList ++ List.replicate 36 0 := by
  have h := padRight_eq d.toList (Root.zero.copyAt 0 d.toList) (by simp) (by
    intro j hj
    simp only [Root.copyAt, Vector.getElem_ofFn, Nat.zero_le, true_and, Nat.sub_zero,
      List.getD_eq_getElem?_getD]
    split
    · rfl
    · rename_i h
      rw [List.getElem?_eq_none (Nat.le_of_not_gt h)]
      simp [Root.zero])
  simpa [Spec.padRight] using h.symm

/-- `SigHash` is the signing hash with the domain type extended by zeroes. -/
theorem sigHash (shake : Claims.Shake256) : Claims.SigHash := by
  intro v domainType
  have h := signingHash shake v (Root.zero.copyAt 0 domainType.toList)
  cases he : v.Err <;>
    simpa only [SigHash, Spec.computeSszSigHash, he, domain_bytes] using h

end FvSsz2.Proofs.Composites
