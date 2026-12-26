import FvSsz2.Proofs.Avx2.Permutation
import FvSsz2.Proofs.Avx2.Pairs

/-! # Correctness of the four-way Keccak permutation and the amd64 pair-hashing loop -/

namespace FvSsz2.Proofs

/-- Each of the four states is permuted by Keccak-f[1600]. -/
theorem keccakF1600x4 : Claims.KeccakF1600x4 := Avx2.permutation

/-- With or without AVX2, the in-place loop writes precisely the requested parent nodes. -/
theorem hashPairsAvx2 : Claims.HashPairsAvx2 := Avx2.hash_pairs keccakF1600x4

end FvSsz2.Proofs
