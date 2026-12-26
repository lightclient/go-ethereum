import FvSsz2.Model.Reader

/-! `binaryRoot(0, 65)` panics: `zeroRoots` ends at depth 64. -/

open FvSsz2.Model

#eval ((⟨[], 0, 0⟩ : Reader).binaryRoot hashPairs 0 65).isNone
