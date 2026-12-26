import FvSsz2.Model.Reader

/-! `blockRoot(1, 66)` pads at level 65, for which the table has no entry: it panics. The largest depth
that a caller asks for is 6. -/

open FvSsz2.Model

#eval ((⟨[], 0, 0⟩ : Reader).blockRoot hashPairs 1 66).isNone
