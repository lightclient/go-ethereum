import FvSsz2.Model.Reader

/-! `blockRoot(65, 0)` panics: the buffer has 64 nodes. No caller asks for more. With a larger depth, the
second loop panics for the same number of chunks. -/

open FvSsz2.Model

#eval ((⟨[], 0, 0⟩ : Reader).blockRoot hashPairs 65 0).isNone
