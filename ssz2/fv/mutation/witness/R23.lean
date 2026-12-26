import FvSsz2.Model.Reader

/-! `next` for one part of a single byte: the reader is at the end of the parts then, index 1. Go panics
for the mutant, because there is no part 1. -/

open FvSsz2.Model

#eval ((⟨[[7]], 0, 0⟩ : Reader).next Root.zero).map fun x => x.1.index
