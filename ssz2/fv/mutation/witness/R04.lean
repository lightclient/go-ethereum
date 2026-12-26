import FvSsz2.Model.Reader

/-! `next` of a reader whose offset is past the end of its part, which no sequence of `next` leads
to: slicing the part panics. -/

open FvSsz2.Model

#eval ((⟨[[1]], 0, 5⟩ : Reader).next Root.zero).isNone
