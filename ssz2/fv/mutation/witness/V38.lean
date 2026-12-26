import FvSsz2.Model.Value

/-! `Value()` of a progressive container that counts no field for its active position, which
`NewProgressiveContainer` does not return: `fields[0]` panics. -/

open FvSsz2.Model

#eval ((⟨Root.zero.set 0 1, 1, 0⟩ : ProgressiveContainer).Value []).isNone
