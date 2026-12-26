import FvSsz2.Model.Value

/-! `Value()` of a progressive container of length 321, which `NewProgressiveContainer` does not return:
`c.active[40]` panics. -/

open FvSsz2.Model

#eval ((⟨Root.zero, 321, 0⟩ : ProgressiveContainer).Value []).isNone
