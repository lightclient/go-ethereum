import FvSsz2.Model.Value

/-! The loop of `NewProgressiveContainer` at position 320: `c.active[40]` panics. The check before the
loop rejects a string that is that long. -/

open FvSsz2.Model

#eval (newProgressiveContainerLoop (List.replicate 321 0x31) 1 320 ⟨Root.zero, 321, 0⟩).isNone
