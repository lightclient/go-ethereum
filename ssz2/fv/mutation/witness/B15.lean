import FvSsz2.Model.Value

/-! `NewList(Kind(9), 4).Value()`: `ErrIllegalType`, because there is no such kind. -/

open FvSsz2.Model

#eval (NewList 9 4).Value.map Value.Err
