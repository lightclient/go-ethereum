import FvSsz2.Model.Value

/-! `Union{}.Value(1, Uint64(5)).Err()`: `ErrSelector`, as the comment on `ErrIllegalType` says. -/

open FvSsz2.Model

#eval (UnionType.zero.Value 1 (Uint64 5)).Err
