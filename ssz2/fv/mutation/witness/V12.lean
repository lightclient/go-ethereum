import FvSsz2.Model.Value

/-! `totalLen(math.MaxUint64, parts)` for a part of 5 elements after parts with `2 ^ 64 - 1`: the
state of its loop is built directly. It fails with `ErrLimit`. -/

open FvSsz2.Model

#eval totalLenFrom 0xffffffffffffffff [List.replicate 5 ()] 0xffffffffffffffff
