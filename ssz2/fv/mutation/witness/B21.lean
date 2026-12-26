import FvSsz2.Model.Value

/-! `Container(Uint64(1), Value{}).Err()`: `ErrNoValue`, because a field was never set. -/

open FvSsz2.Model

#eval (Container [Uint64 1, Value.zero]).map Value.Err
