import FvSsz2.Model.Value

/-! `Container(Uint8(256), Value{}).Err()`: `ErrRange`, the first error of the two. -/

open FvSsz2.Model

#eval (Container [Uint8 256, Value.zero]).map Value.Err
