import FvSsz2.Model.Value

/-! `ByteList(1, []byte{1, 2}).Err()`: `ErrLimit`. -/

open FvSsz2.Model

#eval (ByteList hashPairs 1 [[1, 2]]).map Value.Err
