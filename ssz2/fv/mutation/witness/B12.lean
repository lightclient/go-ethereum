import FvSsz2.Claims

/-! A `List[uint8, 4]` with a boolean as its element: `ErrElementType`. -/

open FvSsz2.Model

#eval (FvSsz2.Claims.sequenceValue (NewList kindUint8 4) [Bool_ true]).map Value.Err
