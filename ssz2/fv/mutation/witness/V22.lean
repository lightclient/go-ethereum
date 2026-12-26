import FvSsz2.Model.Value

/-! The last element that a `ProgressiveList` takes, after `2 ^ 64 - 2` others: the count is set
directly. There is no error. -/

open FvSsz2.Model

#eval ({ NewProgressiveList kindBool with count := 0xfffffffffffffffe }.Append (Bool_ true)).map
  Sequence.err
