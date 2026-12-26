import FvSsz2.Model.Value

/-! `totalLen(2, [][]struct{}{{{}}, {{}, {}}})` returns 0 and `ErrLimit`. No caller looks at the
number. -/

open FvSsz2.Model

#eval totalLen 2 [[()], [(), ()]]
