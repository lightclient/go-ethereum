import FvSsz2.Model.Basic

/-! `copy(root[:], []byte{1, 2})` leaves the other 38 bytes as they are. -/

open FvSsz2.Model

#eval (Root.copyAt (Vector.replicate 40 7) 0 [1, 2]).toList
