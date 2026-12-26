import FvSsz2.Model.Value

/-! Element 15,372,286,728,091,293,013 of a `ProgressiveList` of composite values, which needs the
last slot of the stack (`Trees.liveSlots_eq_95`): 32 complete trees and `2 ^ 63 - 1` chunks are
before it. `Append` does not panic. -/

open FvSsz2.Model

#eval
  let s := NewProgressiveList kindComposite
  let t := { s.tree with depth := 64, count := 0x7fffffffffffffff, nodes := 32 + 63 }
  ({ s with tree := t, count := 15372286728091293012 }.Append (composite Root.zero)).isNone
