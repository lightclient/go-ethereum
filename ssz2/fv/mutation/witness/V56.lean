import FvSsz2.Model.Value

/-! Element `2 ^ 63` of a `Vector` of composite values. The state after `2 ^ 63 - 1` elements is
built from the roots of zeroed trees of depths 62 to 0. `Append` does not panic. -/

open FvSsz2.Model

def fill (t : Tree Root) : Option (Tree Root) :=
  (List.range 63).reverse.foldlM (fun t d => t.add rootEnv Root.zero d) t

#eval
  let s := NewVector kindComposite 0xffffffffffffffff
  (fill s.tree).map fun t =>
    ({ s with tree := t, count := t.count }.Append (composite Root.zero)).isNone
