import FvSsz2.Model.Tree

/-!
# `Proofs.Trees.Stack`: what the first slots of the stack of a tree hold

`tree.stack` is an array of 64 or 96 slots, of which the first `tree.nodes` are in use.
`StackIs stack nodes` says that the first slots hold the nodes of a list. The slots after them can
hold anything.
-/

namespace FvSsz2.Proofs.Trees

open Model (getInt)

variable {α : Type}

/-- The first slots of the stack hold the nodes of the list, in its order. -/
def StackIs (stack : Array α) (nodes : List α) : Prop :=
  ∀ i, i < nodes.length → stack[i]? = nodes[i]?

/-- Every stack starts with no nodes. -/
theorem StackIs.nil (stack : Array α) : StackIs stack [] :=
  fun i h => absurd h (Nat.not_lt_zero i)

/-- The nodes fit into the stack. -/
theorem StackIs.length_le {stack : Array α} {nodes : List α} (h : StackIs stack nodes) :
    nodes.length ≤ stack.size := by
  apply Decidable.byContradiction
  intro lt
  have eq := h stack.size (by omega)
  rw [Array.getElem?_eq_none (Nat.le_refl _), List.getElem?_eq_getElem (by omega)] at eq
  cases eq

/-- A stack that starts with a list starts with the first part of it. -/
theorem StackIs.left {stack : Array α} {nodes more : List α} (h : StackIs stack (nodes ++ more)) :
    StackIs stack nodes := fun i lt => by
  rw [h i (by rw [List.length_append]; omega), List.getElem?_append_left lt]

/-- The slot after the first part of the list holds the node after it. -/
theorem StackIs.get {stack : Array α} {nodes more : List α} {x : α}
    (h : StackIs stack (nodes ++ x :: more)) : stack[nodes.length]? = some x := by
  rw [h nodes.length (by rw [List.length_append, List.length_cons]; omega),
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]

/-- Writing to the slot after the nodes puts one more node on the stack. -/
theorem StackIs.push {stack : Array α} {nodes : List α} (h : StackIs stack nodes)
    (room : nodes.length < stack.size) (x : α) :
    StackIs (stack.setIfInBounds nodes.length x) (nodes ++ [x]) := by
  intro i lt
  rw [List.length_append, List.length_singleton] at lt
  rw [Array.getElem?_setIfInBounds]
  by_cases eq : nodes.length = i
  · subst eq
    rw [ite_eq_left rfl, ite_eq_left room, List.getElem?_concat_length]
  · rw [ite_eq_right eq, h i (by omega), List.getElem?_append_left (by omega)]

/-- The first slots of the stack, as a list. -/
theorem StackIs.take {stack : Array α} {nodes : List α} (h : StackIs stack nodes) :
    stack.toList.take nodes.length = nodes := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take]
  split
  · rw [Array.getElem?_toList]
    exact h i (by assumption)
  · rw [List.getElem?_eq_none (by omega)]

/-- `stack[i]` for an index that is not negative. -/
theorem getInt_natCast (stack : Array α) (i : Nat) : getInt stack (i : Int) = stack[i]? := by
  unfold getInt
  rw [ite_eq_right (by omega), Int.toNat_natCast]

end FvSsz2.Proofs.Trees
