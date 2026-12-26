module

/-!
# `Base.Nat`

The quotient of natural numbers rounded up, which Lean core does not define.

Mathlib writes the same quotient `a ⌈/⌉ b`, and this module defines it without Mathlib.

The specifications write it `ceil(a / b)`: the fewest blocks of `b` that cover `a`.

For example, 33 bytes fill 2 words of 32 bytes, since the 33rd byte starts a second word.
-/

@[expose] public section

/-- The quotient `ceil(a / b)`: the fewest blocks of `b` that cover `a`, and `0` when `b = 0`. -/
def Nat.ceilDiv (a b : Nat) : Nat := (a + b - 1) / b
