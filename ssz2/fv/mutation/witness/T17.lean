import FvSsz2.Model.Tree

/-! The loop without fuel. `binaryRoot` gives it enough for every count. -/

open FvSsz2.Model

#eval Tree.trimLoop (⟨(· + ·), 0, Vector.replicate 65 0⟩ : Env Nat) #[0] 0 0 1
