import FvSsz2.Model.Avx2

/-! Tests of the model of the AVX2 kernel against the scalar permutation. Not theorems. -/

open FvSsz2.Model

namespace FvSsz2.Tests.Avx2

/-- A deterministic stream of 64-bit numbers. -/
def rnd (seed : Nat) : UInt64 :=
  UInt64.ofNat ((seed * 6364136223846793005 + 1442695040888963407) % 2 ^ 64 ^^^ (seed * 0x9E3779B97F4A7C15 / 2 ^ 13))

def state4 (seed : Nat) : Lanes4 :=
  Vector.ofFn fun i : Fin 25 => Vector.ofFn fun j : Fin 4 => rnd (seed + 100 * i.val + 7 * j.val + 1)

def column (a : Lanes4) (j : Fin 4) : Lanes := Vector.ofFn fun i : Fin 25 => a[i][j]

def agrees (seed : Nat) : Bool :=
  let a := state4 seed
  let out := keccakF1600x4 a roundConstants
  (List.finRange 4).all fun j => column out j == f1600 (column a j)

#guard agrees 1
#guard agrees 2
#guard agrees 12345

def nodes (seed n : Nat) : Array Root :=
  (Array.range n).map fun k => Root.ofList ((List.range 40).map fun i => (rnd (seed + 41 * k + i)).toUInt8)

def pairsAgree (seed size n : Nat) : Bool :=
  hashPairsAvx2 true (nodes seed size) n == hashPairs (nodes seed size) n &&
    hashPairsAvx2 false (nodes seed size) n == hashPairs (nodes seed size) n

#guard (List.range 33).all fun n => pairsAgree 7 64 n
#guard pairsAgree 9 9 4
#guard hashPairsAvx2 true (nodes 1 7) 4 == none && hashPairs (nodes 1 7) 4 == none

end FvSsz2.Tests.Avx2
