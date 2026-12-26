module

public import EthLib.Cryptography.Hash.Keccak

/-!
# `Hash.Keccak.State`

The Keccak-f[1600] state read and built by lane index, read by bit index, and added lane by lane.

The indices are those of FIPS 202 §3.1.2 and §3.1.3.

Lane `(x, y)` has the index `x + 5y`.

Bit `64i + z` of the state string is bit `z` of lane `i`.
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Keccak

/-- The index `x + 5y` of lane `(x, y)`, FIPS 202 §3.1.2. -/
def laneIndex (x y : Fin 5) : Fin 25 :=
  ⟨x.val + 5 * y.val, by omega⟩

/-- Lane `i` of the state, the field with the number `i`, or zero when `i` is 25 or more. -/
def State.getD (A : State) : Nat → UInt64
  | 0 => A.a0
  | 1 => A.a1
  | 2 => A.a2
  | 3 => A.a3
  | 4 => A.a4
  | 5 => A.a5
  | 6 => A.a6
  | 7 => A.a7
  | 8 => A.a8
  | 9 => A.a9
  | 10 => A.a10
  | 11 => A.a11
  | 12 => A.a12
  | 13 => A.a13
  | 14 => A.a14
  | 15 => A.a15
  | 16 => A.a16
  | 17 => A.a17
  | 18 => A.a18
  | 19 => A.a19
  | 20 => A.a20
  | 21 => A.a21
  | 22 => A.a22
  | 23 => A.a23
  | 24 => A.a24
  | _ => 0

/-- Lane `i` of the state: the field with the number `i`. -/
def State.get (A : State) (i : Fin 25) : UInt64 :=
  A.getD i.val

/-- The state whose lane `i` is `f i`. -/
def State.ofFn (f : Fin 25 → UInt64) : State :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12, f 13, f 14, f 15, f 16,
    f 17, f 18, f 19, f 20, f 21, f 22, f 23, f 24⟩

/-- Bit `j` of the state string `S`, FIPS 202 §3.1.3: bit `j mod 64` of lane `j / 64`.

Bit `z` of a lane is bit `z` of its word, from the least significant bit. -/
def State.bit (A : State) (j : Fin 1600) : Bool :=
  (A.get ⟨j.val / 64, by omega⟩).toBitVec.getLsbD (j.val % 64)

/-- Byte `p` of the state string, for `p < 200`, FIPS 202 §3.1.3 and Appendix B.1.

It is byte `p mod 8` of lane `p / 8`, least significant first. -/
@[inline] def State.byte (A : State) (p : Nat) : UInt8 :=
  -- Byte p mod 8 of a lane is its bits 8 (p mod 8) to 8 (p mod 8) + 7.
  (A.getD (p / 8) >>> (8 * (p % 8)).toUInt64).toUInt8

/-- The state with its first `k` lanes replaced by `M` and the other lanes kept.

Overwriting known lanes is XORing in their difference, as in [the duplex][duplex], §6.2.

For `k` up to 17 at the rate of Keccak-256, only lanes of the rate change.

[duplex]: https://keccak.team/files/SpongeDuplex.pdf
-/
def State.overwrite (A : State) (k : Nat) (M : Fin k → UInt64) : State :=
  State.ofFn fun i => if h : i.val < k then M ⟨i.val, h⟩ else A.get i

/-- The index `64(x + 5y) + z` of bit `A[x, y, z]` in the state string, FIPS 202 §3.1.2. -/
def bitIndex (x y : Fin 5) (z : Fin 64) : Fin 1600 :=
  ⟨64 * (laneIndex x y).val + z.val, by have := (laneIndex x y).isLt; omega⟩

/-- The lanewise XOR of two states: the sum of the two in `GF(2)^1600`. -/
instance : XorOp State :=
  ⟨fun A B => State.ofFn fun i => A.get i ^^^ B.get i⟩

end EthLib.Cryptography.Hash.Keccak
