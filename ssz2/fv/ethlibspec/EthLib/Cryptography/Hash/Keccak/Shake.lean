module

public import EthLib.Cryptography.Hash.Keccak.State

/-!
# `Hash.Keccak.Shake`

The extendable-output function SHAKE256 of [FIPS 202][fips202] §6.2.

It is the Keccak sponge of Keccak-256, with the suffix `1111` and an output of any length.

It is not intended to be constant-time.

[fips202]: https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Keccak

/-- The squeezing phase of FIPS 202 §4, Algorithm 8, steps 8 to 10, a byte at a time.

It appends `n` bytes to `out`, from byte `p` of the current block on.

A block is the first `rate` bytes of the state; it assumes `0 < rate ≤ 200` and `p < rate`. -/
def Internal.squeezeBytes (f : State → State) (rate : Nat) :
    Nat → State → Nat → ByteArray → ByteArray
  | 0, _, _, out => out
  | n + 1, S, p, out =>
    -- Step 8: Z = Z || Trunc_r(S), one byte at a time.
    let out := out.push (S.byte p)
    -- The block goes on while it has bytes left.
    if p + 1 < rate then squeezeBytes f rate n S (p + 1) out
    -- Step 9: once Z holds all the bytes asked for, return it, with no further call of f.
    else if n = 0 then out
    -- Step 10: after the last byte of a block, S = f(S), then step 8 from byte 0 of f(S).
    else squeezeBytes f rate n (f S) 0 out

/-- SHAKE256 of a byte string, with `length` bytes of output, as in FIPS 202 §6.2.

The output has `d = 8 * length` bits, and `SHAKE256(M, d) = KECCAK[512](M || 1111, d)`.

So the capacity is `c = 512` bits and the rate is `r = 1088` bits, as for Keccak-256. -/
def shake256 (msg : ByteArray) (length : Nat) : ByteArray :=
  -- KECCAK[c](N, d) = SPONGE[KECCAK-p[1600, 24], pad10*1, 1600 - c](N, d), with N = M || 1111.
  --
  -- Algorithm 8, steps 1 to 6: absorb M at r = 136 bytes.
  --
  -- The suffix byte 0x1F holds the bits 1111, then the first 1 bit of pad10*1.
  let S := Id.run (Internal.spongeAbsorb (fun S => pure (keccakF S)) RATE_256 0x1F msg.size
    (Internal.laneAt msg))
  -- Steps 7 to 10: Z starts empty, and its bytes come from byte 0 of the first block on.
  Internal.squeezeBytes keccakF RATE_256 length S 0 (ByteArray.emptyWithCapacity length)

end EthLib.Cryptography.Hash.Keccak
