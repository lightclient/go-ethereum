import FvSsz2.Model.Reader

/-!
# `Model.Avx2`: transcription of `ssz2/hash_amd64.go` and `ssz2/hash_amd64.s`

`keccakF1600x4` is written in assembly (158 lines, AVX2). Its model follows the macros of the
source one by one. A YMM register is a vector of four 64-bit lanes, and every instruction of the
macros works on the four lanes independently.

The Go assembler writes the destination last: `VPANDN c, b, e` sets `e` to `^b & c`.
-/

namespace FvSsz2.Model

/-- A YMM register as four 64-bit lanes: lane `j` belongs to state `j`. -/
abbrev Ymm := Vector UInt64 4

/-- `[25][4]uint64`: "Lane i of state j is a[i][j]" (hash_amd64.go:39). -/
abbrev Lanes4 := Vector Ymm 25

/-- `VPXOR b, a, dst`. -/
def vpxor (a b : Ymm) : Ymm := Vector.zipWith (· ^^^ ·) a b

/-- `VPOR b, a, dst`. -/
def vpor (a b : Ymm) : Ymm := Vector.zipWith (· ||| ·) a b

/-- `VPANDN c, b, dst`: `^b & c`. -/
def vpandn (b c : Ymm) : Ymm := Vector.zipWith (fun b c => ~~~b &&& c) b c

/-- `VPADDQ b, a, dst`. -/
def vpaddq (a b : Ymm) : Ymm := Vector.zipWith (· + ·) a b

/-- `VPSLLQ $n, a, dst`, for `n < 64`. -/
def vpsllq (n : UInt64) (a : Ymm) : Ymm := a.map (· <<< n)

/-- `VPSRLQ $n, a, dst`, for `n < 64`. -/
def vpsrlq (n : UInt64) (a : Ymm) : Ymm := a.map (· >>> n)

/-- `VPBROADCASTQ m64, dst`. -/
def vpbroadcastq (x : UInt64) : Ymm := Vector.replicate 4 x

/-- `roundConstants` (hash_amd64.go:30): "the constants of the iota step of Keccak-f[1600]". -/
def roundConstants : Vector UInt64 24 :=
  #v[0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
    0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- `PARITY(in, x, C)` (hash_amd64.s:46): "sets C to the parity of column x". -/
def x4Parity (a : Lanes4) (x : Fin 5) : Ymm :=
  -- VMOVDQU (32*(x+0))(in), C; VPXOR (32*(x+5))(in), C, C; ... ; VPXOR (32*(x+20))(in), C, C
  vpxor (vpxor (vpxor (vpxor a[x.val] a[x.val + 5]) a[x.val + 10]) a[x.val + 15]) a[x.val + 20]

/-- `THETA(left, right, D)` (hash_amd64.s:54): "sets D to left ^ rotl(right, 1)". -/
def x4Theta (left right : Ymm) : Ymm :=
  -- VPADDQ right, right, TMP; VPSRLQ $63, right, D; VPOR TMP, D, D; VPXOR left, D, D
  let tmp := vpaddq right right
  let d := vpsrlq 63 right
  let d := vpor d tmp
  vpxor d left

/-- `LANE(in, i, D, n, B)` (hash_amd64.s:61): "sets B to rotl(in[i] ^ D, n)". -/
def x4Lane (a : Lanes4) (i : Fin 25) (d : Ymm) (n : UInt64) : Ymm :=
  -- VPXOR (32*i)(in), D, B; VPSLLQ $n, B, TMP; VPSRLQ $(64-n), B, B; VPOR TMP, B, B
  let b := vpxor d a[i]
  let tmp := vpsllq n b
  let b := vpsrlq (64 - n) b
  vpor b tmp

/-- `CHI(out, i, Ba, Bb, Bc, E)` (hash_amd64.s:68): "sets E and out[i] to Ba ^ (^Bb & Bc)". -/
def x4Chi (ba bb bc : Ymm) : Ymm :=
  -- VPANDN Bc, Bb, E; VPXOR Ba, E, E; VMOVDQU E, (32*(i))(out)
  vpxor (vpandn bb bc) ba

/-- The parities `C0` to `C4` of the columns. -/
abbrev Parity := Vector Ymm 5

/-- `ROW(out, i)` (hash_amd64.s:74): "applies chi to a row other than the first one, and adds it
to the parity". The row is `B0` to `B4`, and it goes to `out[i]` to `out[i+4]`. -/
def x4Row (out : Lanes4) (c : Parity) (i : Nat) (h : i + 4 < 25) (b : Vector Ymm 5) :
    Lanes4 × Parity :=
  -- CHI(out, i+0, B0, B1, B2, TMP); VPXOR TMP, C0, C0; ...; CHI(out, i+4, B4, B0, B1, TMP); VPXOR TMP, C4, C4
  let e0 := x4Chi b[0] b[1] b[2]
  let e1 := x4Chi b[1] b[2] b[3]
  let e2 := x4Chi b[2] b[3] b[4]
  let e3 := x4Chi b[3] b[4] b[0]
  let e4 := x4Chi b[4] b[0] b[1]
  let out := ((((out.set i e0).set (i + 1) e1).set (i + 2) e2).set (i + 3) e3).set (i + 4) e4
  (out, #v[vpxor c[0] e0, vpxor c[1] e1, vpxor c[2] e2, vpxor c[3] e3, vpxor c[4] e4])

/-- `ROUND(in, out, rc)` (hash_amd64.s:87): "computes out from in. It expects the parity of in, and
leaves that of out." It returns `out` and the parity. All 25 lanes of `out` are written. -/
def x4Round (inp out : Lanes4) (c : Parity) (rc : UInt64) : Lanes4 × Parity :=
  -- THETA(C4, C1, D0); THETA(C0, C2, D1); THETA(C1, C3, D2); THETA(C2, C4, D3); THETA(C3, C0, D4)
  let d0 := x4Theta c[4] c[1]
  let d1 := x4Theta c[0] c[2]
  let d2 := x4Theta c[1] c[3]
  let d3 := x4Theta c[2] c[4]
  let d4 := x4Theta c[3] c[0]
  -- VPXOR (in), D0, B0; LANE(in, 6, D1, 44, B1); LANE(in, 12, D2, 43, B2); LANE(in, 18, D3, 21, B3);
  -- LANE(in, 24, D4, 14, B4)
  let b0 := vpxor d0 inp[0]
  let b1 := x4Lane inp 6 d1 44
  let b2 := x4Lane inp 12 d2 43
  let b3 := x4Lane inp 18 d3 21
  let b4 := x4Lane inp 24 d4 14
  -- CHI(out, 0, B0, B1, B2, C0); CHI(out, 1, B1, B2, B3, C1); CHI(out, 2, B2, B3, B4, C2);
  -- CHI(out, 3, B3, B4, B0, C3); CHI(out, 4, B4, B0, B1, C4)
  let c0 := x4Chi b0 b1 b2
  let c1 := x4Chi b1 b2 b3
  let c2 := x4Chi b2 b3 b4
  let c3 := x4Chi b3 b4 b0
  let c4 := x4Chi b4 b0 b1
  -- VPBROADCASTQ rc, TMP; VPXOR TMP, C0, C0; VMOVDQU C0, (out)
  let c0 := vpxor c0 (vpbroadcastq rc)
  let out := ((((out.set 0 c0).set 1 c1).set 2 c2).set 3 c3).set 4 c4
  let c : Parity := #v[c0, c1, c2, c3, c4]
  -- LANE(in, 3, D3, 28, B0); LANE(in, 9, D4, 20, B1); LANE(in, 10, D0, 3, B2);
  -- LANE(in, 16, D1, 45, B3); LANE(in, 22, D2, 61, B4); ROW(out, 5)
  let (out, c) := x4Row out c 5 (by decide)
    #v[x4Lane inp 3 d3 28, x4Lane inp 9 d4 20, x4Lane inp 10 d0 3, x4Lane inp 16 d1 45,
      x4Lane inp 22 d2 61]
  -- LANE(in, 1, D1, 1, B0); LANE(in, 7, D2, 6, B1); LANE(in, 13, D3, 25, B2);
  -- LANE(in, 19, D4, 8, B3); LANE(in, 20, D0, 18, B4); ROW(out, 10)
  let (out, c) := x4Row out c 10 (by decide)
    #v[x4Lane inp 1 d1 1, x4Lane inp 7 d2 6, x4Lane inp 13 d3 25, x4Lane inp 19 d4 8,
      x4Lane inp 20 d0 18]
  -- LANE(in, 4, D4, 27, B0); LANE(in, 5, D0, 36, B1); LANE(in, 11, D1, 10, B2);
  -- LANE(in, 17, D2, 15, B3); LANE(in, 23, D3, 56, B4); ROW(out, 15)
  let (out, c) := x4Row out c 15 (by decide)
    #v[x4Lane inp 4 d4 27, x4Lane inp 5 d0 36, x4Lane inp 11 d1 10, x4Lane inp 17 d2 15,
      x4Lane inp 23 d3 56]
  -- LANE(in, 2, D2, 62, B0); LANE(in, 8, D3, 55, B1); LANE(in, 14, D4, 39, B2);
  -- LANE(in, 15, D0, 41, B3); LANE(in, 21, D1, 2, B4); ROW(out, 20)
  x4Row out c 20 (by decide)
    #v[x4Lane inp 2 d2 62, x4Lane inp 8 d3 55, x4Lane inp 14 d4 39, x4Lane inp 15 d0 41,
      x4Lane inp 21 d1 2]

/-- The loop of `keccakF1600x4` (hash_amd64.s:150-155), with `todo` iterations left, the first of
which uses the round constants `rc[2*k]` and `rc[2*k+1]`:

    loop:
        ROUND(SI, DI, (BX))
        ROUND(DI, SI, 8(BX))
        ADDQ $16, BX
        DECQ CX
        JNE  loop

`a` is the state at `SI`, `tmp` the 800 bytes of the frame at `DI`. -/
def x4Loop (rc : Vector UInt64 24) : Nat → Nat → Lanes4 → Lanes4 → Parity → Lanes4
  | 0, _, a, _, _ => a
  | todo + 1, k, a, tmp, c =>
    let (tmp, c) := x4Round a tmp c (rc.toArray.getD (2 * k) 0)
    let (a, c) := x4Round tmp a c (rc.toArray.getD (2 * k + 1) 0)
    x4Loop rc todo (k + 1) a tmp c

/-- hash_amd64.go:42 `func keccakF1600x4(a *[25][4]uint64, rc *[24]uint64)` (hash_amd64.s:138):
the new value of `*a`. "keccakF1600x4 permutes four states." -/
def keccakF1600x4 (a : Lanes4) (rc : Vector UInt64 24) : Lanes4 :=
  -- PARITY(SI, 0, C0); ...; PARITY(SI, 4, C4)
  let c : Parity := #v[x4Parity a 0, x4Parity a 1, x4Parity a 2, x4Parity a 3, x4Parity a 4]
  -- MOVQ $12, CX; the frame is not initialized, and every lane of it is written before it is read
  x4Loop rc 12 0 a (Vector.replicate 25 (Vector.replicate 4 0)) c

/-- `keccakF1600x4` as a processor runs it. All of its instructions that compute are AVX2
instructions, and a processor without AVX2 stops the program at the first of them: that is `none`
here, like a panic. -/
def keccakF1600x4OnCpu (hasAVX2 : Bool) (a : Lanes4) (rc : Vector UInt64 24) : Option Lanes4 :=
  if hasAVX2 then some (keccakF1600x4 a rc) else none

/-- The first inner loop of the AVX2 path of `hashPairs` (hash_amd64.go:53-60), for the `m` pairs
from `nodes[2*d]` on: the value of `a`.

    for i := range n {
        for j := range 5 {
            a[j][i] = binary.LittleEndian.Uint64(src[2*i][8*j:])
            a[5+j][i] = binary.LittleEndian.Uint64(src[2*i+1][8*j:])
        }
        a[10][i] = 0x1f // see hash
        a[16][i] = 1 << 63
    }

`a` starts as zero, and stays zero where the loop does not write. A node outside `nodes` is a
panic. -/
def x4Load (nodes : Array Root) (d m : Nat) : Option Lanes4 := do
  let pairs ← (List.range m).mapM fun i => do
    let left ← nodes[2 * (d + i)]?
    let right ← nodes[2 * (d + i) + 1]?
    pure (left, right)
  some (Vector.ofFn fun lane : Fin 25 => Vector.ofFn fun i : Fin 4 =>
    match pairs[i.val]? with
    | none => 0
    | some (left, right) =>
      if lane.val < 5 then left.lane lane.val
      else if lane.val < 10 then right.lane (lane.val - 5)
      else if lane.val = 10 then 0x1f
      else if lane.val = 16 then (1 : UInt64) <<< 63
      else 0)

/-- The second inner loop of the AVX2 path of `hashPairs` (hash_amd64.go:62-66), for the `m` nodes
from `nodes[d]` on, with `todo` iterations left from `i` on: the new contents of `nodes`.

    for i := range n {
        for j := range 5 {
            binary.LittleEndian.PutUint64(dst[i][8*j:], a[j][i])
        }
    }
-/
def x4Store (a : Lanes4) (d : Nat) : Nat → Nat → Array Root → Option (Array Root)
  | 0, _, nodes => some nodes
  | todo + 1, i, nodes =>
    if nodes.size ≤ d + i then none
    else
      let lane := fun (j : Fin 25) => (a[j].toArray.getD i 0)
      x4Store a d todo (i + 1)
        (nodes.setIfInBounds (d + i) (Root.ofLanes (lane 0) (lane 1) (lane 2) (lane 3) (lane 4)))

/-- The AVX2 loop of `hashPairs` (hash_amd64.go:48-68), with `fuel` checks of its condition left.
`dst` is `nodes[d:n]` and `src` is `nodes[2*d:2*n]`.

    for useAVX2 && len(dst) > 1 {
        var (
            a [25][4]uint64
            n = min(len(dst), 4)
        )
        ...
        keccakF1600x4(&a, &roundConstants)
        ...
        dst, src = dst[n:], src[2*n:]
    }
    for i := range dst {
        hash(&dst[i], &src[2*i], &src[2*i+1])
    }
-/
def hashPairsAvx2Loop (useAVX2 : Bool) (n : Nat) : Nat → Nat → Array Root → Option (Array Root)
  | 0, _, _ => none
  | fuel + 1, d, nodes =>
    if useAVX2 ∧ n - d > 1 then do
      let m := min (n - d) 4
      let a ← x4Load nodes d m
      let a ← keccakF1600x4OnCpu useAVX2 a roundConstants
      let nodes ← x4Store a d m 0 nodes
      -- dst, src = dst[n:], src[2*n:]
      if n < d + m then none else hashPairsAvx2Loop useAVX2 n fuel (d + m) nodes
    else hashPairsGeneric.go rootEnv (n - d) d nodes

/-- hash_amd64.go:46 `func hashPairs(dst, src []Root)`, for the only call of the package,
`hashPairs(nodes[:n], nodes[:2*n])` (tree.go:198): the new contents of `nodes`. `useAVX2` is the
variable of that name (hash_amd64.go:27), `cpu.X86.HasAVX2`: it is also whether the processor has
AVX2, which is why the kernel gets it. -/
def hashPairsAvx2 (useAVX2 : Bool) : HashPairs := fun nodes n =>
  hashPairsAvx2Loop useAVX2 n (n / 4 + 2) 0 nodes

end FvSsz2.Model
