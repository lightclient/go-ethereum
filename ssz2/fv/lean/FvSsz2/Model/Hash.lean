import EthLib.Cryptography.Hash.Keccak
import FvSsz2.Model.Basic

/-!
# `Model.Hash`: transcription of `ssz2/hash.go` and `ssz2/hash_generic.go`

`keccak.F1600`, of package `crypto/keccak`, is not transcribed. Its model `f1600` is *defined* as
the permutation Keccak-f[1600] of the specification. That `crypto/keccak` computes it is an
assumption of everything that is proved about the models (`docs/HUMAN-REVIEW.md`).
-/

namespace FvSsz2.Model

open EthLib.Cryptography.Hash.Keccak (State keccakF)

/-- `[25]uint64`: a Keccak state, lane `(x, y)` at index `x + 5 * y`. -/
abbrev Lanes := Vector UInt64 25

/-- The state of the specification that has the same lanes. -/
def Lanes.toState (a : Lanes) : State :=
  ⟨a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12], a[13], a[14],
    a[15], a[16], a[17], a[18], a[19], a[20], a[21], a[22], a[23], a[24]⟩

/-- The lanes of a state of the specification. -/
def Lanes.ofState (S : State) : Lanes :=
  #v[S.a0, S.a1, S.a2, S.a3, S.a4, S.a5, S.a6, S.a7, S.a8, S.a9, S.a10, S.a11, S.a12, S.a13,
    S.a14, S.a15, S.a16, S.a17, S.a18, S.a19, S.a20, S.a21, S.a22, S.a23, S.a24]

/-- `keccak.F1600(a)` (crypto/keccak/sha3.go:99), which "applies the Keccak-f[1600] permutation to
a state of 25 lanes, where lane (x, y) is a[x+5*y]". **Assumed**, not transcribed. -/
def f1600 (a : Lanes) : Lanes :=
  Lanes.ofState (keccakF a.toState)

/-- `blockSize` (hash.go:32): the rate of SHAKE256 in bytes. -/
def blockSize : Nat := 136

/-- `padFirst` (hash.go:36). -/
def padFirst : UInt8 := 0x1f

/-- `padLast` (hash.go:37). -/
def padLast : UInt8 := 0x80

/-- hash.go:55 `func hash(dst, left, right *Root)`: the value that `*dst` gets.

`dst` may be `left` or `right`: the function reads both of them into `a` before it writes `dst`. -/
def hash (left right : Root) : Root :=
  -- var a [25]uint64
  let a : Lanes := Vector.replicate 25 0
  -- a[j] = binary.LittleEndian.Uint64(left[8*j:]), for j = 0..4
  let a := a.set 0 (left.lane 0)
  let a := a.set 1 (left.lane 1)
  let a := a.set 2 (left.lane 2)
  let a := a.set 3 (left.lane 3)
  let a := a.set 4 (left.lane 4)
  -- a[5+j] = binary.LittleEndian.Uint64(right[8*j:]), for j = 0..4
  let a := a.set 5 (right.lane 0)
  let a := a.set 6 (right.lane 1)
  let a := a.set 7 (right.lane 2)
  let a := a.set 8 (right.lane 3)
  let a := a.set 9 (right.lane 4)
  -- a[10] = padFirst
  let a := a.set 10 padFirst.toUInt64
  -- a[16] = padLast << 56
  let a := a.set 16 (padLast.toUInt64 <<< 56)
  -- keccak.F1600(&a)
  let a := f1600 a
  -- binary.LittleEndian.PutUint64(dst[8*j:], a[j]), for j = 0..4
  Root.ofLanes a[0] a[1] a[2] a[3] a[4]

/-- hash.go:81 `func shake256(data []byte) (out Root)`. It panics for data of a block or more:
`block[copy(block[:], data)]` is then `block[136]`. -/
def shake256 (data : List UInt8) : Option Root :=
  if blockSize ≤ data.length then none
  else
    -- block[copy(block[:], data)] = padFirst
    let block := data ++ [padFirst] ++ List.replicate (blockSize - data.length - 1) 0
    -- block[blockSize-1] |= padLast
    let block := block.set (blockSize - 1) (block.getD (blockSize - 1) 0 ||| padLast)
    -- for i := range blockSize / 8 { a[i] = binary.LittleEndian.Uint64(block[8*i:]) }
    let a : Lanes := Vector.ofFn fun i =>
      if i.val < blockSize / 8 then le64At block (8 * i.val) else 0
    -- keccak.F1600(&a)
    let a := f1600 a
    -- for i := range chunkSize / 8 { binary.LittleEndian.PutUint64(out[8*i:], a[i]) }
    some (Root.ofLanes a[0] a[1] a[2] a[3] a[4])

/-- hash.go:46 `var zeroRoots`: `roots[0]` is zero, and `roots[i+1]` is `hash(roots[i], roots[i])`
for `i = 0` to `63`. -/
def zeroRoots : Vector Root 65 :=
  Vector.ofFn fun i => go i.val Root.zero
where
  /-- `roots[n]`, given `roots[0]`. -/
  go : Nat → Root → Root
    | 0, root => root
    | n + 1, root => go n (hash root root)

/-- What a tree needs to know about its nodes: the function `hash`, the zero value of a node, and
the table `zeroRoots`. The models of `tree[S]` are generic in it, so that what is proved about
them does not depend on the hash function. -/
structure Env (α : Type) where
  /-- `hash(dst, left, right)` (hash.go:55), as the value that `*dst` gets. -/
  hash : α → α → α
  /-- The zero value `Root{}`. -/
  zero : α
  /-- `zeroRoots` (hash.go:46). -/
  zeroRoots : Vector α 65

/-- The nodes of package `ssz2`. -/
def rootEnv : Env Root :=
  { hash := hash, zero := Root.zero, zeroRoots := zeroRoots }

/-- hash_generic.go:23 `func hashPairs(dst, src []Root)`, for the only call of the package,
`hashPairs(nodes[:n], nodes[:2*n])` (tree.go:198), where `dst` is the start of `src`: the new
contents of `nodes`. The caller has checked `2 * n ≤ len(nodes)`.

Iteration `i` reads `nodes[2*i]` and `nodes[2*i+1]` after the iterations before it have written
`nodes[0]` to `nodes[i-1]`. -/
def hashPairsGeneric {α : Type} (env : Env α) (nodes : Array α) (n : Nat) : Option (Array α) :=
  go n 0 nodes
where
  /-- `for i := range dst { hash(&dst[i], &src[2*i], &src[2*i+1]) }`, from `i` on, with `todo`
  iterations left. -/
  go : Nat → Nat → Array α → Option (Array α)
    | 0, _, nodes => some nodes
    | todo + 1, i, nodes => do
      let left ← nodes[2 * i]?
      let right ← nodes[2 * i + 1]?
      if nodes.size ≤ i then none
      else go todo (i + 1) (nodes.setIfInBounds i (env.hash left right))

end FvSsz2.Model
