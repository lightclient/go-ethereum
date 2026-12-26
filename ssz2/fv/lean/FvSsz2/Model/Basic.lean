/-!
# `Model.Basic`: the Go types and operators that the models of `ssz2` share

The modules under `FvSsz2/Model` are transcriptions of the Go source of package `ssz2`
(go-ethereum branch `hegota-devnet-2`, commit `5a467b0c0`), one Lean definition per Go function,
each citing its `file:line`. `docs/MODELS.md` states the conventions. In short:

* `uint64` is `UInt64`, which wraps like Go. `int` is `Nat`, or `Int` where the Go code lets it go
  below zero. No `int` of the package can overflow 64 bits.
* `[40]byte` is `Vector UInt8 40`, `[]byte` is `List UInt8`, a Go array used as a buffer is an
  `Array`, whose size is the length of the Go array.
* A function that can panic returns an `Option`, and `none` is a panic.
* A function that writes through a pointer returns the new value.
-/

namespace FvSsz2.Model

/-- `chunkSize` (hash.go:27): `BYTES_PER_CHUNK` of `Hasher.shake256_320`. -/
def chunkSize : Nat := 40

/-- `bitsPerChunk` (hash.go:28). -/
def bitsPerChunk : Nat := 8 * chunkSize

/-- `Root` (hash.go:42): `type Root [40]byte`. -/
abbrev Root := Vector UInt8 40

/-- The zero value `Root{}`. -/
def Root.zero : Root := Vector.replicate 40 0

/-! ## Go operators on `uint64` -/

/-- Go `x >> n` for a `uint64` `x` and a count `n ≥ 0`: zero for `n ≥ 64`. -/
def shr (x : UInt64) (n : Nat) : UInt64 :=
  if n < 64 then x >>> n.toUInt64 else 0

/-- Go `x << n` for a `uint64` `x` and a count `n ≥ 0`: zero for `n ≥ 64`. -/
def shl (x : UInt64) (n : Nat) : UInt64 :=
  if n < 64 then x <<< n.toUInt64 else 0

/-- `bits.TrailingZeros64(x)`: the number of trailing zero bits of `x`, and 64 for zero. -/
def trailingZeros64 (x : UInt64) : Nat :=
  go 64 x 0
where
  /-- At most `fuel` more bits are looked at. -/
  go : Nat → UInt64 → Nat → Nat
    | 0, _, n => n
    | fuel + 1, x, n => if x &&& 1 == 1 then n else go fuel (x >>> 1) (n + 1)

/-- `bits.Len64(x)`: the number of bits needed to represent `x`, and 0 for zero. -/
def len64 (x : UInt64) : Nat :=
  go 64 x 0
where
  /-- At most `fuel` more bits are looked at. -/
  go : Nat → UInt64 → Nat → Nat
    | 0, _, n => n
    | fuel + 1, x, n => if x == 0 then n else go fuel (x >>> 1) (n + 1)

/-! ## `encoding/binary.LittleEndian` -/

/-- `binary.LittleEndian.Uint64(b)` for the 8 bytes `b0` to `b7`. -/
def le64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  b0.toUInt64 ||| b1.toUInt64 <<< 8 ||| b2.toUInt64 <<< 16 ||| b3.toUInt64 <<< 24 |||
    b4.toUInt64 <<< 32 ||| b5.toUInt64 <<< 40 ||| b6.toUInt64 <<< 48 ||| b7.toUInt64 <<< 56

/-- The 8 bytes that `binary.LittleEndian.PutUint64(b, x)` writes. -/
def le64Bytes (x : UInt64) : List UInt8 :=
  [x.toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8, (x >>> 24).toUInt8,
    (x >>> 32).toUInt8, (x >>> 40).toUInt8, (x >>> 48).toUInt8, (x >>> 56).toUInt8]

/-- `binary.LittleEndian.Uint64(b[off:])` for a list, with zero for a byte past the end. The
callers read inside the list. -/
def le64At (b : List UInt8) (off : Nat) : UInt64 :=
  le64 (b.getD off 0) (b.getD (off + 1) 0) (b.getD (off + 2) 0) (b.getD (off + 3) 0)
    (b.getD (off + 4) 0) (b.getD (off + 5) 0) (b.getD (off + 6) 0) (b.getD (off + 7) 0)

/-- `binary.LittleEndian.Uint64(r[8*j:])` for a root `r` and `j < 5`. -/
def Root.lane (r : Root) (j : Nat) : UInt64 :=
  le64At r.toList (8 * j)

/-- The root whose bytes are the first 40 of the list, with zero for a missing byte. -/
def Root.ofList (b : List UInt8) : Root :=
  Vector.ofFn fun i => b.getD i.val 0

/-- The root that holds the five lanes, little-endian: what `PutUint64(dst[8*j:], a_j)` writes
for `j = 0` to `4`. -/
def Root.ofLanes (a0 a1 a2 a3 a4 : UInt64) : Root :=
  Root.ofList (le64Bytes a0 ++ le64Bytes a1 ++ le64Bytes a2 ++ le64Bytes a3 ++ le64Bytes a4)

/-- `copy(dst[at:], src)` into a root: the bytes of `src` that fit, from index `at` on. The
number of bytes copied is `min (40 - at) src.length`. -/
def Root.copyAt (dst : Root) (at_ : Nat) (src : List UInt8) : Root :=
  Vector.ofFn fun i =>
    if at_ ≤ i.val ∧ i.val - at_ < src.length then src.getD (i.val - at_) 0 else dst[i]

/-! ## Errors and values (errors.go, value.go) -/

/-- The errors of the package (errors.go:21-48), in the order of the source. -/
inductive Err where
  | range
  | length
  | limit
  | elementType
  | selector
  | illegalType
  | noValue
  deriving DecidableEq, Repr

/-- `Kind` (value.go:38): `type Kind uint8`. -/
abbrev Kind := UInt8

/-- The kinds of values (value.go:41-50). -/
def kindBool : Kind := 1
def kindUint8 : Kind := 2
def kindUint16 : Kind := 3
def kindUint32 : Kind := 4
def kindUint64 : Kind := 5
def kindUint128 : Kind := 6
def kindUint256 : Kind := 7
def kindComposite : Kind := 8

/-- value.go:54 `func (k Kind) size() int`. -/
def Kind.size (k : Kind) : Nat :=
  if k = kindBool ∨ k = kindUint8 then 1
  else if k = kindUint16 then 2
  else if k = kindUint32 then 4
  else if k = kindUint64 then 8
  else if k = kindUint128 then 16
  else if k = kindUint256 then 32
  else if k = kindComposite then chunkSize
  else 0

/-- `Value` (value.go:30): a root, its kind (0 if there is no root) and why there is none (`nil`
is `none`). -/
structure Value where
  root : Root
  kind : Kind
  err : Option Err
  deriving DecidableEq, Repr

/-- The zero `Value{}`. -/
def Value.zero : Value := ⟨Root.zero, 0, none⟩

/-- value.go:74 `func composite(root Root) Value`. -/
def composite (root : Root) : Value :=
  { root := root, kind := kindComposite, err := none }

/-- value.go:78 `func fail(err error) Value`. -/
def fail (err : Err) : Value :=
  { root := Root.zero, kind := 0, err := some err }

/-- value.go:90 `func (v Value) Err() error`. -/
def Value.Err (v : Value) : Option Model.Err :=
  if v.kind ≠ 0 then none
  else if v.err ≠ none then v.err
  else some .noValue

/-- value.go:83 `func (v Value) Root() (Root, error)`. -/
def Value.Root (v : Value) : Model.Root × Option Model.Err :=
  (v.root, v.Err)

/-- value.go:101 `func firstError(values []Value) error`. -/
def firstError : List Value → Option Model.Err
  | [] => none
  | v :: vs => match v.Err with
    | some err => some err
    | none => firstError vs

/-- value.go:112 `func FromRoot(root Root) Value`. -/
def FromRoot (root : Root) : Value :=
  composite root

end FvSsz2.Model
