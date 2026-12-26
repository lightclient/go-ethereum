import FvSsz2.Spec.Ssz
import FvSsz2.Model.Value

/-!
# `Driver`: hashing a value of an SSZ type with the functions of the package

`build` calls the models of the exported Go functions the way a user of package `ssz2` calls the
functions themselves to hash an object of a given type. It is the link between the typed
specification and the package, which has no notion of a type: `Claims.Build` says that `build`
returns the root that the specification gives.

It is also what the conformance tests run on the reference corpus.
-/

namespace FvSsz2

open Spec (SszType SszValue BasicType)
open Model (Kind HashPairs)

/-- The `Kind` that a list or vector is declared with for elements of the type: the kind of the
basic type, or `KindComposite`. -/
def kindOf : SszType → Kind
  | .basic .boolean => Model.kindBool
  | .basic .uint8 => Model.kindUint8
  | .basic .uint16 => Model.kindUint16
  | .basic .uint32 => Model.kindUint32
  | .basic .uint64 => Model.kindUint64
  | .basic .uint128 => Model.kindUint128
  | .basic .uint256 => Model.kindUint256
  | _ => Model.kindComposite

/-- The four limbs of `n mod 2 ^ 256` as a `uint256.Int`, least significant first. -/
def limbs (n : Nat) : Vector UInt64 4 :=
  #v[UInt64.ofNat n, UInt64.ofNat (n / 2 ^ 64), UInt64.ofNat (n / 2 ^ 128),
    UInt64.ofNat (n / 2 ^ 192)]

/-- The packed form of bits that the bitfield functions take: bit `i` is bit `i % 8` of byte
`i / 8`, and the last byte is padded with zero bits. -/
def packBitBytes (bits : List Bool) : List UInt8 :=
  (Spec.groups 8 bits).map fun group => UInt8.ofNat (Spec.bitsValue group)

/-- The bytes of the string that `NewProgressiveContainer` takes: `'1'` or `'0'` for each of the
`active_fields`. -/
def activeFieldsString (activeFields : List Bool) : List UInt8 :=
  activeFields.map fun b => if b then 0x31 else 0x30

/-- The bytes of a sequence of `uint8` values, if that is what the values are. -/
def byteValues : List SszValue → Option (List UInt8)
  | [] => some []
  | .uint n :: values =>
    if n < 256 then (byteValues values).map fun bytes => UInt8.ofNat n :: bytes else none
  | _ :: _ => none

mutual

/-- The `Value` that the package gives for `value` of the type, when it is hashed the way the
documentation of the package describes: every type has its function, bytes go through the
functions for bytes, and the elements of other lists and vectors are added with `Append`.

It is `none` if a function panics, and for what the Go functions cannot be called with: a length
or limit of `2 ^ 64` or more, an integer of `2 ^ 64` or more for `Uint8` to `Uint64` or of
`2 ^ 256` or more for `Uint128` and `Uint256`, or a value of another shape than its type. -/
def build (hp : HashPairs) : SszType → SszValue → Option Model.Value
  | .basic .boolean, .boolean b => some (Model.Bool_ b)
  | .basic .uint8, .uint n => if n < 2 ^ 64 then some (Model.Uint8 (UInt64.ofNat n)) else none
  | .basic .uint16, .uint n => if n < 2 ^ 64 then some (Model.Uint16 (UInt64.ofNat n)) else none
  | .basic .uint32, .uint n => if n < 2 ^ 64 then some (Model.Uint32 (UInt64.ofNat n)) else none
  | .basic .uint64, .uint n => if n < 2 ^ 64 then some (Model.Uint64 (UInt64.ofNat n)) else none
  | .basic .uint128, .uint n =>
    if n < 2 ^ 256 then some (Model.Uint128 (some (limbs n))) else none
  | .basic .uint256, .uint n =>
    if n < 2 ^ 256 then some (Model.Uint256 (some (limbs n))) else none
  -- ByteVector(N, b), ByteList(N, b), ProgressiveByteList(b)
  | .vector (.basic .uint8) length, .sequence elements =>
    if length < 2 ^ 64 then
      (byteValues elements).bind fun bytes => Model.ByteVector hp (UInt64.ofNat length) bytes
    else none
  | .list (.basic .uint8) limit, .sequence elements =>
    if limit < 2 ^ 64 then
      (byteValues elements).bind fun bytes => Model.ByteList hp (UInt64.ofNat limit) [bytes]
    else none
  | .progressiveList (.basic .uint8), .sequence elements =>
    (byteValues elements).bind fun bytes => Model.ProgressiveByteList hp [bytes]
  -- NewVector(kind, N), NewList(kind, N), NewProgressiveList(kind), Append and Value
  | .vector elem length, .sequence elements =>
    if length < 2 ^ 64 then
      (appendElements hp elem (Model.NewVector (kindOf elem) (UInt64.ofNat length)) elements).bind
        Model.Sequence.Value
    else none
  | .list elem limit, .sequence elements =>
    if limit < 2 ^ 64 then
      (appendElements hp elem (Model.NewList (kindOf elem) (UInt64.ofNat limit)) elements).bind
        Model.Sequence.Value
    else none
  | .progressiveList elem, .sequence elements =>
    (appendElements hp elem (Model.NewProgressiveList (kindOf elem)) elements).bind
      Model.Sequence.Value
  -- Bitvector(N, bits), Bitlist(N, length, bits), ProgressiveBitlist(length, bits)
  | .bitvector length, .bits bits =>
    if length < 2 ^ 64 ∧ bits.length = length then
      Model.Bitvector hp (UInt64.ofNat length) (packBitBytes bits)
    else none
  | .bitlist limit, .bits bits =>
    if limit < 2 ^ 64 ∧ bits.length < 2 ^ 64 then
      Model.Bitlist hp (UInt64.ofNat limit) (UInt64.ofNat bits.length) (packBitBytes bits)
    else none
  | .progressiveBitlist, .bits bits =>
    if bits.length < 2 ^ 64 then
      Model.ProgressiveBitlist hp (UInt64.ofNat bits.length) (packBitBytes bits)
    else none
  -- Container(fields...)
  | .container types, .container fields =>
    (buildFields hp types fields).bind Model.Container
  -- NewProgressiveContainer("101").Value(fields...)
  | .progressiveContainer activeFields types, .container fields =>
    (Model.NewProgressiveContainer (activeFieldsString activeFields)).bind fun c =>
      (buildFields hp types fields).bind c.Value
  -- NewUnion(n, hasNone).None() and .Value(selector, v)
  | .union options, .union selector none =>
    if selector = 0 then
      (Model.NewUnion options.length (options.head?.map Option.isNone == some true)).map
        Model.UnionType.None
    else none
  | .union options, .union selector (some value) =>
    match options[selector]? with
    | some (some option) =>
      (Model.NewUnion options.length (options.head?.map Option.isNone == some true)).bind fun u =>
        (build hp option value).map fun v => u.Value (UInt64.ofNat selector) v
    | _ => none
  -- NewCompatibleUnion(selectors...).Value(selector, v)
  | .compatibleUnion options, .union selector (some data) =>
    if options.all (fun o => o.1 < 256) ∧ selector < 2 ^ 64 then
      match options.lookup selector with
      | some option =>
        (Model.NewCompatibleUnion (options.map fun o => UInt8.ofNat o.1)).bind fun u =>
          (build hp option data).map fun v => u.Value (UInt64.ofNat selector) v
      | none => none
    else none
  | _, _ => none

/-- `Append` of the value of every element, in order. -/
def appendElements (hp : HashPairs) (elem : SszType) :
    Model.Sequence → List SszValue → Option Model.Sequence
  | s, [] => some s
  | s, value :: values =>
    (build hp elem value).bind fun v =>
      (s.Append v).bind fun s => appendElements hp elem s values

/-- The values of the fields of a container, each of its own type. -/
def buildFields (hp : HashPairs) : List SszType → List SszValue → Option (List Model.Value)
  | [], [] => some []
  | type :: types, value :: values =>
    (build hp type value).bind fun v =>
      (buildFields hp types values).map fun vs => v :: vs
  | _, _ => none

end

end FvSsz2
