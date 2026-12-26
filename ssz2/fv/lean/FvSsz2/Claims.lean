import FvSsz2.Driver
import FvSsz2.Model.Avx2

/-!
# `Claims`: what is proved about the models of package `ssz2`

Every definition of this module is a statement, a `Prop`. The modules under `FvSsz2/Proofs` prove
them, and `FvSsz2/Proofs/All.lean` collects the proofs. Nothing here is a proof, and nothing under
`Proofs` changes what a statement says.

A statement relates a model of `FvSsz2/Model`, a transcription of a Go function, to the
specification of `FvSsz2/Spec`. A model returns `none` where the Go function panics, so that
`∃ v, f x = some v` says that `f` does not panic for `x`.
-/

namespace FvSsz2.Claims

open EthLib.Serialization.Ssz (subtreeRoot zeroRoot depthFor padded progressiveRoot)
open Spec (SszType SszValue BasicType)
open Model (Root Value Kind Env Tree HashPairs Err composite fail)

/-! ## The hash function (hash.go) -/

/-- `hash` computes `hash(a, b)` of EIP-8526: SHAKE256/320 of the 80 bytes of both nodes. -/
def Hash : Prop :=
  ∀ left right : Root, (Model.hash left right).toList = Spec.hash left.toList right.toList

/-- `shake256` computes SHAKE256/320 of data that is shorter than a block of 136 bytes, and panics
for longer data. -/
def Shake256 : Prop :=
  ∀ data : List UInt8,
    (Model.shake256 data).map Vector.toList =
      if data.length < 136 then some (Spec.shake256_320 data) else none

/-- `zeroRoots[d]` is the root of the tree of depth `d` whose chunks are all zeroed. -/
def ZeroRoots : Prop :=
  ∀ (d : Nat) (h : d < 65), Model.zeroRoots[d].toList = zeroRoot Spec.hash Spec.zeroChunk d

/-- What a model of `hashPairs(nodes[:n], nodes[:2*n])` has to do: it does not panic, it sets
`nodes[i]` to the parent of `nodes[2*i]` and `nodes[2*i+1]` for every `i < n`, and it leaves the
other nodes as they are. -/
def HashPairsCorrect (hp : HashPairs) : Prop :=
  ∀ (nodes : Array Root) (n : Nat), 2 * n ≤ nodes.size →
    ∃ out, hp nodes n = some out ∧ out.size = nodes.size ∧
      (∀ i, i < n → out[i]? =
        some (Model.hash (nodes.getD (2 * i) Root.zero) (nodes.getD (2 * i + 1) Root.zero))) ∧
      (∀ i, n ≤ i → out[i]? = nodes[i]?)

/-- `hashPairs` of `hash_generic.go` is correct. -/
def HashPairsGeneric : Prop :=
  HashPairsCorrect Model.hashPairs

/-- `keccakF1600x4` "permutes four states": state `j` of the result is Keccak-f[1600] of state
`j`, for the round constants of the package. -/
def KeccakF1600x4 : Prop :=
  ∀ (a : Model.Lanes4) (j : Fin 4),
    (Vector.ofFn fun i : Fin 25 => (Model.keccakF1600x4 a Model.roundConstants)[i][j]) =
      Model.f1600 (Vector.ofFn fun i : Fin 25 => a[i][j])

/-- `hashPairs` of `hash_amd64.go` is correct, with and without AVX2. -/
def HashPairsAvx2 : Prop :=
  ∀ useAVX2 : Bool, HashPairsCorrect (Model.hashPairsAvx2 useAVX2)

/-! ## Helpers (tree.go:204-229) -/

/-- `chunkCount(n, perChunk)` is `n / perChunk`, rounded up, and panics for `perChunk == 0`. -/
def ChunkCount : Prop :=
  ∀ n perChunk : UInt64,
    Model.chunkCount n perChunk =
      if perChunk = 0 then none else some (UInt64.ofNat (n.toNat.ceilDiv perChunk.toNat))

/-- `treeDepth(chunks)` is the depth of the tree of `next_pow_of_two(chunks)` leaves. -/
def TreeDepth : Prop :=
  ∀ chunks : UInt64, Model.treeDepth chunks = depthFor chunks.toNat

/-- `mixIn(root, n)` is `mix_in_length(root, n)`, and `mix_in_selector(root, n)` for `n < 256`. -/
def MixIn : Prop :=
  ∀ (root : Root) (n : UInt64),
    (Model.mixIn root n).toList = Spec.mixInLength root.toList n.toNat ∧
      (n.toNat < 256 → (Model.mixIn root n).toList = Spec.mixInSelector root.toList n.toNat)

/-! ## Trees (tree.go:25-118)

The statements about `tree[S]` hold for every type of node, every function `hash` and every table
of roots of zeroed trees that goes with them. -/

/-- The table of the environment holds the roots of the zeroed trees. -/
def EnvLawful {α : Type} (env : Env α) : Prop :=
  ∀ (d : Nat) (h : d < 65), env.zeroRoots[d] = zeroRoot env.hash env.zero d

/-- `Holds t chunks` is an invariant of binary trees, under which `add` and `root` do what their
comments in tree.go say. -/
structure BinaryTreeLaws {α : Type} [DecidableEq α] (env : Env α)
    (Holds : Tree α → List α → Prop) : Prop where
  /-- The zero value of a `tree[binaryStack]` or `tree[vectorStack]` holds no chunks. -/
  new : Holds (Tree.new env.zero 64) []
  /-- `add(node, d)` "appends the chunks below a node, the root of a subtree of the given depth",
  if "the size of the current binary tree" is "a multiple of the size of the subtree". The subtree
  is that of `block`, padded with zeroed chunks. `add` does not panic below `2 ^ 64` chunks. -/
  add : ∀ (t : Tree α) (chunks block : List α) (d : Nat),
    Holds t chunks → d < 64 → chunks.length % 2 ^ d = 0 → block.length ≤ 2 ^ d →
    chunks.length + 2 ^ d < 2 ^ 64 →
    ∃ t', t.add env (subtreeRoot env.hash d (padded env.zero block.toArray)) d = some t' ∧
      Holds t' (chunks ++ block ++ List.replicate (2 ^ d - block.length) env.zero)
  /-- `root(depth)` "returns merkleize(chunks, limit=1<<depth)". -/
  root : ∀ (t : Tree α) (chunks : List α) (depth : Nat),
    Holds t chunks → depth ≤ 64 → chunks.length ≤ 2 ^ depth →
    t.root env depth = some (subtreeRoot env.hash depth (padded env.zero chunks.toArray))

/-- `tree[S]` Merkleizes the chunks of a binary tree. -/
def BinaryTree : Prop :=
  ∀ (α : Type) [DecidableEq α] (env : Env α), EnvLawful env →
    ∃ Holds : Tree α → List α → Prop, BinaryTreeLaws env Holds

/-- `Holds t chunks` is an invariant of progressive trees, under which `add` and `root` do what
their comments in tree.go say. -/
structure ProgressiveTreeLaws {α : Type} [DecidableEq α] (env : Env α)
    (Holds : Tree α → List α → Prop) : Prop where
  /-- `tree[progressiveStack]{progressive: true}` holds no chunks. -/
  new96 : Holds (Tree.new env.zero 96 true) []
  /-- `tree[binaryStack]{progressive: true}` holds no chunks. -/
  new64 : Holds (Tree.new env.zero 64 true) []
  /-- `add(chunk, 0)` appends a chunk. It does not panic with 96 slots for at most `2 ^ 64 - 1`
  chunks, nor with 64 slots for at most 320 chunks. -/
  add : ∀ (t : Tree α) (chunks : List α) (chunk : α),
    Holds t chunks →
    (t.stack.size = 96 ∧ chunks.length + 1 < 2 ^ 64) ∨ (t.stack.size = 64 ∧ chunks.length < 320) →
    ∃ t', t.add env chunk 0 = some t' ∧ Holds t' (chunks ++ [chunk]) ∧
      t'.stack.size = t.stack.size
  /-- `root(depth)` returns "merkleize_progressive(chunks) if the tree is progressive". -/
  root : ∀ (t : Tree α) (chunks : List α) (depth : Nat),
    Holds t chunks → t.root env depth = some (progressiveRoot env.hash env.zero chunks)

/-- `tree[S]` Merkleizes the chunks of a progressive tree (EIP-7916). -/
def ProgressiveTree : Prop :=
  ∀ (α : Type) [DecidableEq α] (env : Env α), EnvLawful env →
    ∃ Holds : Tree α → List α → Prop, ProgressiveTreeLaws env Holds

/-! ## Values and the specification -/

/-- `v` is the value of the package for the value `x` of type `t`: it has the kind of the type and
the root that the specification gives. The type is legal then, and `v.Err()` is `nil`. -/
def Represents (v : Value) (t : SszType) (x : SszValue) : Prop :=
  v.kind = kindOf t ∧ Spec.hashTreeRoot t x = some v.root.toList

/-- `v` is `composite(root)` for the root that the specification gives to `x` of type `t`. -/
def IsRootOf (v : Value) (t : SszType) (x : SszValue) : Prop :=
  ∃ root : Root, v = composite root ∧ Spec.hashTreeRoot t x = some root.toList

/-- The values are the values of the package for elements of one type. -/
inductive RepresentAll : List Value → SszType → List SszValue → Prop where
  | nil {elem : SszType} : RepresentAll [] elem []
  | cons {v : Value} {elem : SszType} {x : SszValue} {vs : List Value} {xs : List SszValue} :
      Represents v elem x → RepresentAll vs elem xs → RepresentAll (v :: vs) elem (x :: xs)

/-- The values are the values of the package for the fields of a container. -/
inductive RepresentFields : List Value → List SszType → List SszValue → Prop where
  | nil : RepresentFields [] [] []
  | cons {v : Value} {t : SszType} {x : SszValue} {vs : List Value} {ts : List SszType}
      {xs : List SszValue} :
      Represents v t x → RepresentFields vs ts xs → RepresentFields (v :: vs) (t :: ts) (x :: xs)

/-! ## Basic values (value.go:117-166) -/

/-- The number that the limbs of a `*uint256.Int` stand for, and zero for `nil`. -/
def limbsValue : Option (Vector UInt64 4) → Nat
  | none => 0
  | some x => x[0].toNat + 2 ^ 64 * x[1].toNat + 2 ^ 128 * x[2].toNat + 2 ^ 192 * x[3].toNat

/-- `Bool`, `Uint8` to `Uint64`, `Uint128` and `Uint256` return the value of their argument, or
fail with `ErrRange` if it overflows the type. -/
def Basics : Prop :=
  (∀ b : Bool, Represents (Model.Bool_ b) (.basic .boolean) (.boolean b) ∧
    (Model.Bool_ b).err = none) ∧
  (∀ x : UInt64,
    if x.toNat < 2 ^ 8 then
      Represents (Model.Uint8 x) (.basic .uint8) (.uint x.toNat) ∧ (Model.Uint8 x).err = none
    else Model.Uint8 x = fail .range) ∧
  (∀ x : UInt64,
    if x.toNat < 2 ^ 16 then
      Represents (Model.Uint16 x) (.basic .uint16) (.uint x.toNat) ∧ (Model.Uint16 x).err = none
    else Model.Uint16 x = fail .range) ∧
  (∀ x : UInt64,
    if x.toNat < 2 ^ 32 then
      Represents (Model.Uint32 x) (.basic .uint32) (.uint x.toNat) ∧ (Model.Uint32 x).err = none
    else Model.Uint32 x = fail .range) ∧
  (∀ x : UInt64,
    Represents (Model.Uint64 x) (.basic .uint64) (.uint x.toNat) ∧ (Model.Uint64 x).err = none) ∧
  (∀ x : Option (Vector UInt64 4),
    if limbsValue x < 2 ^ 128 then
      Represents (Model.Uint128 x) (.basic .uint128) (.uint (limbsValue x)) ∧
        (Model.Uint128 x).err = none
    else Model.Uint128 x = fail .range) ∧
  (∀ x : Option (Vector UInt64 4),
    Represents (Model.Uint256 x) (.basic .uint256) (.uint (limbsValue x)) ∧
      (Model.Uint256 x).err = none)

/-! ## Bytes and bits (value.go:170-270)

The statements take the model `hp` of `hashPairs`. They hold for every correct one. -/

/-- `byte`, which is `uint8`. -/
def byteType : SszType := .basic .uint8

/-- Bytes as the elements of a vector or list of `byte`. -/
def bytesValue (b : List UInt8) : SszValue :=
  .sequence (b.map fun x => .uint x.toNat)

/-- `ByteVector(length, b)` returns the value of `b` as a `ByteVector[length]`, and fails for a
length of zero and for another number of bytes. -/
def ByteVector (hp : HashPairs) : Prop :=
  ∀ (length : UInt64) (b : List UInt8), b.length < 2 ^ 64 →
    ∃ v, Model.ByteVector hp length b = some v ∧
      if length = 0 then v = fail .illegalType
      else if b.length ≠ length.toNat then v = fail .length
      else IsRootOf v (.vector byteType length.toNat) (bytesValue b)

/-- `ByteList(limit, parts...)` returns the value of the bytes of all parts as a `ByteList[limit]`,
and fails if there are more than `limit`. -/
def ByteList (hp : HashPairs) : Prop :=
  ∀ (limit : UInt64) (parts : List (List UInt8)), (∀ part ∈ parts, part.length < 2 ^ 64) →
    ∃ v, Model.ByteList hp limit parts = some v ∧
      if limit.toNat < parts.flatten.length then v = fail .limit
      else IsRootOf v (.list byteType limit.toNat) (bytesValue parts.flatten)

/-- `ProgressiveByteList(parts...)` returns the value of the bytes of all parts as a
`ProgressiveByteList`, and fails if there are `2 ^ 64` or more. -/
def ProgressiveByteList (hp : HashPairs) : Prop :=
  ∀ parts : List (List UInt8), (∀ part ∈ parts, part.length < 2 ^ 64) →
    ∃ v, Model.ProgressiveByteList hp parts = some v ∧
      if 2 ^ 64 ≤ parts.flatten.length then v = fail .limit
      else IsRootOf v (.progressiveList byteType) (bytesValue parts.flatten)

/-- The bits that the bitfield functions take as a length and packed bytes: "bit i is the bit i%8
of bits[i/8], counted from the least significant one". -/
def unpackBits (length : Nat) (bytes : List UInt8) : List Bool :=
  (List.range length).map fun i => (bytes.getD (i / 8) 0).toNat.testBit (i % 8)

/-- The error of packed bits: `ErrLength` if they do "not have the number of bytes that this
takes", and `ErrRange` "if a bit past the length is set". -/
def bitsError (length : Nat) (bytes : List UInt8) : Option Err :=
  if bytes.length ≠ length.ceilDiv 8 then some .length
  else if length % 8 ≠ 0 ∧ (bytes.getLast?.getD 0).toNat / 2 ^ (length % 8) ≠ 0 then some .range
  else none

/-- `Bitvector(length, bits)` returns the value of a `Bitvector[length]`, and fails for a length of
zero and for bits that are not packed as they should be. -/
def Bitvector (hp : HashPairs) : Prop :=
  ∀ (length : UInt64) (bits : List UInt8), bits.length < 2 ^ 64 →
    ∃ v, Model.Bitvector hp length bits = some v ∧
      if length = 0 then v = fail .illegalType
      else match bitsError length.toNat bits with
        | some err => v = fail err
        | none => IsRootOf v (.bitvector length.toNat) (.bits (unpackBits length.toNat bits))

/-- `Bitlist(limit, length, bits)` returns the value of a `Bitlist[limit]` of the given length,
and fails for a length above the limit and for bits that are not packed as they should be. -/
def Bitlist (hp : HashPairs) : Prop :=
  ∀ (limit length : UInt64) (bits : List UInt8), bits.length < 2 ^ 64 →
    ∃ v, Model.Bitlist hp limit length bits = some v ∧
      if limit < length then v = fail .limit
      else match bitsError length.toNat bits with
        | some err => v = fail err
        | none => IsRootOf v (.bitlist limit.toNat) (.bits (unpackBits length.toNat bits))

/-- `ProgressiveBitlist(length, bits)` returns the value of a `ProgressiveBitlist` of the given
length, and fails for bits that are not packed as they should be. -/
def ProgressiveBitlist (hp : HashPairs) : Prop :=
  ∀ (length : UInt64) (bits : List UInt8), bits.length < 2 ^ 64 →
    ∃ v, Model.ProgressiveBitlist hp length bits = some v ∧
      match bitsError length.toNat bits with
      | some err => v = fail err
      | none => IsRootOf v .progressiveBitlist (.bits (unpackBits length.toNat bits))

/-! ## Vectors and lists (list.go) -/

/-- `Append` of every value, in order. -/
def appendAll (s : Model.Sequence) : List Value → Option Model.Sequence
  | [] => some s
  | v :: vs => (s.Append v).bind fun s => appendAll s vs

/-- `Value()` after the `Append` of every value. -/
def sequenceValue (s : Model.Sequence) (vs : List Value) : Option Value :=
  (appendAll s vs).bind Model.Sequence.Value

/-- `NewList(kind, limit)`, with the elements of a list added, returns the value of the list, and
fails if there are more elements than `limit`. -/
def ListOf : Prop :=
  ∀ (elem : SszType) (limit : UInt64) (vs : List Value) (xs : List SszValue),
    elem.legal = true → RepresentAll vs elem xs →
    ∃ v, sequenceValue (Model.NewList (kindOf elem) limit) vs = some v ∧
      if limit.toNat < xs.length then v = fail .limit
      else IsRootOf v (.list elem limit.toNat) (.sequence xs)

/-- `NewVector(kind, length)`, with the elements of a vector added, returns the value of the
vector, and fails for a length of zero and for another number of elements. -/
def VectorOf : Prop :=
  ∀ (elem : SszType) (length : UInt64) (vs : List Value) (xs : List SszValue),
    elem.legal = true → RepresentAll vs elem xs →
    ∃ v, sequenceValue (Model.NewVector (kindOf elem) length) vs = some v ∧
      if length = 0 then v = fail .illegalType
      else if xs.length ≠ length.toNat then v = fail .length
      else IsRootOf v (.vector elem length.toNat) (.sequence xs)

/-- `NewProgressiveList(kind)`, with the elements of a list added, returns the value of the list,
for up to `2 ^ 64 - 1` elements. -/
def ProgressiveListOf : Prop :=
  ∀ (elem : SszType) (vs : List Value) (xs : List SszValue),
    elem.legal = true → RepresentAll vs elem xs → xs.length < 2 ^ 64 →
    ∃ v, sequenceValue (Model.NewProgressiveList (kindOf elem)) vs = some v ∧
      IsRootOf v (.progressiveList elem) (.sequence xs)

/-- The first error of `Append` for the values, from a count of `count` elements on: "It checks the
element's own error first, then its Kind (ErrElementType), then whether there are too many
elements (ErrLimit for a list, ErrLength for a vector)." -/
def appendError (kind : Kind) (vector : Bool) (max : Nat) : List Value → Nat → Option Err
  | [], _ => none
  | v :: vs, count =>
    match v.Err with
    | some err => some err
    | none =>
      if v.kind ≠ kind then some .elementType
      else if count = max then some (if vector then .length else .limit)
      else appendError kind vector max vs (count + 1)

/-- A list or vector never panics, whatever it is declared with and whatever is added to it, and
`Value()` returns an error or a root, never both: "It fails with ErrIllegalType for an unknown kind
or a vector of length zero. Otherwise it returns the first error of Append, or ErrLength if a
vector does not have all its elements." -/
def SequenceErrors : Prop :=
  ∀ (s : Model.Sequence) (vs : List Value),
    (∃ kind max, s = Model.NewVector kind max ∨ s = Model.NewList kind max) ∨
      (∃ kind, s = Model.NewProgressiveList kind) →
    ∃ v, sequenceValue s vs = some v ∧
      if s.kind.size = 0 ∨ (s.vector = true ∧ s.max = 0) then v = fail .illegalType
      else match appendError s.kind s.vector s.max.toNat vs 0 with
        | some err => v = fail err
        | none =>
          if s.vector = true ∧ vs.length ≠ s.max.toNat then v = fail .length
          else ∃ root, v = composite root

/-! ## Containers (value.go:274-344) -/

/-- `Container(fields...)` returns the value of a container with the given fields. -/
def ContainerOf : Prop :=
  ∀ (types : List SszType) (vs : List Value) (xs : List SszValue),
    RepresentFields vs types xs → vs.length ≠ 0 → vs.length < 2 ^ 64 →
    ∃ v, Model.Container vs = some v ∧ IsRootOf v (.container types) (.container xs)

/-- `Container` never panics, and returns the first error of its fields, `ErrIllegalType` if there
are none, or a root. -/
def ContainerErrors : Prop :=
  ∀ vs : List Value, vs.length < 2 ^ 64 →
    ∃ v, Model.Container vs = some v ∧
      match Model.firstError vs with
      | some err => v = fail err
      | none => if vs.length = 0 then v = fail .illegalType else ∃ root, v = composite root

/-- `NewProgressiveContainer` returns the type for legal `active_fields`: 1 to 320 of them, the
last of which is 1. Its chunk is `pack_bits(active_fields)`. -/
def NewProgressiveContainerLegal : Prop :=
  ∀ activeFields : List Bool,
    activeFields.length ≠ 0 → activeFields.length ≤ 320 → activeFields.getLast? = some true →
    ∃ c, Model.NewProgressiveContainer (activeFieldsString activeFields) = some c ∧
      c.length = activeFields.length ∧ c.fields = activeFields.count true ∧
      Spec.packBits activeFields = [c.active.toList]

/-- `NewProgressiveContainer` panics for every other string. -/
def NewProgressiveContainerPanics : Prop :=
  ∀ s : List UInt8,
    (¬ ∃ activeFields : List Bool, s = activeFieldsString activeFields ∧
      activeFields.length ≠ 0 ∧ activeFields.length ≤ 320 ∧
      activeFields.getLast? = some true) →
    Model.NewProgressiveContainer s = none

/-- `ProgressiveContainer.Value(fields...)` returns the value of the progressive container with the
given fields, and fails "unless there is one field for every 1 in active_fields". -/
def ProgressiveContainerOf : Prop :=
  ∀ (activeFields : List Bool) (c : Model.ProgressiveContainer) (types : List SszType)
    (vs : List Value) (xs : List SszValue),
    Model.NewProgressiveContainer (activeFieldsString activeFields) = some c →
    RepresentFields vs types xs →
    ∃ v, c.Value vs = some v ∧
      if vs.length ≠ activeFields.count true then v = fail .length
      else IsRootOf v (.progressiveContainer activeFields types) (.container xs)

/-- `ProgressiveContainer.Value` never panics, for a type of `NewProgressiveContainer` and for the
zero `ProgressiveContainer`: "It checks the fields first, then fails with ErrIllegalType for the
zero ProgressiveContainer or ErrLength unless there is one field for every 1 in active_fields." -/
def ProgressiveContainerErrors : Prop :=
  ∀ (c : Model.ProgressiveContainer) (vs : List Value),
    c = ⟨Root.zero, 0, 0⟩ ∨ (∃ s, Model.NewProgressiveContainer s = some c) →
    ∃ v, c.Value vs = some v ∧
      match Model.firstError vs with
      | some err => v = fail err
      | none =>
        if c.length = 0 then v = fail .illegalType
        else if vs.length ≠ c.fields then v = fail .length
        else ∃ root, v = composite root

/-! ## Unions (value.go:347-420) -/

/-- `NewUnion(options, hasNone)` returns the type that has the selectors below `options`, without
selector 0 if that is `None`. It panics unless there are 1 to 128 options, one of which is not
`None`. -/
def NewUnion : Prop :=
  ∀ (options : Int) (hasNone : Bool),
    if 1 ≤ options ∧ options ≤ 128 ∧ ¬ (hasNone = true ∧ options = 1) then
      ∃ u, Model.NewUnion options hasNone = some u ∧ u.hasNone = hasNone ∧
        ∀ selector : UInt64,
          u.has selector = (decide (selector.toNat < options.toNat) && !(hasNone && selector == 0))
    else Model.NewUnion options hasNone = none

/-- `NewCompatibleUnion(selectors...)` returns the type that has the given selectors. It panics
unless there is a selector, and each of them is unique and in the range of 1 to 127. -/
def NewCompatibleUnion : Prop :=
  ∀ selectors : List UInt8,
    if selectors.length ≠ 0 ∧ selectors.all (fun s => 1 ≤ s.toNat && s.toNat ≤ 127) = true ∧
        selectors.Nodup then
      ∃ u, Model.NewCompatibleUnion selectors = some u ∧ u.hasNone = false ∧
        ∀ selector : UInt64,
          u.has selector = selectors.any fun s => s.toNat == selector.toNat
    else Model.NewCompatibleUnion selectors = none

/-- `hasNone` of `NewUnion` for the type options of a union: the first option is `None`. -/
def firstIsNone (options : List (Option SszType)) : Bool :=
  options.head?.map Option.isNone == some true

/-- `Union.Value(selector, v)` returns the value of the union that holds `v`, and `Union.None()`
the value of the union that holds `None`. They fail with `ErrSelector` for a selector that the
union does not have. -/
def UnionOf : Prop :=
  ∀ (options : List (Option SszType)) (u : Model.UnionType),
    (SszType.union options).legal = true →
    Model.NewUnion options.length (firstIsNone options) = some u →
    (∀ (selector : Nat) (t : SszType) (v : Value) (x : SszValue),
      options[selector]? = some (some t) → Represents v t x →
      IsRootOf (u.Value (UInt64.ofNat selector) v) (.union options) (.union selector (some x))) ∧
    (∀ (selector : UInt64) (v : Value), v.Err = none →
      (options[selector.toNat]?.bind id).isNone = true → u.Value selector v = fail .selector) ∧
    (if firstIsNone options = true then IsRootOf u.None (.union options) (.union 0 none)
      else u.None = fail .selector)

/-- `Union.Value(selector, v)` returns the value of the compatible union that holds `v`, and fails
with `ErrSelector` for a selector that the union does not have. `Union.None()` fails. -/
def CompatibleUnionOf : Prop :=
  ∀ (options : List (Nat × SszType)) (u : Model.UnionType),
    (SszType.compatibleUnion options).legal = true →
    Model.NewCompatibleUnion (options.map fun o => UInt8.ofNat o.1) = some u →
    (∀ (selector : Nat) (t : SszType) (v : Value) (x : SszValue),
      options.lookup selector = some t → Represents v t x →
      IsRootOf (u.Value (UInt64.ofNat selector) v) (.compatibleUnion options)
        (.union selector (some x))) ∧
    (∀ (selector : UInt64) (v : Value), v.Err = none →
      (options.lookup selector.toNat).isNone = true → u.Value selector v = fail .selector) ∧
    u.None = fail .selector

/-- `Union.Value` returns the error of `v` first, for every union. -/
def UnionErrors : Prop :=
  ∀ (u : Model.UnionType) (selector : UInt64) (v : Value) (err : Err),
    v.Err = some err → u.Value selector v = fail err

/-! ## Signing hashes (signing.go) -/

/-- `SigningHash(v, domain)` returns `compute_signing_hash` of EIP-6493 for the root of `v`, or the
error of `v` and a zero hash. It does not panic. -/
def SigningHash : Prop :=
  ∀ (v : Value) (domain : Model.Domain),
    match v.Err with
    | some err => Model.SigningHash v domain = some (Root.zero, some err)
    | none => ∃ h : Root, Model.SigningHash v domain = some (h, none) ∧
        h.toList = Spec.computeSigningHash v.root.toList domain.toList

/-- `SigHash(v, domainType)` returns `compute_ssz_sig_hash` of EIP-6493 for the root of `v`, or the
error of `v` and a zero hash. It does not panic. -/
def SigHash : Prop :=
  ∀ (v : Value) (domainType : Model.DomainType),
    match v.Err with
    | some err => Model.SigHash v domainType = some (Root.zero, some err)
    | none => ∃ h : Root, Model.SigHash v domainType = some (h, none) ∧
        h.toList = Spec.computeSszSigHash v.root.toList domainType.toList

/-! ## The package as a whole -/

mutual

/-- The largest length, limit or number of fields or options in a type. -/
def maxParam : SszType → Nat
  | .basic _ => 0
  | .vector elem length => max length (maxParam elem)
  | .list elem limit => max limit (maxParam elem)
  | .progressiveList elem => maxParam elem
  | .bitvector length => length
  | .bitlist limit => limit
  | .progressiveBitlist => 0
  | .container fields => max fields.length (maxParamTypes fields)
  | .progressiveContainer activeFields fields =>
    max (max activeFields.length fields.length) (maxParamTypes fields)
  | .union options => max options.length (maxParamOptions options)
  | .compatibleUnion options => max options.length (maxParamPairs options)

/-- `maxParam` of the types of a list. -/
def maxParamTypes : List SszType → Nat
  | [] => 0
  | type :: types => max (maxParam type) (maxParamTypes types)

/-- `maxParam` of the type options of a union. -/
def maxParamOptions : List (Option SszType) → Nat
  | [] => 0
  | none :: options => maxParamOptions options
  | some type :: options => max (maxParam type) (maxParamOptions options)

/-- `maxParam` of the type options of a compatible union. -/
def maxParamPairs : List (Nat × SszType) → Nat
  | [] => 0
  | (_, type) :: options => max (maxParam type) (maxParamPairs options)

end

mutual

/-- The largest number of elements, bits or fields in a value, at any depth. -/
def maxLength : SszValue → Nat
  | .boolean _ => 0
  | .uint _ => 0
  | .sequence elements => max elements.length (maxLengthValues elements)
  | .bits bits => bits.length
  | .container fields => max fields.length (maxLengthValues fields)
  | .union _ none => 0
  | .union _ (some value) => maxLength value

/-- `maxLength` of the values of a list. -/
def maxLengthValues : List SszValue → Nat
  | [] => 0
  | value :: values => max (maxLength value) (maxLengthValues values)

end

/-- For every legal type whose lengths and limits fit `uint64`, and for every value of the type,
hashing the value with the functions of the package gives the `hash_tree_root` of the
specification, without a panic and without an error. -/
def Build (hp : HashPairs) : Prop :=
  ∀ (t : SszType) (x : SszValue) (root : Spec.Bytes),
    maxParam t < 2 ^ 64 → maxLength x < 2 ^ 64 →
    Spec.hashTreeRoot t x = some root →
    ∃ v, build hp t x = some v ∧ v.Err = none ∧ v.kind = kindOf t ∧ v.root.toList = root

/-- For every legal type, a root that `build` returns without an error is the `hash_tree_root` of
the specification: hashed the way `build` does it, what is not a value of the type has no root.
The value is one that Go can hold: it has no list of `2 ^ 64` or more elements.

`build` is `none` not only for a panic, but also for a value of another shape than the type, such
as a container with a field missing or a `Bitvector[10]` of 9 bits. The package has no types: it
cannot tell such a value from a value of another type, and returns the root of that one. -/
def BuildSound (hp : HashPairs) : Prop :=
  ∀ (t : SszType) (x : SszValue) (v : Value),
    t.legal = true → maxLength x < 2 ^ 64 → build hp t x = some v → v.Err = none →
    Spec.hashTreeRoot t x = some v.root.toList

/-! ## What leaves the package (errors.go, value.go:30-114, list.go:22-48)

The statements above speak about the fields of a `Value`, which are not exported, and they use
`fail`, `composite`, `Value.Err`, `firstError` and `Kind.size` of the package to say what a
function returns. A mistake in one of those would change a statement together with the code. The
statements of this section fix them: which numbers the kinds are, what `Err()` and `Root()` return
for the values of the statements above, and what the zero value of every type of the package
gives. `BuildRoot` and `BuildRootSound` then say what `Build` and `BuildSound` say, in terms of
`Root()` alone. -/

/-- value.go:41-50: the eight kinds are the numbers 1 to 8. No two are the same, and none is the
zero `Kind` of a `Value` without a root. -/
def Kinds : Prop :=
  Model.kindBool = 1 ∧ Model.kindUint8 = 2 ∧ Model.kindUint16 = 3 ∧ Model.kindUint32 = 4 ∧
    Model.kindUint64 = 5 ∧ Model.kindUint128 = 6 ∧ Model.kindUint256 = 7 ∧
    Model.kindComposite = 8

/-- value.go:54 `Kind.size`: the bytes of an element of each kind, and 0 for every number that is
not one of the eight kinds, "an unknown kind". -/
def KindSizes : Prop :=
  ∀ kind : Kind, kind.size =
    if kind = 1 ∨ kind = 2 then 1 else if kind = 3 then 2 else if kind = 4 then 4
    else if kind = 5 then 8 else if kind = 6 then 16 else if kind = 7 then 32
    else if kind = 8 then 40 else 0

/-- value.go:83-99 `Err()` and `Root()`: a value with a kind, such as `composite(root)`, returns
its root and no error. A value that failed and the zero `Value{}` return a zero root and the
error: "never a root together with an error". -/
def ValueMethods : Prop :=
  (∀ v : Value, v.kind ≠ 0 → v.Err = none ∧ v.Root = (v.root, none)) ∧
  (∀ root : Root, (composite root).Err = none ∧ (composite root).Root = (root, none)) ∧
  (∀ err : Err, (fail err).Err = some err ∧ (fail err).Root = (Root.zero, some err)) ∧
  Value.zero.Err = some .noValue ∧ Value.zero.Root = (Root.zero, some .noValue)

/-- value.go:101 `firstError`: the error of the first value that has one, in the order of the
values. -/
def FirstError : Prop :=
  ∀ vs : List Value, Model.firstError vs = vs.findSome? Value.Err

/-- value.go:112 `FromRoot(root)` is the composite value with that root: for a list, a container
or a union it is the value of every object of a composite type that has this root. -/
def FromRootOf : Prop :=
  (∀ root : Root, Model.FromRoot root = composite root) ∧
  ∀ (t : SszType) (x : SszValue) (root : Root),
    kindOf t = Model.kindComposite → Spec.hashTreeRoot t x = some root.toList →
    Represents (Model.FromRoot root) t x

/-- The zero `Union{}` has no option, not even `None`: `Value` and `None` fail with
`ErrSelector`. `UnionErrors` covers a value with an error. -/
def ZeroUnion : Prop :=
  (∀ (selector : UInt64) (v : Value), v.Err = none →
    Model.UnionType.zero.Value selector v = fail .selector) ∧
  Model.UnionType.zero.None = fail .selector

/-- The zero value of a `Vector` or `List` (64 slots) and of a `ProgressiveList` (96 slots). -/
def zeroSequence (slots : Nat) : Model.Sequence :=
  { kind := 0, vector := false, max := 0, count := 0, err := none, chunk := Root.zero, used := 0,
    tree := Tree.new Root.zero slots }

/-- A zero `Vector{}`, `List{}` or `ProgressiveList{}` never panics, whatever is added to it, and
`Value()` fails with `ErrIllegalType`. -/
def ZeroSequences : Prop :=
  ∀ (slots : Nat) (vs : List Value),
    sequenceValue (zeroSequence slots) vs = some (fail .illegalType)

/-- list.go:22-48: a vector, a list and a progressive list keep the kind and the length or limit
that they are declared with, so that `SequenceErrors` speaks about the arguments of the three
functions. A vector and a list have a stack of 64 nodes, a progressive list one of 96. -/
def SequenceNew : Prop :=
  (∀ (kind : Kind) (length : UInt64),
    (Model.NewVector kind length).kind = kind ∧ (Model.NewVector kind length).vector = true ∧
      (Model.NewVector kind length).max = length ∧
      (Model.NewVector kind length).tree.stack.size = 64) ∧
  (∀ (kind : Kind) (limit : UInt64),
    (Model.NewList kind limit).kind = kind ∧ (Model.NewList kind limit).vector = false ∧
      (Model.NewList kind limit).max = limit ∧
      (Model.NewList kind limit).tree.stack.size = 64) ∧
  (∀ kind : Kind,
    (Model.NewProgressiveList kind).kind = kind ∧
      (Model.NewProgressiveList kind).vector = false ∧
      (Model.NewProgressiveList kind).max = Model.maxUint64 ∧
      (Model.NewProgressiveList kind).tree.stack.size = 96)

/-- `Build`, as a caller of the package sees it: `Root()` returns the `hash_tree_root` of the
specification and a `nil` error. -/
def BuildRoot (hp : HashPairs) : Prop :=
  ∀ (t : SszType) (x : SszValue) (root : Spec.Bytes),
    maxParam t < 2 ^ 64 → maxLength x < 2 ^ 64 →
    Spec.hashTreeRoot t x = some root →
    ∃ (v : Value) (r : Root), build hp t x = some v ∧ v.Root = (r, none) ∧ r.toList = root

/-- `BuildSound`, as a caller of the package sees it: a root that `Root()` returns with a `nil`
error is the `hash_tree_root` of the specification. -/
def BuildRootSound (hp : HashPairs) : Prop :=
  ∀ (t : SszType) (x : SszValue) (v : Value) (r : Root),
    t.legal = true → maxLength x < 2 ^ 64 → build hp t x = some v → v.Root = (r, none) →
    Spec.hashTreeRoot t x = some r.toList

/-! ## All statements -/

/-- Everything that is claimed about the models, for a model `hp` of `hashPairs`. -/
structure All (hp : HashPairs) : Prop where
  hash : Hash
  shake256 : Shake256
  zeroRoots : ZeroRoots
  rootEnvLawful : EnvLawful Model.rootEnv
  hashPairs : HashPairsCorrect hp
  chunkCount : ChunkCount
  treeDepth : TreeDepth
  mixIn : MixIn
  binaryTree : BinaryTree
  progressiveTree : ProgressiveTree
  basics : Basics
  byteVector : ByteVector hp
  byteList : ByteList hp
  progressiveByteList : ProgressiveByteList hp
  bitvector : Bitvector hp
  bitlist : Bitlist hp
  progressiveBitlist : ProgressiveBitlist hp
  listOf : ListOf
  vectorOf : VectorOf
  progressiveListOf : ProgressiveListOf
  sequenceErrors : SequenceErrors
  containerOf : ContainerOf
  containerErrors : ContainerErrors
  newProgressiveContainerLegal : NewProgressiveContainerLegal
  newProgressiveContainerPanics : NewProgressiveContainerPanics
  progressiveContainerOf : ProgressiveContainerOf
  progressiveContainerErrors : ProgressiveContainerErrors
  newUnion : NewUnion
  newCompatibleUnion : NewCompatibleUnion
  unionOf : UnionOf
  compatibleUnionOf : CompatibleUnionOf
  unionErrors : UnionErrors
  signingHash : SigningHash
  sigHash : SigHash
  build : Build hp
  buildSound : BuildSound hp
  kinds : Kinds
  kindSizes : KindSizes
  valueMethods : ValueMethods
  firstError : FirstError
  fromRootOf : FromRootOf
  zeroUnion : ZeroUnion
  zeroSequences : ZeroSequences
  sequenceNew : SequenceNew
  buildRoot : BuildRoot hp
  buildRootSound : BuildRootSound hp

/-- The package is verified, as modelled: all statements hold with `hashPairs` of
`hash_generic.go`, and with `hashPairs` of `hash_amd64.go`, whose AVX2 kernel is proved to
permute four states, whether or not the processor has AVX2. -/
def Verified : Prop :=
  All Model.hashPairs ∧ KeccakF1600x4 ∧ ∀ useAVX2 : Bool, All (Model.hashPairsAvx2 useAVX2)

end FvSsz2.Claims
