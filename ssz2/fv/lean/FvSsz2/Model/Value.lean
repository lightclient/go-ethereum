import FvSsz2.Model.Reader

/-!
# `Model.Value`: transcription of `ssz2/value.go`, `ssz2/list.go` and `ssz2/signing.go`

The functions that Merkleize bytes take the model `hp` of `hashPairs`, as the models of `reader` do.

A variadic argument is a list. A `*uint256.Int` is an `Option` of its four limbs, `nil` being
`none`. The string of `NewProgressiveContainer` is the list of its bytes.
-/

namespace FvSsz2.Model

/-! ## Basic values (value.go:117-166) -/

/-- value.go:138 `func basic(kind Kind, x uint64) Value`. -/
def basic (kind : Kind) (x : UInt64) : Value :=
  -- if x>>(8*kind.size()) != 0 { return fail(ErrRange) }
  if shr x (8 * kind.size) ≠ 0 then fail .range
  else
    -- v := Value{kind: kind}; binary.LittleEndian.PutUint64(v.root[:], x)
    { root := Root.zero.copyAt 0 (le64Bytes x), kind := kind, err := none }

/-- value.go:117 `func Bool(b bool) Value`. It is `Bool_` here, because Lean has a type `Bool`. -/
def Bool_ (b : Bool) : Value :=
  if b then basic kindBool 1 else basic kindBool 0

/-- value.go:127 `func Uint8(x uint64) Value`. -/
def Uint8 (x : UInt64) : Value := basic kindUint8 x

/-- value.go:130 `func Uint16(x uint64) Value`. -/
def Uint16 (x : UInt64) : Value := basic kindUint16 x

/-- value.go:133 `func Uint32(x uint64) Value`. -/
def Uint32 (x : UInt64) : Value := basic kindUint32 x

/-- value.go:136 `func Uint64(x uint64) Value`. -/
def Uint64 (x : UInt64) : Value := basic kindUint64 x

/-- value.go:158 `func Uint256(x *uint256.Int) Value`. -/
def Uint256 (x : Option (Vector UInt64 4)) : Value :=
  -- v := Value{kind: KindUint256}
  -- if x != nil { for i, word := range x { binary.LittleEndian.PutUint64(v.root[8*i:], word) } }
  let root :=
    match x with
    | none => Root.zero
    | some x =>
      Root.zero.copyAt 0 (le64Bytes x[0] ++ le64Bytes x[1] ++ le64Bytes x[2] ++ le64Bytes x[3])
  { root := root, kind := kindUint256, err := none }

/-- value.go:148 `func Uint128(x *uint256.Int) Value`. -/
def Uint128 (x : Option (Vector UInt64 4)) : Value :=
  -- if x != nil && x[2]|x[3] != 0 { return fail(ErrRange) }
  let overflow :=
    match x with
    | none => false
    | some x => x[2] ||| x[3] ≠ 0
  if overflow then fail .range
  else
    -- v := Uint256(x); v.kind = KindUint128
    { Uint256 x with kind := kindUint128 }

/-! ## Bytes and bits (value.go:170-270) -/

/-- value.go:249 `func totalLen[T any](limit uint64, parts [][]T) (uint64, error)`, from a count
of `n` on: the loop

    for _, part := range parts {
        size := uint64(len(part))
        if size > limit-n {
            return 0, ErrLimit
        }
        n += size
    }
-/
def totalLenFrom {T : Type} (limit : UInt64) : List (List T) → UInt64 → UInt64 × Option Err
  | [], n => (n, none)
  | part :: parts, n =>
    let size := part.length.toUInt64
    if size > limit - n then (0, some .limit)
    else totalLenFrom limit parts (n + size)

/-- value.go:249 `func totalLen[T any](limit uint64, parts [][]T) (uint64, error)`. -/
def totalLen {T : Type} (limit : UInt64) (parts : List (List T)) : UInt64 × Option Err :=
  totalLenFrom limit parts 0

/-- value.go:262 `func checkBits(length uint64, bits []byte) error`. -/
def checkBits (length : UInt64) (bits : List UInt8) : Option (Option Err) := do
  -- if uint64(len(bits)) != chunkCount(length, 8) { return ErrLength }
  let count ← chunkCount length 8
  if bits.length.toUInt64 ≠ count then some (some .length)
  else
    -- if rest := length % 8; rest != 0 && bits[len(bits)-1]>>rest != 0 { return ErrRange }
    let rest := length % 8
    if rest ≠ 0 then
      match bits.getLast? with
      -- `bits[len(bits)-1]` panics for no bytes.
      | none => none
      | some last => if last >>> rest.toUInt8 ≠ 0 then some (some .range) else some none
    else some none

/-- value.go:170 `func ByteVector(length uint64, b []byte) Value`. -/
def ByteVector (hp : HashPairs) (length : UInt64) (b : List UInt8) : Option Value :=
  if length = 0 then some (fail .illegalType)
  else if b.length.toUInt64 ≠ length then some (fail .length)
  else do
    -- n := chunkCount(length, chunkSize)
    let n ← chunkCount length chunkSize.toUInt64
    -- r := reader{parts: [][]byte{b}}
    let r : Reader := { parts := [b], index := 0, offset := 0 }
    -- return composite(r.binaryRoot(n, treeDepth(n)))
    let (_, root) ← r.binaryRoot hp n (treeDepth n)
    some (composite root)

/-- value.go:184 `func ByteList(limit uint64, parts ...[]byte) Value`. -/
def ByteList (hp : HashPairs) (limit : UInt64) (parts : List (List UInt8)) : Option Value :=
  -- n, err := totalLen(limit, parts); if err != nil { return fail(err) }
  match totalLen limit parts with
  | (_, some err) => some (fail err)
  | (n, none) => do
    let r : Reader := { parts := parts, index := 0, offset := 0 }
    -- return composite(mixIn(r.binaryRoot(chunkCount(n, chunkSize),
    --     treeDepth(chunkCount(limit, chunkSize))), n))
    let chunks ← chunkCount n chunkSize.toUInt64
    let limitChunks ← chunkCount limit chunkSize.toUInt64
    let (_, root) ← r.binaryRoot hp chunks (treeDepth limitChunks)
    some (composite (mixIn root n))

/-- `math.MaxUint64`. -/
def maxUint64 : UInt64 := 0xffffffffffffffff

/-- value.go:196 `func ProgressiveByteList(parts ...[]byte) Value`. -/
def ProgressiveByteList (hp : HashPairs) (parts : List (List UInt8)) : Option Value :=
  match totalLen maxUint64 parts with
  | (_, some err) => some (fail err)
  | (n, none) => do
    let r : Reader := { parts := parts, index := 0, offset := 0 }
    -- return composite(mixIn(r.progressiveRoot(chunkCount(n, chunkSize), 0), n))
    let chunks ← chunkCount n chunkSize.toUInt64
    let (_, root) ← r.progressiveRoot hp chunks 0
    some (composite (mixIn root n))

/-- value.go:211 `func Bitvector(length uint64, bits []byte) Value`. -/
def Bitvector (hp : HashPairs) (length : UInt64) (bits : List UInt8) : Option Value :=
  if length = 0 then some (fail .illegalType)
  else do
    match ← checkBits length bits with
    | some err => some (fail err)
    | none =>
      -- n := chunkCount(length, bitsPerChunk)
      let n ← chunkCount length bitsPerChunk.toUInt64
      let r : Reader := { parts := [bits], index := 0, offset := 0 }
      -- return composite(r.binaryRoot(n, treeDepth(n)))
      let (_, root) ← r.binaryRoot hp n (treeDepth n)
      some (composite root)

/-- value.go:227 `func Bitlist(limit, length uint64, bits []byte) Value`. -/
def Bitlist (hp : HashPairs) (limit length : UInt64) (bits : List UInt8) : Option Value :=
  if length > limit then some (fail .limit)
  else do
    match ← checkBits length bits with
    | some err => some (fail err)
    | none =>
      let r : Reader := { parts := [bits], index := 0, offset := 0 }
      -- return composite(mixIn(r.binaryRoot(chunkCount(length, bitsPerChunk),
      --     treeDepth(chunkCount(limit, bitsPerChunk))), length))
      let chunks ← chunkCount length bitsPerChunk.toUInt64
      let limitChunks ← chunkCount limit bitsPerChunk.toUInt64
      let (_, root) ← r.binaryRoot hp chunks (treeDepth limitChunks)
      some (composite (mixIn root length))

/-- value.go:239 `func ProgressiveBitlist(length uint64, bits []byte) Value`. -/
def ProgressiveBitlist (hp : HashPairs) (length : UInt64) (bits : List UInt8) : Option Value := do
  match ← checkBits length bits with
  | some err => some (fail err)
  | none =>
    let r : Reader := { parts := [bits], index := 0, offset := 0 }
    -- return composite(mixIn(r.progressiveRoot(chunkCount(length, bitsPerChunk), 0), length))
    let chunks ← chunkCount length bitsPerChunk.toUInt64
    let (_, root) ← r.progressiveRoot hp chunks 0
    some (composite (mixIn root length))

/-! ## Containers (value.go:274-344) -/

/-- The loop of `Container` (value.go:282-284):

    for i := range fields {
        t.add(&fields[i].root, 0)
    }
-/
def addRoots (t : Tree Root) : List Value → Option (Tree Root)
  | [] => some t
  | field :: fields => do
    let t ← t.add rootEnv field.root 0
    addRoots t fields

/-- value.go:274 `func Container(fields ...Value) Value`. -/
def Container (fields : List Value) : Option Value :=
  match firstError fields with
  | some err => some (fail err)
  | none =>
    if fields.length = 0 then some (fail .illegalType)
    else do
      -- var t tree[binaryStack]
      let t ← addRoots (Tree.new Root.zero 64) fields
      -- return composite(t.root(treeDepth(uint64(len(fields)))))
      let root ← t.root rootEnv (treeDepth fields.length.toUInt64)
      some (composite root)

/-- `ProgressiveContainer` (value.go:289). -/
structure ProgressiveContainer where
  /-- active_fields as a chunk -/
  active : Root
  /-- number of active_fields -/
  length : Nat
  /-- number of those that are 1 -/
  fields : Nat
  deriving DecidableEq, Repr

/-- The loop of `NewProgressiveContainer` (value.go:305-314), from `i` on, with `todo` iterations
left:

    for i := range c.length {
        switch activeFields[i] {
        case '0':
        case '1':
            c.active[i/8] |= 1 << (i % 8)
            c.fields++
        default:
            panic(...)
        }
    }
-/
def newProgressiveContainerLoop (activeFields : List UInt8) :
    Nat → Nat → ProgressiveContainer → Option ProgressiveContainer
  | 0, _, c => some c
  | todo + 1, i, c => do
    let entry ← activeFields[i]?
    if entry = 0x30 then newProgressiveContainerLoop activeFields todo (i + 1) c
    else if entry = 0x31 then do
      let byte ← c.active[i / 8]?
      if h : i / 8 < 40 then
        let active := c.active.set (i / 8) (byte ||| (1 : UInt8) <<< (i % 8).toUInt8)
        newProgressiveContainerLoop activeFields todo (i + 1)
          { c with active := active, fields := c.fields + 1 }
      else none
    else none

/-- value.go:300 `func NewProgressiveContainer(activeFields string) ProgressiveContainer`. -/
def NewProgressiveContainer (activeFields : List UInt8) : Option ProgressiveContainer :=
  -- c := ProgressiveContainer{length: len(activeFields)}
  let c : ProgressiveContainer := { active := Root.zero, length := activeFields.length, fields := 0 }
  -- if c.length == 0 || c.length > bitsPerChunk || activeFields[c.length-1] != '1' { panic(...) }
  if c.length = 0 ∨ c.length > bitsPerChunk ∨ activeFields.getLast? ≠ some 0x31 then none
  else newProgressiveContainerLoop activeFields c.length 0 c

/-- The loop of `ProgressiveContainer.Value` (value.go:333-340), from `i` on, with `todo`
iterations left:

    for i := range c.length {
        if c.active[i/8]>>(i%8)&1 == 0 {
            t.add(&zeroRoots[0], 0)
            continue
        }
        t.add(&fields[0].root, 0)
        fields = fields[1:]
    }
-/
def progressiveContainerLoop (c : ProgressiveContainer) :
    Nat → Nat → Tree Root → List Value → Option (Tree Root)
  | 0, _, t, _ => some t
  | todo + 1, i, t, fields => do
    let byte ← c.active[i / 8]?
    if byte >>> (i % 8).toUInt8 &&& 1 = 0 then do
      let t ← t.add rootEnv zeroRoots[0] 0
      progressiveContainerLoop c todo (i + 1) t fields
    else
      match fields with
      -- `fields[0]` panics for no fields.
      | [] => none
      | field :: fields => do
        let t ← t.add rootEnv field.root 0
        progressiveContainerLoop c todo (i + 1) t fields

/-- value.go:321 `func (c ProgressiveContainer) Value(fields ...Value) Value`. -/
def ProgressiveContainer.Value (c : ProgressiveContainer) (fields : List Model.Value) :
    Option Model.Value :=
  match firstError fields with
  | some err => some (fail err)
  | none =>
    if c.length = 0 then some (fail .illegalType)
    else if fields.length ≠ c.fields then some (fail .length)
    else do
      -- t := tree[binaryStack]{progressive: true}
      let t ← progressiveContainerLoop c c.length 0 (Tree.new Root.zero 64 true) fields
      -- root := t.root(0); hash(&root, &root, &c.active)
      let root ← t.root rootEnv 0
      some (composite (hash root c.active))

/-! ## Unions (value.go:347-420) -/

/-- `maxSelector` (value.go:347). -/
def maxSelector : Nat := 127

/-- `Union` (value.go:351). It is `UnionType` here, because Lean has a class `Union`. -/
structure UnionType where
  /-- the bit of every selector that has a type -/
  options : Vector UInt64 2
  /-- selector 0 stands for None (the field `none` of the Go struct) -/
  hasNone : Bool
  deriving DecidableEq, Repr

/-- The zero `Union{}`. -/
def UnionType.zero : UnionType := ⟨Vector.replicate 2 0, false⟩

/-- The index `selector/64` of `Union.has` is in range of `options [2]uint64`, given the check
`selector <= maxSelector` before it. -/
theorem UnionType.has_index {selector : UInt64} (le : selector ≤ maxSelector.toUInt64) :
    (selector / 64).toNat < 2 := by
  have : selector.toNat ≤ 127 := UInt64.le_iff_toNat_le.mp le
  rw [UInt64.toNat_div, show (64 : UInt64).toNat = 64 from rfl]
  omega

/-- value.go:395 `func (u *Union) has(selector uint64) bool`. It cannot panic: the index
expression needs the proof `has_index`, so that the model does not compile without the check
before it. -/
def UnionType.has (u : UnionType) (selector : UInt64) : Bool :=
  -- return selector <= maxSelector && u.options[selector/64]>>(selector%64)&1 == 1
  if le : selector ≤ maxSelector.toUInt64 then
    u.options[(selector / 64).toNat]'(has_index le) >>> (selector % 64) &&& 1 == 1
  else false

/-- `u.options[i/64] |= 1 << (i % 64)`. The index is in range for `i < 128`. -/
def UnionType.setOption (u : UnionType) (i : Nat) : Option UnionType :=
  if h : i / 64 < 2 then
    some { u with options := u.options.set (i / 64) (u.options[i / 64] ||| (1 : UInt64) <<< (i % 64).toUInt64) }
  else none

/-- The loop of `NewUnion` (value.go:366-368), from `i` on, with `todo` iterations left:

    for i := range options {
        u.options[i/64] |= 1 << (i % 64)
    }
-/
def newUnionLoop : Nat → Nat → UnionType → Option UnionType
  | 0, _, u => some u
  | todo + 1, i, u => do
    let u ← u.setOption i
    newUnionLoop todo (i + 1) u

/-- value.go:361 `func NewUnion(options int, hasNone bool) Union`. -/
def NewUnion (options : Int) (hasNone : Bool) : Option UnionType :=
  -- if options < 1 || options > maxSelector+1 || hasNone && options == 1 { panic(...) }
  if options < 1 ∨ options > maxSelector + 1 ∨ (hasNone ∧ options = 1) then none
  else do
    let u ← newUnionLoop options.toNat 0 UnionType.zero
    -- if hasNone { u.options[0] &^= 1; u.none = true }
    if hasNone then
      some { options := u.options.set 0 (u.options[0] &&& ~~~(1 : UInt64)), hasNone := true }
    else some u

/-- The loop of `NewCompatibleUnion` (value.go:386-391):

    for _, s := range selectors {
        if s < 1 || s > maxSelector || u.has(uint64(s)) {
            panic(...)
        }
        u.options[s/64] |= 1 << (s % 64)
    }
-/
def newCompatibleUnionLoop : List UInt8 → UnionType → Option UnionType
  | [], u => some u
  | s :: selectors, u =>
    if s < 1 ∨ s > maxSelector.toUInt8 ∨ u.has s.toUInt64 then none
    else do
      let u ← u.setOption s.toNat
      newCompatibleUnionLoop selectors u

/-- value.go:381 `func NewCompatibleUnion(selectors ...uint8) Union`. -/
def NewCompatibleUnion (selectors : List UInt8) : Option UnionType :=
  -- if len(selectors) == 0 { panic(...) }
  if selectors.length = 0 then none
  else newCompatibleUnionLoop selectors UnionType.zero

/-- value.go:402 `func (u Union) Value(selector uint64, v Value) Value`. -/
def UnionType.Value (u : UnionType) (selector : UInt64) (v : Model.Value) : Model.Value :=
  match v.Err with
  | some err => fail err
  | none =>
    if ¬ u.has selector then fail .selector
    else composite (mixIn v.root selector)

/-- value.go:414 `func (u Union) None() Value`. -/
def UnionType.None (u : UnionType) : Model.Value :=
  if ¬ u.hasNone then fail .selector
  else composite (mixIn Root.zero 0)

/-! ## Vectors and lists (list.go) -/

/-- `sequence[S]` (list.go:58). The stack of `tree` has the size of `S`. -/
structure Sequence where
  /-- of every element -/
  kind : Kind
  /-- it has max elements, and its length is not mixed in -/
  vector : Bool
  /-- a list has up to max elements -/
  max : UInt64
  /-- elements so far -/
  count : UInt64
  /-- the first error, after which elements are ignored -/
  err : Option Err
  /-- the last elements, which do not fill a chunk yet -/
  chunk : Root
  /-- bytes used in chunk -/
  used : Nat
  tree : Tree Root

/-- list.go:26 `func NewVector(elem Kind, length uint64) Vector`. -/
def NewVector (elem : Kind) (length : UInt64) : Sequence :=
  { kind := elem, vector := true, max := length, count := 0, err := none, chunk := Root.zero,
    used := 0, tree := Tree.new Root.zero 64 }

/-- list.go:35 `func NewList(elem Kind, limit uint64) List`. -/
def NewList (elem : Kind) (limit : UInt64) : Sequence :=
  { kind := elem, vector := false, max := limit, count := 0, err := none, chunk := Root.zero,
    used := 0, tree := Tree.new Root.zero 64 }

/-- list.go:44 `func NewProgressiveList(elem Kind) ProgressiveList`. -/
def NewProgressiveList (elem : Kind) : Sequence :=
  { kind := elem, vector := false, max := maxUint64, count := 0, err := none, chunk := Root.zero,
    used := 0, tree := Tree.new Root.zero 96 true }

/-- list.go:82 `func (s *sequence[S]) append(elem *Value) error`: the new value of `*s` and the
error. -/
def Sequence.append (s : Sequence) (elem : Model.Value) : Option (Sequence × Option Err) :=
  match elem.Err with
  | some err => some (s, some err)
  | none =>
    if elem.kind ≠ s.kind then some (s, some .elementType)
    else if s.count = s.max ∧ s.vector then some (s, some .length)
    else if s.count = s.max then some (s, some .limit)
    else
      -- s.count++
      let s := { s with count := s.count + 1 }
      -- size := s.kind.size()
      let size := s.kind.size
      -- s.used += copy(s.chunk[s.used:], elem.root[:size])
      -- `s.chunk[s.used:]` panics for more than 40 bytes used.
      if chunkSize < s.used then none
      else
        let src := elem.root.toList.take size
        let s := { s with chunk := s.chunk.copyAt s.used src,
                          used := s.used + min (chunkSize - s.used) src.length }
        -- if s.used+size > chunkSize { s.tree.add(&s.chunk, 0); s.chunk, s.used = Root{}, 0 }
        if s.used + size > chunkSize then do
          let tree ← s.tree.add rootEnv s.chunk 0
          some ({ s with tree := tree, chunk := Root.zero, used := 0 }, none)
        else some (s, none)

/-- list.go:76 `func (s *sequence[S]) Append(elem Value)`: the new value of `*s`. -/
def Sequence.Append (s : Sequence) (elem : Model.Value) : Option Sequence :=
  -- if s.err == nil { s.err = s.append(&elem) }
  if s.err = none then (s.append elem).map fun (s, err) => { s with err := err }
  else some s

/-- list.go:108 `func (s *sequence[S]) Value() Value`. It does not change `*s`. -/
def Sequence.Value (s : Sequence) : Option Model.Value :=
  -- size := s.kind.size()
  let size := s.kind.size
  if size = 0 ∨ (s.vector ∧ s.max = 0) then some (fail .illegalType)
  else
    match s.err with
    | some err => some (fail err)
    | none =>
      if s.vector ∧ s.count ≠ s.max then some (fail .length)
      else do
        -- depth = treeDepth(chunkCount(s.max, uint64(chunkSize/size)))
        let chunks ← chunkCount s.max (chunkSize / size).toUInt64
        let depth := treeDepth chunks
        -- if s.used == 0 { root = s.tree.root(depth) }
        -- else { t := s.tree; t.add(&s.chunk, 0); root = t.root(depth) }
        let root ←
          if s.used = 0 then s.tree.root rootEnv depth
          else (s.tree.add rootEnv s.chunk 0).bind fun t => t.root rootEnv depth
        -- if !s.vector { root = mixIn(root, s.count) }
        let root := if ¬ s.vector then mixIn root s.count else root
        some (composite root)

/-! ## Signing hashes (signing.go) -/

/-- `signingPrefix` (signing.go:21). -/
def signingPrefix : UInt8 := 0x81

/-- `Domain` (signing.go:24): `type Domain [40]byte`. -/
abbrev Domain := Vector UInt8 40

/-- `DomainType` (signing.go:27): `type DomainType [4]byte`. -/
abbrev DomainType := Vector UInt8 4

/-- signing.go:31 `func SigningHash(v Value, domain Domain) (Root, error)`. -/
def SigningHash (v : Value) (domain : Domain) : Option (Root × Option Err) :=
  match v.Root with
  | (_, some err) => some (Root.zero, some err)
  | (root, none) =>
    -- preimage[0] = signingPrefix; copy(preimage[1:], root[:]); copy(preimage[1+len(root):], domain[:])
    (shake256 (signingPrefix :: (root.toList ++ domain.toList))).map fun hash => (hash, none)

/-- signing.go:45 `func SigHash(v Value, domainType DomainType) (Root, error)`. -/
def SigHash (v : Value) (domainType : DomainType) : Option (Root × Option Err) :=
  -- var domain Domain; copy(domain[:], domainType[:])
  SigningHash v (Root.zero.copyAt 0 domainType.toList)

end FvSsz2.Model
