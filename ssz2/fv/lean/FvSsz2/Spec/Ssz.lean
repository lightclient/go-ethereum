import FvSsz2.Spec.Merkle

/-!
# `Spec.Ssz`: `hash_tree_root` under `Hasher.shake256_320`

A transcription of the Merkleization of the SSZ specification
(consensus-specs `ssz/simple-serialize.md`, section "Merkleization") as extended by EIP-7916
(progressive lists and bitlists), EIP-7495 (progressive containers), EIP-8016 (compatible unions)
and EIP-8526 (the hash function and `BYTES_PER_CHUNK = 40`).

It defines the root of a value of a type. It defines no serialization.
-/

namespace FvSsz2.Spec

/-! ## Helper functions -/

/-- The groups of `k` consecutive elements of a list: group `i` holds the elements `i * k` to
`(i + 1) * k - 1`. "The last group can hold fewer, and no values give no group." -/
def groups {α : Type} (k : Nat) (l : List α) : List (List α) :=
  (List.range (l.length.ceilDiv k)).map fun i => (l.drop (i * k)).take k

/-- `pack(values)` of EIP-8526, for values of a basic type of `size` bytes, given as numbers:

1. "Partition `values` into groups of `BYTES_PER_CHUNK // size_of(B)` objects; the last group can
   hold fewer, and no values give no group."
2. "Serialize each group into bytes and right-pad with zeroes to `BYTES_PER_CHUNK` bytes."
3. "Return the chunks." -/
def pack (size : Nat) (values : List Nat) : List Bytes :=
  (groups (bytesPerChunk / size) values).map fun group =>
    padRight bytesPerChunk (group.flatMap (uintBytes size))

/-- The number whose bit `i`, counted from the least significant one, is `bits[i]`. -/
def bitsValue : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * bitsValue bs

/-- `pack_bits(bits)`: "get `bitfield_bytes` by packing them in bytes and aligning to the start.
The length-delimiting bit for bitlists is excluded. Then return `pack(bitfield_bytes)`."

Bit `i` is bit `i % 8` of byte `i / 8`, counted from the least significant one. -/
def packBits (bits : List Bool) : List Bytes :=
  pack 1 ((groups 8 bits).map bitsValue)

/-- `chunk_count(type)` of EIP-8526 for `List[B, N]` and `Vector[B, N]`, where `B` is a basic type
of `size` bytes: "`(N + n - 1) // n`, where `n = BYTES_PER_CHUNK // size_of(B)`". -/
def chunkCountBasic (size n : Nat) : Nat :=
  n.ceilDiv (bytesPerChunk / size)

/-- `chunk_count(type)` of EIP-8526 for `Bitlist[N]` and `Bitvector[N]`:
"`(N + 8 * BYTES_PER_CHUNK - 1) // (8 * BYTES_PER_CHUNK)`". -/
def chunkCountBits (n : Nat) : Nat :=
  n.ceilDiv (8 * bytesPerChunk)

/-- `mix_in_active_fields` of EIP-7495: "Given a Merkle root `root` and an `active_fields`
configuration return `hash(root, merkleize(pack_bits(active_fields), limit=1))`." -/
def mixInActiveFields (root : Bytes) (activeFields : List Bool) : Option Bytes :=
  (merkleize (packBits activeFields) (some 1)).map (hash root)

/-- The `field_roots` of a progressive container (EIP-7495): "`hash_tree_root(field)` for each
active position and a zeroed chunk for each inactive position". The `n`-th root goes to the
position of the `n`-th `1`. -/
def placeFields : List Bool → List Bytes → List Bytes
  | [], _ => []
  | false :: active, roots => zeroChunk :: placeFields active roots
  | true :: active, root :: roots => root :: placeFields active roots
  | true :: active, [] => zeroChunk :: placeFields active []

/-! ## Types and values -/

/-- A basic type. `byte` is `uint8`. -/
inductive BasicType where
  | boolean
  | uint8
  | uint16
  | uint32
  | uint64
  | uint128
  | uint256
  deriving DecidableEq, Repr

/-- `size_of(B)`: "the length, in bytes, of the serialized form of the basic type". -/
def BasicType.size : BasicType → Nat
  | .boolean => 1
  | .uint8 => 1
  | .uint16 => 2
  | .uint32 => 4
  | .uint64 => 8
  | .uint128 => 16
  | .uint256 => 32

/-- An SSZ type whose composite types all have `hash=Hasher.shake256_320`. -/
inductive SszType where
  | basic (b : BasicType)
  /-- `Vector[elem, length]`; `ByteVector[N]` is `Vector[byte, N]`. -/
  | vector (elem : SszType) (length : Nat)
  /-- `List[elem, limit]`; `ByteList[N]` is `List[byte, N]`. -/
  | list (elem : SszType) (limit : Nat)
  /-- `ProgressiveList[elem]` of EIP-7916; `ProgressiveByteList` is `ProgressiveList[byte]`. -/
  | progressiveList (elem : SszType)
  | bitvector (length : Nat)
  | bitlist (limit : Nat)
  /-- `ProgressiveBitlist` of EIP-7916. -/
  | progressiveBitlist
  | container (fields : List SszType)
  /-- `ProgressiveContainer(active_fields)` of EIP-7495, with the types of its fields in order. -/
  | progressiveContainer (activeFields : List Bool) (fields : List SszType)
  /-- `Union[type_0, type_1, ...]`, where `none` is the `None` type option. -/
  | union (options : List (Option SszType))
  /-- `CompatibleUnion({selector: type})` of EIP-8016. -/
  | compatibleUnion (options : List (Nat × SszType))
  deriving Repr

/-- A value of an SSZ type. -/
inductive SszValue where
  | boolean (b : Bool)
  | uint (n : Nat)
  /-- The elements of a vector, list or progressive list. -/
  | sequence (elements : List SszValue)
  /-- The bits of a bitvector, bitlist or progressive bitlist, without a delimiting bit. -/
  | bits (bits : List Bool)
  /-- The fields of a container or progressive container, in order. -/
  | container (fields : List SszValue)
  /-- `value.selector` and `value.value` of a union, where `none` is `None`; `value.selector` and
  `value.data` of a compatible union. -/
  | union (selector : Nat) (value : Option SszValue)
  deriving Repr

/-- The number that a basic object serializes to, as a little-endian integer of `size_of(B)`
bytes, if the object is of the basic type: `0` or `1` for a boolean, and `n < 256 ^ size_of(B)`
for an unsigned integer. -/
def basicValue : BasicType → SszValue → Option Nat
  | .boolean, .boolean b => some b.toNat
  | .boolean, _ => none
  | b, .uint n => if n < 256 ^ b.size then some n else none
  | _, _ => none

/-- The numbers of a list of basic objects, if all of them are of the basic type. -/
def basicValues (b : BasicType) (values : List SszValue) : Option (List Nat) :=
  values.mapM (basicValue b)

/-! ## Illegal types -/

/-- The `active_fields` of a `ProgressiveContainer` with `fieldCount` fields are legal (EIP-7495):
the container has fields, at most `8 * BYTES_PER_CHUNK` entries in `active_fields`, the last of
which is `1`, and as many `1` entries as fields. -/
def activeFieldsLegal (activeFields : List Bool) (fieldCount : Nat) : Bool :=
  fieldCount ≠ 0 && activeFields.length ≤ 8 * bytesPerChunk &&
    activeFields.getLast? == some true && activeFields.count true == fieldCount

/-- The selectors of a `CompatibleUnion` are legal (EIP-8016): there is one, each is in the range
of `1` to `127`, and none is used twice. -/
def selectorsLegal (selectors : List Nat) : Bool :=
  selectors.length ≠ 0 && selectors.all (fun s => 1 ≤ s && s ≤ 127) && selectors.Nodup

mutual

/-- The type is legal (SSZ specification, "Illegal types", with EIP-7495 and EIP-8016):

* "Empty vector types (`Vector[type, 0]`, `BitVector[0]`) are illegal."
* "Containers with no fields are illegal."
* The `active_fields` of a progressive container are as `activeFieldsLegal` says.
* A union has "at least 1 type option", `None` is "only legal as the first option", it has "at
  least 2 type options if the first is `None`", and no "selectors above 127".
* The selectors of a compatible union are as `selectorsLegal` says.
* The types that a type is made of are legal.

Three rules are not those of the texts:

* A compatible union whose type options are not compatible with each other is illegal in
  EIP-8016 ("a type option that has incompatible Merkleization with another type option"), and
  legal here. The rule needs the names of the fields of containers, which `SszType` does not
  have. The root of a value of a legal type is not affected.
* The SSZ specification limits `active_fields` to 256 entries, and EIP-7495 to
  `8 * BYTES_PER_CHUNK`, which is 320 with the chunks of EIP-8526. This definition follows
  EIP-7495.
* A union with more than 128 type options is illegal here. The SSZ specification only says that
  it "Should not use selectors above 127". -/
def SszType.legal : SszType → Bool
  | .basic _ => true
  | .vector elem length => length ≠ 0 && elem.legal
  | .list elem _ => elem.legal
  | .progressiveList elem => elem.legal
  | .bitvector length => length ≠ 0
  | .bitlist _ => true
  | .progressiveBitlist => true
  | .container fields => fields.length ≠ 0 && typesLegal fields
  | .progressiveContainer activeFields fields =>
    activeFieldsLegal activeFields fields.length && typesLegal fields
  | .union options =>
    options.length ≠ 0 && options.length ≤ 128 && optionsLegal options false
  | .compatibleUnion options =>
    selectorsLegal (options.map Prod.fst) && pairsLegal options

/-- All types of the list are legal. -/
def typesLegal : List SszType → Bool
  | [] => true
  | type :: types => type.legal && typesLegal types

/-- The type options of a union are legal, where `rest` tells that they are not the first ones:
`None` is the first option only, and then not the only one. -/
def optionsLegal : List (Option SszType) → Bool → Bool
  | [], _ => true
  | none :: options, rest => !rest && options.length ≠ 0 && optionsLegal options true
  | some type :: options, _ => type.legal && optionsLegal options true

/-- The type options of a compatible union are legal. -/
def pairsLegal : List (Nat × SszType) → Bool
  | [] => true
  | (_, type) :: options => type.legal && pairsLegal options

end

/-! ## `hash_tree_root` -/

mutual

/-- `hash_tree_root(value)` for a `value` of a legal type. It is `none` if `value` is not a value
of the type. -/
def merkleRoot : SszType → SszValue → Option Bytes
  -- "`merkleize(pack(value))` if `value` is a basic object or a vector of basic objects."
  | .basic b, value =>
    (basicValue b value).bind fun n => merkleize (pack b.size [n])
  | .vector (.basic b) length, .sequence elements =>
    if elements.length ≠ length then none
    else (basicValues b elements).bind fun ns => merkleize (pack b.size ns)
  -- "`merkleize([hash_tree_root(element) for element in value])` if `value` is a vector of
  -- composite objects or a container."
  | .vector elem length, .sequence elements =>
    if elements.length ≠ length then none
    else (elementRoots elem elements).bind fun roots => merkleize roots
  -- "`mix_in_length(merkleize(pack(value), limit=chunk_count(type)), len(value))` if `value` is a
  -- list of basic objects."
  | .list (.basic b) limit, .sequence elements =>
    if limit < elements.length then none
    else (basicValues b elements).bind fun ns =>
      (merkleize (pack b.size ns) (some (chunkCountBasic b.size limit))).map
        fun root => mixInLength root elements.length
  -- "`mix_in_length(merkleize([hash_tree_root(element) for element in value],
  -- limit=chunk_count(type)), len(value))` if `value` is a list of composite objects."
  | .list elem limit, .sequence elements =>
    if limit < elements.length then none
    else (elementRoots elem elements).bind fun roots =>
      (merkleize roots (some limit)).map fun root => mixInLength root elements.length
  -- "`mix_in_length(merkleize_progressive(pack(value)), len(value))` if `value` is a progressive
  -- list of basic objects."
  | .progressiveList (.basic b), .sequence elements =>
    (basicValues b elements).map fun ns =>
      mixInLength (merkleizeProgressive (pack b.size ns)) elements.length
  -- "`mix_in_length(merkleize_progressive([hash_tree_root(element) for element in value]),
  -- len(value))` if `value` is a progressive list of composite objects."
  | .progressiveList elem, .sequence elements =>
    (elementRoots elem elements).map fun roots =>
      mixInLength (merkleizeProgressive roots) elements.length
  -- "`merkleize(pack_bits(value), limit=chunk_count(type))` if `value` is a bitvector."
  | .bitvector length, .bits bits =>
    if bits.length ≠ length then none
    else merkleize (packBits bits) (some (chunkCountBits length))
  -- "`mix_in_length(merkleize(pack_bits(value), limit=chunk_count(type)), len(value))` if `value`
  -- is a bitlist."
  | .bitlist limit, .bits bits =>
    if limit < bits.length then none
    else (merkleize (packBits bits) (some (chunkCountBits limit))).map
      fun root => mixInLength root bits.length
  -- "`mix_in_length(merkleize_progressive(pack_bits(value)), len(value))` if `value` is a
  -- progressive bitlist."
  | .progressiveBitlist, .bits bits =>
    some (mixInLength (merkleizeProgressive (packBits bits)) bits.length)
  | .container types, .container fields =>
    (fieldRoots types fields).bind fun roots => merkleize roots
  -- "`mix_in_active_fields(merkleize_progressive(field_roots), get_active_fields(value))` if
  -- `value` is a progressive container" (EIP-7495).
  | .progressiveContainer activeFields types, .container fields =>
    (fieldRoots types fields).bind fun roots =>
      mixInActiveFields (merkleizeProgressive (placeFields activeFields roots)) activeFields
  -- "`mix_in_selector(Bytes32(), 0)` if `value` is of union type, and `value.value` is `None`",
  -- where "the zero value `Bytes32()` in the root of the `None` option of a `Union` is the zero
  -- value of the root type of `H`" (EIP-8526).
  | .union options, .union selector none =>
    match options.head? with
    | some none => if selector = 0 then some (mixInSelector zeroChunk 0) else none
    | _ => none
  -- "`mix_in_selector(hash_tree_root(value.value), value.selector)` if `value` is of union type,
  -- and `value.value` is not `None`."
  | .union options, .union selector (some value) =>
    match options[selector]? with
    | some (some option) => (merkleRoot option value).map fun root => mixInSelector root selector
    | _ => none
  -- "`mix_in_selector(hash_tree_root(value.data), value.selector)` if `value` is of compatible
  -- union type" (EIP-8016).
  | .compatibleUnion options, .union selector (some data) =>
    match options.lookup selector with
    | some option => (merkleRoot option data).map fun root => mixInSelector root selector
    | none => none
  | _, _ => none

/-- `[hash_tree_root(element) for element in value]` for elements of one type. -/
def elementRoots (elem : SszType) : List SszValue → Option (List Bytes)
  | [] => some []
  | value :: values =>
    (merkleRoot elem value).bind fun root =>
      (elementRoots elem values).map fun roots => root :: roots

/-- `[hash_tree_root(element) for element in value]` for the fields of a container, each of its
own type. It is `none` unless there is one value for every type. -/
def fieldRoots : List SszType → List SszValue → Option (List Bytes)
  | [], [] => some []
  | type :: types, value :: values =>
    (merkleRoot type value).bind fun root =>
      (fieldRoots types values).map fun roots => root :: roots
  | _, _ => none

end

/-- `hash_tree_root(value)` for a `value` of the type, under `Hasher.shake256_320`. It is `none` if
the type is illegal in the sense of `SszType.legal`, or if `value` is not a value of the type. -/
def hashTreeRoot (type : SszType) (value : SszValue) : Option Bytes :=
  if type.legal then merkleRoot type value else none

/-! ## Signing hashes (EIP-6493) -/

/-- `SHAKE256_320_SSZ_SIGNING_PREFIX`. -/
def signingPrefix : UInt8 := 0x81

/-- `compute_signing_hash(ssz_object, domain)` of EIP-6493, given `hash_tree_root(ssz_object)`:
`Hasher.shake256_320(SHAKE256_320_SSZ_SIGNING_PREFIX + signing_data.encode_bytes())`, where the
serialization of `SigningData(object_root, domain)`, a container of two fixed-size fields of 40
bytes, is `object_root + domain`. -/
def computeSigningHash (objectRoot domain : Bytes) : Bytes :=
  shake256_320 (signingPrefix :: (objectRoot ++ domain))

/-- `compute_ssz_sig_hash(ssz_object, domain_type)` of EIP-6493, given
`hash_tree_root(ssz_object)`: `compute_signing_hash(ssz_object, Domain(domain_type + b'\x00' * 36))`. -/
def computeSszSigHash (objectRoot domainType : Bytes) : Bytes :=
  computeSigningHash objectRoot (domainType ++ List.replicate 36 0)

end FvSsz2.Spec
