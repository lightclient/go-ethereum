import FvSsz2.Claims

/-!
# Executable instances of the claims

A build of a mutant says whether the proofs go through. If they do not, it does not say why: the
statement can be false for the mutant, or the statement still holds and only the script of a proof
does not fit the changed definition. This program tells the two apart where it can. It evaluates
instances of every statement of `FvSsz2/Claims.lean`, and prints the name of each claim that has a
false one.

    cd lean && lake env lean --run ../mutation/Check.lean [model]

It ends with the line `done`. For the models as they are, that line is all it prints. With the name
of a model file, such as `Value`, it leaves out the claims that do not depend on that file.

An instance is the statement for one input, with the definitions of the mutant on both sides, as
the statement has them: `v = fail .limit` is about the `fail` of the mutant. The values of elements
and fields are built from the specification, so that the hypotheses of a claim hold whatever the
mutant does. These are tests: a claim that is not printed can still be false.
-/

namespace FvSsz2.Mutation

open EthLib.Serialization.Ssz (depthFor progressiveRoot)
open Model (Root Value Kind Env Tree HashPairs composite fail)
open Spec (SszType SszValue BasicType Bytes)

/-! ## Inputs -/

/-- A byte that depends on two numbers. -/
def byte (seed i : Nat) : UInt8 :=
  UInt8.ofNat ((seed * 7919 + i + 1) * 2654435761 % 2 ^ 32 / 2 ^ 13)

/-- `n` bytes. -/
def bytes (seed n : Nat) : List UInt8 :=
  (List.range n).map (byte seed)

/-- A node that is not zero. -/
def node (seed : Nat) : Root :=
  Vector.ofFn fun i => byte seed i.val

/-- The root with the given bytes, if there are 40. -/
def toRoot (b : Bytes) : Option Root :=
  if h : b.length = 40 then some ⟨b.toArray, by simpa using h⟩ else none

/-! ## The specification, for large limits as well -/

/-- `zeroRoot h zero d` for `d` up to 64. -/
def zeroTable {α : Type} (h : α → α → α) (zero : α) : Array α :=
  (List.range 64).foldl (fun table _ =>
    let below := table.back?.getD zero
    table.push (h below below)) #[zero]

/-- `subtreeRoot h d leaves`, where leaf `i` is the node at position `lo + i` of the list, and zero
if there is none. A subtree without nodes is looked up in the table of zeroed trees. -/
def sparseRoot {α : Type} [Inhabited α] (h : α → α → α) (zeros : Array α) :
    Nat → Nat → List (Nat × α) → α
  | 0, _, nodes => (nodes.head?.map Prod.snd).getD zeros[0]!
  | d + 1, lo, nodes =>
    if nodes.isEmpty then zeros[d + 1]!
    else
      let mid := lo + 2 ^ d
      h (sparseRoot h zeros d lo (nodes.filter fun n => n.1 < mid))
        (sparseRoot h zeros d mid (nodes.filter fun n => mid ≤ n.1))

/-- The nodes with their positions, the first of which is `at_`. -/
def positions {α : Type} (at_ : Nat) (nodes : List α) : List (Nat × α) :=
  (List.range nodes.length).map (at_ + ·) |>.zip nodes

def specZeros : Array Bytes :=
  zeroTable Spec.hash Spec.zeroChunk

/-- `Spec.merkleize chunks (some limit)`, computed with `sparseRoot`. -/
def merkleizeSparse (chunks : List Bytes) (limit : Nat) : Option Bytes :=
  if limit < chunks.length then none
  else some (sparseRoot Spec.hash specZeros (depthFor limit) 0 (positions 0 chunks))

/-- `Spec.hashTreeRoot`. For a vector, list or bitlist whose tree has more than 16 leaves, it follows
`Spec.merkleRoot` with `merkleizeSparse`, because the specification hashes every node of a tree. -/
def specRoot (t : SszType) (x : SszValue) : Option Bytes :=
  let wide := 16
  match t, x with
  | .vector (.basic b) length, .sequence xs =>
    let capacity := Spec.chunkCountBasic b.size length
    if capacity ≤ wide then Spec.hashTreeRoot t x
    else if xs.length ≠ length then none
    else (Spec.basicValues b xs).bind fun ns => merkleizeSparse (Spec.pack b.size ns) capacity
  | .list (.basic b) limit, .sequence xs =>
    let capacity := Spec.chunkCountBasic b.size limit
    if capacity ≤ wide then Spec.hashTreeRoot t x
    else if limit < xs.length then none
    else (Spec.basicValues b xs).bind fun ns =>
      (merkleizeSparse (Spec.pack b.size ns) capacity).map (Spec.mixInLength · xs.length)
  | .list elem limit, .sequence xs =>
    if limit ≤ wide ∨ elem.legal = false then Spec.hashTreeRoot t x
    else if limit < xs.length then none
    else (Spec.elementRoots elem xs).bind fun roots =>
      (merkleizeSparse roots limit).map (Spec.mixInLength · xs.length)
  | .bitlist limit, .bits bits =>
    let capacity := Spec.chunkCountBits limit
    if capacity ≤ wide then Spec.hashTreeRoot t x
    else if limit < bits.length then none
    else (merkleizeSparse (Spec.packBits bits) capacity).map (Spec.mixInLength · bits.length)
  | _, _ => Spec.hashTreeRoot t x

/-- `Claims.Represents v t x`. -/
def represents (v : Value) (t : SszType) (x : SszValue) : Bool :=
  v.kind == kindOf t && specRoot t x == some v.root.toList

/-- `Claims.IsRootOf v t x`. The bytes of the root determine it. -/
def isRootOf (v : Value) (t : SszType) (x : SszValue) : Bool :=
  match (specRoot t x).bind toRoot with
  | some root => v == composite root
  | none => false

/-- `∃ root, v = composite root`. -/
def isComposite (v : Value) : Bool :=
  v == composite v.root

/-- The value `v` with `Represents v t x`. -/
def valueOf (t : SszType) (x : SszValue) : Value :=
  { root := ((specRoot t x).bind toRoot).getD (Vector.replicate 40 0), kind := kindOf t, err := none }

/-! ## The hash function -/

def hashOk (left right : Root) : Bool :=
  (Model.hash left right).toList == Spec.hash left.toList right.toList

def shake256Ok (data : List UInt8) : Bool :=
  (Model.shake256 data).map Vector.toList ==
    if data.length < 136 then some (Spec.shake256_320 data) else none

def zeroRootsOk : Bool :=
  (List.finRange 65).all fun d => some Model.zeroRoots[d].toList == specZeros[d.val]?

def rootEnvOk : Bool :=
  let env := Model.rootEnv
  let zeros := zeroTable env.hash env.zero
  (List.finRange 65).all fun d => some env.zeroRoots[d] == zeros[d.val]?

/-- `Claims.HashPairsCorrect hp` for `n` pairs of an array of `size` nodes. -/
def hashPairsOk (hp : HashPairs) (size n : Nat) : Bool :=
  let nodes := (Array.range size).map node
  match hp nodes n with
  | none => false
  | some out =>
    out.size == nodes.size && (List.range size).all fun i =>
      if i < n then
        out[i]? == some (Model.hash (nodes.getD (2 * i) Root.zero) (nodes.getD (2 * i + 1) Root.zero))
      else out[i]? == nodes[i]?

def keccakOk (seed : Nat) : Bool :=
  let word (i j : Nat) : UInt64 :=
    (bytes (seed + 25 * j + i) 8).foldl (fun acc b => acc * 256 + b.toUInt64) 0
  let a : Model.Lanes4 := Vector.ofFn fun i => Vector.ofFn fun j => word i.val j.val
  let out := Model.keccakF1600x4 a Model.roundConstants
  (List.finRange 4).all fun j =>
    (Vector.ofFn fun i : Fin 25 => out[i][j]) == Model.f1600 (Vector.ofFn fun i : Fin 25 => a[i][j])

/-! ## Helpers -/

/-- Numbers at the ends of the ranges of `uint64` operations. -/
def numbers : List UInt64 :=
  (List.range 70).map UInt64.ofNat ++
    [79, 80, 81, 127, 128, 129, 255, 256, 257, 319, 320, 321, 511, 512, 513] ++
    ([31, 32, 33, 53, 62, 63].flatMap fun k : Nat =>
      [UInt64.ofNat (2 ^ k - 1), UInt64.ofNat (2 ^ k), UInt64.ofNat (2 ^ k + 1)]) ++
    [UInt64.ofNat (2 ^ 64 - 2), UInt64.ofNat (2 ^ 64 - 1)]

def chunkCountOk (n perChunk : UInt64) : Bool :=
  Model.chunkCount n perChunk ==
    if perChunk = 0 then none else some (UInt64.ofNat (n.toNat.ceilDiv perChunk.toNat))

def treeDepthOk (chunks : UInt64) : Bool :=
  Model.treeDepth chunks == depthFor chunks.toNat

def mixInOk (root : Root) (n : UInt64) : Bool :=
  (Model.mixIn root n).toList == Spec.mixInLength root.toList n.toNat &&
    (256 ≤ n.toNat || (Model.mixIn root n).toList == Spec.mixInSelector root.toList n.toNat)

/-! ## Trees

The laws of `Claims.BinaryTree` give the result of every sequence of `add`, and of `root` after it,
from the zero value on. With blocks of large depths, few steps lead to trees of up to `2 ^ 64 - 1`
chunks. The claims hold for every hash function, so that numbers can be the nodes: once with a
function that has no collisions among the nodes of a test, and with functions on a few numbers,
which have many. -/

/-- The environment of a hash function on numbers. -/
def envOf (h : Nat → Nat → Nat) : Env Nat :=
  let table := zeroTable h 0
  { hash := h, zero := 0, zeroRoots := Vector.ofFn fun d => table[d.val]! }

def mixing : Env Nat :=
  envOf fun l r => (l * 1000003 + r * 998244353 + l * r + 12345) % (2 ^ 61 - 1)

/-- Hash functions on the numbers below 2, 3, 4 and 5. -/
def colliding : List (Env Nat) :=
  [(2, 0, 1, 1, 1), (2, 1, 1, 1, 0), (3, 1, 2, 1, 1), (3, 2, 1, 0, 1), (3, 1, 1, 2, 2), (4, 1, 3, 2, 1),
    (5, 2, 3, 1, 4), (5, 1, 0, 3, 1)].map fun (k, a, b, c, e) =>
      envOf fun l r => (a * l + b * r + c * l * r + e) % k

/-- `Claims.BinaryTree`: `add` of the blocks, given by their depths and chunks, does not panic, and
`root` is then the root of the specification at each of the depths. -/
def binaryTreeOk (env : Env Nat) (blocks : List (Nat × List Nat)) (depths : List Nat) : Bool := Id.run do
  let zeros := env.zeroRoots.toArray
  let mut t : Tree Nat := Tree.new env.zero 64
  let mut count := 0
  let mut nodes : List (Nat × Nat) := []
  for (d, block) in blocks do
    -- The hypotheses of the law of `add`.
    unless d < 64 && count % 2 ^ d == 0 && block.length ≤ 2 ^ d && count + 2 ^ d < 2 ^ 64 do
      return true
    match t.add env (sparseRoot env.hash zeros d 0 (positions 0 block)) d with
    | none => return false
    | some next => t := next
    nodes := nodes ++ positions count block
    count := count + 2 ^ d
  return depths.all fun depth =>
    64 < depth || 2 ^ depth < count ||
      t.root env depth == some (sparseRoot env.hash zeros depth 0 nodes)

/-- `Claims.ProgressiveTree`: `add` of the chunks does not panic with a stack of `slots`, and `root`
is then the progressive root of the specification, whatever its argument is. -/
def progressiveTreeOk (env : Env Nat) (slots : Nat) (chunks : List Nat) : Bool := Id.run do
  let mut t : Tree Nat := Tree.new env.zero slots true
  for chunk in chunks do
    match t.add env chunk 0 with
    | none => return false
    | some next =>
      if next.stack.size ≠ slots then return false
      t := next
  let expected := some (progressiveRoot env.hash env.zero chunks)
  return t.root env 0 == expected && t.root env 9 == expected

/-- Which chunks of a test are zeroed. -/
def zeroPatterns : List (Nat → Bool) :=
  [fun _ => false, fun _ => true, fun i => i % 2 == 1, fun i => i ≥ 5, fun i => i % 4 != 0,
    fun i => i ≥ 16 && i < 40]

def chunksOf (zeroAt : Nat → Bool) (n : Nat) : List Nat :=
  (List.range n).map fun i => if zeroAt i then 0 else 7919 * i + 1

/-- Chunks one by one. -/
def singles (chunks : List Nat) : List (Nat × List Nat) :=
  chunks.map fun chunk => (0, [chunk])

/-- Blocks of the depths `from_ - 1` to 0, whose first chunk is not zero if `full`. -/
def descending (from_ : Nat) (full : Bool) : List (Nat × List Nat) :=
  (List.range from_).reverse.map fun d => (d, if full then [d + 1] else [])

def binaryTreeInstances : List (Unit → Bool) :=
  (zeroPatterns.map fun z _ => (List.range 40).all fun n =>
    binaryTreeOk mixing (singles (chunksOf z n)) [depthFor n, depthFor n + 1, depthFor n + 3]) ++
  (zeroPatterns.map fun z _ => [1, 2, 3, 6].all fun d => [1, 3, 9, 17].all fun k =>
    let chunks := chunksOf z (k * 2 ^ d - 1)
    binaryTreeOk mixing ((List.range k).map fun i => (d, (chunks.drop (i * 2 ^ d)).take (2 ^ d)))
      [depthFor (k * 2 ^ d), 10]) ++
  (colliding.map fun env _ => (List.range 18).all fun n => (List.range 3).all fun s =>
    binaryTreeOk env (singles ((List.range n).map fun i => (i * i + s) * (s + 1) % 2))
      [depthFor n, depthFor n + 1]) ++
  -- `2 ^ 64 - 1` chunks: a node in every slot of the stack.
  [fun _ => binaryTreeOk mixing (descending 64 true) [64],
    fun _ => binaryTreeOk mixing (descending 64 false) [64],
  -- `2 ^ 63 - 1` chunks, and one more, which is merged 63 times.
    fun _ => binaryTreeOk mixing (descending 63 true) [63, 64],
    fun _ => binaryTreeOk mixing (descending 63 false ++ [(0, [7])]) [63, 64]]

def progressiveTreeInstances : List (Unit → Bool) :=
  (zeroPatterns.map fun z _ => (List.range 30 ++ [84, 85, 86]).all fun n =>
    progressiveTreeOk mixing 96 (chunksOf z n)) ++
  (colliding.map fun env _ => (List.range 24).all fun n =>
    progressiveTreeOk env 64 ((List.range n).map fun i => i * i % 2)) ++
  [fun _ => [1, 212, 213, 319, 320].all fun n => progressiveTreeOk mixing 64 (chunksOf (fun _ => false) n),
    fun _ => [340, 341, 342, 400].all fun n => progressiveTreeOk mixing 96 (chunksOf (fun _ => false) n)]

/-! ## Basic values -/

def basicOk (f : UInt64 → Value) (b : BasicType) (x : UInt64) : Bool :=
  if x.toNat < 256 ^ b.size then represents (f x) (.basic b) (.uint x.toNat) && (f x).err == none
  else f x == fail .range

def limbPatterns : List (Option (Vector UInt64 4)) :=
  none :: [#v[0, 0, 0, 0], #v[1, 2, 0, 0], #v[0x0102030405060708, 0x1112131415161718, 0, 0],
    #v[0xffffffffffffffff, 0xffffffffffffffff, 0, 0], #v[0, 0, 1, 0], #v[5, 0, 0, 1],
    #v[1, 2, 3, 4]].map some

def basicsOk : Bool :=
  [true, false].all (fun b =>
    represents (Model.Bool_ b) (.basic .boolean) (.boolean b) && (Model.Bool_ b).err == none) &&
  numbers.all (fun x => basicOk Model.Uint8 .uint8 x && basicOk Model.Uint16 .uint16 x &&
    basicOk Model.Uint32 .uint32 x && basicOk Model.Uint64 .uint64 x) &&
  limbPatterns.all fun x =>
    (if Claims.limbsValue x < 2 ^ 128 then
      represents (Model.Uint128 x) (.basic .uint128) (.uint (Claims.limbsValue x)) &&
        (Model.Uint128 x).err == none
    else Model.Uint128 x == fail .range) &&
    represents (Model.Uint256 x) (.basic .uint256) (.uint (Claims.limbsValue x)) &&
      (Model.Uint256 x).err == none

/-! ## Bytes and bits -/

def byteVectorOk (hp : HashPairs) (length : Nat) (b : List UInt8) : Bool :=
  match Model.ByteVector hp (UInt64.ofNat length) b with
  | none => false
  | some v =>
    if length = 0 then v == fail .illegalType
    else if b.length ≠ length then v == fail .length
    else isRootOf v (.vector Claims.byteType length) (Claims.bytesValue b)

def byteListOk (hp : HashPairs) (limit : Nat) (parts : List (List UInt8)) : Bool :=
  match Model.ByteList hp (UInt64.ofNat limit) parts with
  | none => false
  | some v =>
    if limit < parts.flatten.length then v == fail .limit
    else isRootOf v (.list Claims.byteType limit) (Claims.bytesValue parts.flatten)

def progressiveByteListOk (hp : HashPairs) (parts : List (List UInt8)) : Bool :=
  match Model.ProgressiveByteList hp parts with
  | none => false
  | some v => isRootOf v (.progressiveList Claims.byteType) (Claims.bytesValue parts.flatten)

/-- `n` bytes in parts: empty ones, ends inside a chunk, and a part of several chunks. -/
def cut (seed n : Nat) : List (List UInt8) :=
  let b := bytes seed n
  [b.take 3, [], (b.drop 3).take 38, (b.drop 41).take 85, b.drop 126, []]

/-- `length` bits in the packed form that the functions take. -/
def packed (seed length : Nat) : List UInt8 :=
  let b := bytes seed (length.ceilDiv 8)
  if length % 8 = 0 then b
  else b.dropLast ++ [b.getLast?.getD 0 % UInt8.ofNat (2 ^ (length % 8))]

/-- Packed bits with a byte too few, a byte too many, and with each bit past the length set. -/
def badlyPacked (seed length : Nat) : List (List UInt8) :=
  let b := packed seed length
  let last := b.getLast?.getD 0
  [b.dropLast, b ++ [0], b ++ [1]] ++
    if length % 8 = 0 then []
    else (List.range (8 - length % 8)).map fun k =>
      b.dropLast ++ [last ||| UInt8.ofNat (2 ^ (length % 8 + k))]

def bitvectorOk (hp : HashPairs) (length : Nat) (bits : List UInt8) : Bool :=
  match Model.Bitvector hp (UInt64.ofNat length) bits with
  | none => false
  | some v =>
    if length = 0 then v == fail .illegalType
    else match Claims.bitsError length bits with
      | some err => v == fail err
      | none => isRootOf v (.bitvector length) (.bits (Claims.unpackBits length bits))

def bitlistOk (hp : HashPairs) (limit length : Nat) (bits : List UInt8) : Bool :=
  match Model.Bitlist hp (UInt64.ofNat limit) (UInt64.ofNat length) bits with
  | none => false
  | some v =>
    if limit < length then v == fail .limit
    else match Claims.bitsError length bits with
      | some err => v == fail err
      | none => isRootOf v (.bitlist limit) (.bits (Claims.unpackBits length bits))

def progressiveBitlistOk (hp : HashPairs) (length : Nat) (bits : List UInt8) : Bool :=
  match Model.ProgressiveBitlist hp (UInt64.ofNat length) bits with
  | none => false
  | some v =>
    match Claims.bitsError length bits with
    | some err => v == fail err
    | none => isRootOf v .progressiveBitlist (.bits (Claims.unpackBits length bits))

/-- All limits that fit `uint64` are allowed, up to this one. -/
def maxLimit : Nat := 2 ^ 64 - 1

def byteVectorInstances : List (Unit → Bool) :=
  [fun _ => [(0, 0), (0, 1), (5, 4), (5, 6), (40, 0)].all fun (length, n) =>
      byteVectorOk Model.hashPairs length (bytes 1 n),
    fun _ => [1, 40, 41, 81, 121, 200, 1281, 2560, 2561, 5161].all fun n =>
      byteVectorOk Model.hashPairs n (bytes 2 n),
    fun _ => [true, false].all fun useAVX2 => [41, 81, 201, 441].all fun n =>
      byteVectorOk (Model.hashPairsAvx2 useAVX2) n (bytes 3 n),
    -- Zeroed chunks, which the trees drop.
    fun _ => [81, 2561].all fun n =>
      byteVectorOk Model.hashPairs n (List.replicate n 0) &&
        byteVectorOk Model.hashPairs n (List.replicate (n - 1) 0 ++ [1]) &&
        byteVectorOk Model.hashPairs n (1 :: List.replicate (n - 1) 0)]

def byteListInstances : List (Unit → Bool) :=
  [fun _ => [0, 1, 40, 41, 80, 81, 2560, 2561, 100000, maxLimit].all fun limit =>
      byteListOk Model.hashPairs limit [],
    fun _ => [1, 41, 42, 127, 200, 2601].all fun n =>
      [n, 5000, maxLimit].all fun limit => byteListOk Model.hashPairs limit (cut 4 n),
    fun _ => [(0, 1), (3, 4), (40, 41), (126, 127)].all fun (limit, n) =>
      byteListOk Model.hashPairs limit (cut 5 n),
    fun _ => [1, 41, 200].all fun n => byteListOk Model.hashPairs 300 [bytes 6 n],
    fun _ => byteListOk Model.hashPairs maxLimit [List.replicate 2600 0]]

def progressiveByteListInstances : List (Unit → Bool) :=
  [fun _ => [0, 1, 40, 41, 200, 201, 840, 841].all fun n =>
      progressiveByteListOk Model.hashPairs (cut 7 n),
    fun _ => progressiveByteListOk Model.hashPairs [bytes 8 3401]]

def bitLengths : List Nat :=
  [1, 5, 7, 8, 9, 16, 256, 257, 319, 320, 321, 577, 640, 641, 1281]

def bitvectorInstances : List (Unit → Bool) :=
  [fun _ => bitvectorOk Model.hashPairs 0 [] && bitvectorOk Model.hashPairs 0 [0],
    fun _ => bitLengths.all fun n => bitvectorOk Model.hashPairs n (packed 9 n),
    fun _ => [1, 7, 8, 13, 321].all fun n =>
      (badlyPacked 9 n).all fun b => bitvectorOk Model.hashPairs n b,
    fun _ => bitvectorOk Model.hashPairs 20481 (packed 10 20481)]

def bitlistInstances : List (Unit → Bool) :=
  [fun _ => [0, 1, 320, 321, 577, maxLimit].all fun limit => bitlistOk Model.hashPairs limit 0 [],
    fun _ => bitLengths.all fun n => [n, 2000].all fun limit =>
      bitlistOk Model.hashPairs limit n (packed 11 n),
    fun _ => [9, 321].all fun n => bitlistOk Model.hashPairs maxLimit n (packed 11 n),
    fun _ => [1, 7, 8, 13, 321].all fun n =>
      (packed 11 n :: badlyPacked 11 n).all fun b => [n - 1, n, 500].all fun limit =>
        bitlistOk Model.hashPairs limit n b]

def progressiveBitlistInstances : List (Unit → Bool) :=
  [fun _ => (0 :: bitLengths).all fun n => progressiveBitlistOk Model.hashPairs n (packed 12 n),
    fun _ => [1, 7, 8, 13, 321].all fun n =>
      (badlyPacked 12 n).all fun b => progressiveBitlistOk Model.hashPairs n b,
    fun _ => progressiveBitlistOk Model.hashPairs 6801 (packed 13 6801)]

/-! ## Vectors and lists -/

/-- A composite type whose values need no hashing. -/
def boxed : SszType := .container [.basic .uint64]

def elementTypes : List SszType :=
  [.basic .boolean, .basic .uint8, .basic .uint16, .basic .uint32, .basic .uint64, .basic .uint128,
    .basic .uint256, boxed]

/-- Element `i` of a test, of one of the element types. -/
def element (t : SszType) (i : Nat) : SszValue :=
  match t with
  | .basic .boolean => .boolean (i % 3 != 1)
  | .basic b => .uint ((i + 1) * 0x9e3779b97f4a7c15f39cc0605cedc8341082276bf3a27251f86c6a11d0c18e95
      % 256 ^ b.size)
  | _ => .container [.uint (i * 1000003 % 5)]

def elements (t : SszType) (n : Nat) : List SszValue :=
  (List.range n).map (element t)

/-- Numbers of elements around the end of a chunk and of small trees. -/
def lengthsOf (t : SszType) : List Nat :=
  let perChunk := 40 / (match t with | .basic b => b.size | _ => 40)
  [0, 1, perChunk - 1, perChunk, perChunk + 1, 2 * perChunk + 1, 5 * perChunk]

def listOk (elem : SszType) (limit n : Nat) : Bool :=
  let xs := elements elem n
  match Claims.sequenceValue (Model.NewList (kindOf elem) (UInt64.ofNat limit)) (xs.map (valueOf elem)) with
  | none => false
  | some v =>
    if limit < n then v == fail .limit
    else isRootOf v (.list elem limit) (.sequence xs)

def vectorOk (elem : SszType) (length n : Nat) : Bool :=
  let xs := elements elem n
  match Claims.sequenceValue (Model.NewVector (kindOf elem) (UInt64.ofNat length)) (xs.map (valueOf elem)) with
  | none => false
  | some v =>
    if length = 0 then v == fail .illegalType
    else if n ≠ length then v == fail .length
    else isRootOf v (.vector elem length) (.sequence xs)

def progressiveListOk (elem : SszType) (n : Nat) : Bool :=
  let xs := elements elem n
  match Claims.sequenceValue (Model.NewProgressiveList (kindOf elem)) (xs.map (valueOf elem)) with
  | none => false
  | some v => isRootOf v (.progressiveList elem) (.sequence xs)

def listInstances : List (Unit → Bool) :=
  elementTypes.map fun elem _ => (lengthsOf elem).all fun n =>
    [n - 1, n, 3 * n + 40].all (fun limit => listOk elem limit n) && (n ≠ 1 || listOk elem maxLimit n)

def vectorInstances : List (Unit → Bool) :=
  elementTypes.map fun elem _ => (lengthsOf elem).all fun n =>
    [n - 1, n, n + 1].all fun length => vectorOk elem length n

def progressiveListInstances : List (Unit → Bool) :=
  (elementTypes.map fun elem _ => (lengthsOf elem).all fun n => progressiveListOk elem n) ++
    [fun _ => progressiveListOk boxed 86, fun _ => progressiveListOk (.basic .uint128) 11]

def sequenceErrorsOk (s : Model.Sequence) (vs : List Value) : Bool :=
  match Claims.sequenceValue s vs with
  | none => false
  | some v =>
    if s.kind.size = 0 ∨ (s.vector = true ∧ s.max = 0) then v == fail .illegalType
    else match Claims.appendError s.kind s.vector s.max.toNat vs 0 with
      | some err => v == fail err
      | none => if s.vector = true ∧ vs.length ≠ s.max.toNat then v == fail .length else isComposite v

/-- A value that failed. -/
def failed (err : Model.Err) : Value :=
  ⟨Vector.replicate 40 0, 0, some err⟩

/-- Values to add: of several kinds, failed ones, and the zero `Value`. -/
def someValues : List Value :=
  [valueOf (.basic .uint64) (.uint 7), valueOf (.basic .uint8) (.uint 9),
    valueOf (.basic .boolean) (.boolean true), valueOf boxed (.container [.uint 3]),
    failed .range, failed .selector, ⟨Vector.replicate 40 0, 0, none⟩]

/-- Lists of up to two of these values, and some longer ones. -/
def valueLists : List (List Value) :=
  let u := valueOf (.basic .uint64) (.uint 7)
  let c := valueOf boxed (.container [.uint 3])
  [] :: someValues.map ([·]) ++ (someValues.flatMap fun a => someValues.map fun b => [a, b]) ++
    [[u, u, u], [c, c, c], [c, c, c, c], [u, u, u, failed .range], [u, u, failed .range, failed .selector]]

def sequenceErrorsInstances : List (Unit → Bool) :=
  ([0, 2, 5, 8, 9, 200] : List Kind).flatMap fun kind =>
    ([0, 1, 2, 3].map fun max _ => valueLists.all fun vs =>
      sequenceErrorsOk (Model.NewVector kind max) vs && sequenceErrorsOk (Model.NewList kind max) vs) ++
    [fun _ => valueLists.all fun vs => sequenceErrorsOk (Model.NewProgressiveList kind) vs]

/-! ## Containers -/

/-- `err` goes into every field. No function returns a value that has a kind and an error, but the
claim is about it as well. -/
def containerOk (types : List SszType) (xs : List SszValue) (err : Option Model.Err := none) :
    Bool :=
  match Model.Container ((types.zip xs).map fun (t, x) => { valueOf t x with err := err }) with
  | none => false
  | some v => isRootOf v (.container types) (.container xs)

def containerErrorsOk (vs : List Value) : Bool :=
  match Model.Container vs with
  | none => false
  | some v =>
    match Model.firstError vs with
    | some err => v == fail err
    | none => if vs.length = 0 then v == fail .illegalType else isComposite v

/-- `n` fields of alternating types. -/
def fields (n : Nat) : List SszType × List SszValue :=
  ((List.range n).map fun i =>
    let t := elementTypes[i % elementTypes.length]?.getD boxed
    (t, element t i)).unzip

def legalFieldsOk (active : List Bool) : Bool :=
  match Model.NewProgressiveContainer (activeFieldsString active) with
  | none => false
  | some c =>
    c.length == active.length && c.fields == active.count true &&
      Spec.packBits active == [c.active.toList]

/-- Legal `active_fields`: short ones, ones that end at the end of a tree, and 320 entries. -/
def activeFields : List (List Bool) :=
  [[true], [false, true], [true, false, true], [false, false, false, false, false, true],
    [true, true, true, true, true, true, true], List.replicate 21 false ++ [true],
    (List.range 86).map (· % 17 == 0), (List.range 213).map (· % 53 == 0),
    (List.range 320).map (· % 29 == 0)]

/-- Strings that are not the `active_fields` of a type. -/
def illegalStrings : List (List UInt8) :=
  [[], [0x30], [0x31, 0x30], [0x31, 0x78, 0x31], [0x32], [0x32, 0x31], [0x2f, 0x31], [0x31, 0x31, 0x20],
    List.replicate 321 0x31, List.replicate 320 0x30 ++ [0x31], List.replicate 328 0x31,
    List.replicate 400 0x31]

def progressiveContainerOk (active : List Bool) (n : Nat) : Bool :=
  let (types, xs) := fields n
  match Model.NewProgressiveContainer (activeFieldsString active) with
  | none => true
  | some c =>
    match c.Value ((types.zip xs).map fun (t, x) => valueOf t x) with
    | none => false
    | some v =>
      if n ≠ active.count true then v == fail .length
      else isRootOf v (.progressiveContainer active types) (.container xs)

def progressiveContainerErrorsOk (c : Model.ProgressiveContainer) (vs : List Value) : Bool :=
  match c.Value vs with
  | none => false
  | some v =>
    match Model.firstError vs with
    | some err => v == fail err
    | none =>
      if c.length = 0 then v == fail .illegalType
      else if vs.length ≠ c.fields then v == fail .length
      else isComposite v

def progressiveContainerErrorsInstances : List (Unit → Bool) :=
  [fun _ => valueLists.all fun vs => progressiveContainerErrorsOk ⟨Root.zero, 0, 0⟩ vs,
    fun _ => (activeFields.take 5).all fun active =>
      match Model.NewProgressiveContainer (activeFieldsString active) with
      | none => true
      | some c => valueLists.all fun vs => progressiveContainerErrorsOk c vs]

/-! ## Unions -/

def selectors : List UInt64 :=
  ((List.range 300) ++ [2 ^ 32, 2 ^ 63, 2 ^ 64 - 1]).map UInt64.ofNat

def newUnionOk (options : Int) (hasNone : Bool) : Bool :=
  if 1 ≤ options ∧ options ≤ 128 ∧ ¬ (hasNone = true ∧ options = 1) then
    match Model.NewUnion options hasNone with
    | none => false
    | some u => u.hasNone == hasNone && selectors.all fun s =>
        u.has s == (decide (s.toNat < options.toNat) && !(hasNone && s == 0))
  else (Model.NewUnion options hasNone).isNone

def newCompatibleUnionOk (chosen : List UInt8) : Bool :=
  if chosen.length ≠ 0 ∧ chosen.all (fun s => 1 ≤ s.toNat && s.toNat ≤ 127) = true ∧ chosen.Nodup then
    match Model.NewCompatibleUnion chosen with
    | none => false
    | some u => u.hasNone == false && selectors.all fun s =>
        u.has s == chosen.any fun c => c.toNat == s.toNat
  else (Model.NewCompatibleUnion chosen).isNone

def unionOk (options : List (Option SszType)) : Bool :=
  let type := SszType.union options
  match Model.NewUnion options.length (Claims.firstIsNone options) with
  | none => true
  | some u =>
    ((List.range options.length).all fun i =>
      match options[i]? with
      | some (some t) =>
        isRootOf (u.Value (UInt64.ofNat i) (valueOf t (element t i))) type (.union i (some (element t i)))
      | _ => true) &&
    (selectors.all fun s => (options[s.toNat]?.bind id).isSome ||
      u.Value s (valueOf boxed (element boxed 1)) == fail .selector) &&
    if Claims.firstIsNone options = true then isRootOf u.None type (.union 0 none)
    else u.None == fail .selector

def compatibleUnionOk (options : List (Nat × SszType)) : Bool :=
  let type := SszType.compatibleUnion options
  match Model.NewCompatibleUnion (options.map fun o => UInt8.ofNat o.1) with
  | none => true
  | some u =>
    (options.all fun (i, t) =>
      isRootOf (u.Value (UInt64.ofNat i) (valueOf t (element t i))) type (.union i (some (element t i)))) &&
    (selectors.all fun s => (options.lookup s.toNat).isSome ||
      u.Value s (valueOf boxed (element boxed 1)) == fail .selector) &&
    u.None == fail .selector

/-- Unions of both kinds, and the zero one. -/
def someUnions : List Model.UnionType :=
  Model.UnionType.zero :: [Model.NewUnion 3 false, Model.NewUnion 3 true,
    Model.NewCompatibleUnion [1, 5, 127]].filterMap id

def unionErrorsOk (u : Model.UnionType) (s : UInt64) (v : Value) : Bool :=
  match v.Err with
  | some err => u.Value s v == fail err
  | none => true

/-! ## Signing hashes -/

def signingHashOk (v : Value) (domain : Model.Domain) : Bool :=
  match v.Err with
  | some err => Model.SigningHash v domain == some (Root.zero, some err)
  | none =>
    match Model.SigningHash v domain with
    | some (h, none) => h.toList == Spec.computeSigningHash v.root.toList domain.toList
    | _ => false

def sigHashOk (v : Value) (domainType : Model.DomainType) : Bool :=
  match v.Err with
  | some err => Model.SigHash v domainType == some (Root.zero, some err)
  | none =>
    match Model.SigHash v domainType with
    | some (h, none) => h.toList == Spec.computeSszSigHash v.root.toList domainType.toList
    | _ => false

/-- Values to sign: valid ones, failed ones, and one that has both a root and an error. -/
def toSign : List Value :=
  ⟨node 21, 8, none⟩ :: ⟨node 22, 0, some .limit⟩ :: someValues

/-! ## The package as a whole -/

/-- Types with values, most of which are of the type. -/
def typed : List (SszType × SszValue) :=
  let u (b : BasicType) : SszType := .basic b
  let two : SszType := .container [u .uint8, u .uint64]
  let shape : SszType := .progressiveContainer [true, false, true] [u .uint16, u .uint8]
  let nums (ns : List Nat) : SszValue := .sequence (ns.map .uint)
  [(u .boolean, .boolean true), (u .uint8, .uint 255), (u .uint8, .uint 256), (u .uint16, .uint 65536),
    (u .uint32, .uint 5), (u .uint64, .uint (2 ^ 64 - 1)), (u .uint128, .uint (2 ^ 127 + 3)),
    (u .uint128, .uint (2 ^ 128)), (u .uint256, .uint (2 ^ 255 + 9)), (u .uint8, .boolean true),
    (.vector (u .uint8) 3, nums [1, 2, 3]), (.vector (u .uint8) 3, nums [1, 2]),
    (.vector (u .uint8) 3, nums [1, 2, 256]), (.list (u .uint8) 100, nums [1, 2, 3]),
    (.list (u .uint8) 2, nums [1, 2, 3]), (.progressiveList (u .uint8), nums (List.replicate 90 7)),
    (.vector (u .uint64) 6, nums [1, 2, 3, 4, 5, 6]), (.vector (u .uint64) 6, nums [1, 2]),
    (.vector (u .uint128) 5, nums [1, 2, 3, 4, 5]), (.list (u .uint16) 50, nums [9, 65535]),
    (.list (u .uint16) 50, nums [9, 65536]), (.list (u .boolean) 9, .sequence [.boolean true]),
    (.list two 5, .sequence [.container [.uint 1, .uint 2], .container [.uint 3, .uint 4]]),
    (.list two 1, .sequence [.container [.uint 1, .uint 2], .container [.uint 3, .uint 4]]),
    (.list two 5, .sequence [.container [.uint 1, .uint 2], .container [.uint 300, .uint 4]]),
    (.progressiveList two, .sequence [.container [.uint 1, .uint 2], .container [.uint 3, .uint 4]]),
    (.bitvector 9, .bits (List.replicate 9 true)), (.bitvector 9, .bits [true]),
    (.bitlist 9, .bits [true, false, true]), (.bitlist 2, .bits [true, false, true]),
    (.progressiveBitlist, .bits (List.replicate 700 true)),
    (two, .container [.uint 1, .uint 2]), (two, .container [.uint 256, .uint 2]),
    (.container [u .uint64, u .uint8], .container [.uint 1, .uint 256]), (two, .container [.uint 1]),
    (.container [two, two, two], .container [.container [.uint 1, .uint 2],
      .container [.uint 3, .uint 4], .container [.uint 5, .uint 6]]),
    (shape, .container [.uint 1, .uint 2]), (shape, .container [.uint 65536, .uint 2]),
    (.union [none, some (u .uint64)], .union 0 none), (.union [none, some (u .uint64)], .union 1 (some (.uint 5))),
    (.union [some (u .uint64), some shape], .union 1 (some (.container [.uint 1, .uint 2]))),
    (.union [some (u .uint8)], .union 0 (some (.uint 256))), (.union [some (u .uint8)], .union 0 none),
    (.compatibleUnion [(1, shape), (127, shape)], .union 127 (some (.container [.uint 1, .uint 2])))]

def buildOk (hp : HashPairs) (t : SszType) (x : SszValue) : Bool :=
  match specRoot t x with
  | none => true
  | some root =>
    match build hp t x with
    | none => false
    | some v => v.Err == none && v.kind == kindOf t && v.root.toList == root

def buildSoundOk (hp : HashPairs) (t : SszType) (x : SszValue) : Bool :=
  t.legal = false ||
    match build hp t x with
    | none => true
    | some v => v.Err != none || specRoot t x == some v.root.toList

/-! ## What leaves the package -/

/-- `Claims.Kinds` has nothing to choose, so that it is evaluated as it is. -/
instance : Decidable Claims.Kinds := by
  unfold Claims.Kinds
  infer_instance

def kindSizeOk (kind : Kind) : Bool :=
  kind.size ==
    if kind = 1 ∨ kind = 2 then 1 else if kind = 3 then 2 else if kind = 4 then 4
    else if kind = 5 then 8 else if kind = 6 then 16 else if kind = 7 then 32
    else if kind = 8 then 40 else 0

/-- The parts of `Claims.ValueMethods` about a value with a kind, `composite`, `fail` and the zero
`Value`. -/
def valueMethodsInstances : List (Unit → Bool) :=
  let kinded : List Value :=
    [⟨node 31, 1, none⟩, ⟨node 32, 8, none⟩, ⟨node 33, 200, none⟩, ⟨node 34, 8, some .range⟩]
  let errors : List Model.Err :=
    [.range, .length, .limit, .elementType, .selector, .illegalType, .noValue]
  [fun _ => kinded.all fun v => v.Err == none && v.Root == (v.root, none),
    fun _ => [Root.zero, node 35].all fun root =>
      (composite root).Err == none && (composite root).Root == (root, none),
    fun _ => errors.all fun err =>
      (fail err).Err == some err && (fail err).Root == (Root.zero, some err),
    fun _ => Value.zero.Err == some .noValue && Value.zero.Root == (Root.zero, some .noValue)]

def firstErrorOk (vs : List Value) : Bool :=
  Model.firstError vs == vs.findSome? Value.Err

/-- The second part of `Claims.FromRootOf`. -/
def fromRootOfOk (t : SszType) (x : SszValue) : Bool :=
  match (specRoot t x).bind toRoot with
  | some root => kindOf t != Model.kindComposite || represents (Model.FromRoot root) t x
  | none => true

def zeroUnionInstances : List (Unit → Bool) :=
  [fun _ => ([0, 1, 63, 64, 127, 128, 2 ^ 63] : List UInt64).all fun selector =>
      someValues.all fun v =>
        v.Err != none || Model.UnionType.zero.Value selector v == fail .selector,
    fun _ => Model.UnionType.zero.None == fail .selector]

def zeroSequencesOk (slots : Nat) : Bool :=
  valueLists.all fun vs =>
    Claims.sequenceValue (Claims.zeroSequence slots) vs == some (fail .illegalType)

def sequenceNewOk (kind : Kind) (max : UInt64) : Bool :=
  let keeps (s : Model.Sequence) (vector : Bool) (max : UInt64) (slots : Nat) : Bool :=
    s.kind == kind && s.vector == vector && s.max == max && s.tree.stack.size == slots
  keeps (Model.NewVector kind max) true max 64 && keeps (Model.NewList kind max) false max 64 &&
    keeps (Model.NewProgressiveList kind) false Model.maxUint64 96

def buildRootOk (hp : HashPairs) (t : SszType) (x : SszValue) : Bool :=
  match specRoot t x with
  | none => true
  | some root =>
    match (build hp t x).map Value.Root with
    | some (r, none) => r.toList == root
    | _ => false

def buildRootSoundOk (hp : HashPairs) (t : SszType) (x : SszValue) : Bool :=
  t.legal = false ||
    match (build hp t x).map Value.Root with
    | some (r, none) => specRoot t x == some r.toList
    | _ => true

/-! ## All claims -/

/-- An instance for each input. -/
def each {α : Type} (inputs : List α) (ok : α → Bool) : List (Unit → Bool) :=
  inputs.map fun input _ => ok input

/-- The model files, each after the ones that it imports, except that `Value` does not import
`Avx2`. -/
def models : List String :=
  ["Basic", "Hash", "Tree", "Reader", "Value", "Avx2"]

/-- The claim depends on the model file: the last file that it is about does not come before that
one. Of the claims that depend on `Avx2`, `ByteVector` stands for all that take a `hashPairs`. -/
def dependsOn (claim model : String) : Bool :=
  let avx2 := ["HashPairsAvx2", "KeccakF1600x4"].contains claim
  let last : Nat :=
    if ["Kinds", "KindSizes", "ValueMethods", "FirstError", "FromRootOf"].contains claim then 0
    else if avx2 || ["Hash", "Shake256", "ZeroRoots", "EnvLawful"].contains claim then 1
    else if ["ChunkCount", "TreeDepth", "MixIn", "BinaryTree", "ProgressiveTree"].contains claim then 2
    else if claim = "HashPairsGeneric" then 3
    else 4
  if model = "Avx2" then avx2 || claim = "ByteVector" else models.idxOf model ≤ last

/-- The claims of `Claims.All`, in the order of that structure, with the two claims about AVX2 after
that of the generic `hashPairs`, and instances of each. -/
def claims : List (String × List (Unit → Bool)) :=
  [("Hash", each [(Root.zero, Root.zero), (node 1, node 2), (node 3, Root.zero), (Root.zero, node 4)]
      fun (left, right) => hashOk left right),
    ("Shake256", each [0, 1, 7, 8, 39, 40, 79, 80, 81, 127, 128, 134, 135, 136, 137, 200]
      fun n => shake256Ok (bytes 5 n)),
    ("ZeroRoots", [fun _ => zeroRootsOk]),
    ("EnvLawful", [fun _ => rootEnvOk]),
    ("HashPairsGeneric", each (List.range 9 ++ [31, 32]) fun n =>
      hashPairsOk Model.hashPairs (2 * n) n && hashPairsOk Model.hashPairs (2 * n + 3) n),
    ("HashPairsAvx2", each (List.range 9 ++ [14, 32]) fun n => [true, false].all fun useAVX2 =>
      hashPairsOk (Model.hashPairsAvx2 useAVX2) (2 * n) n &&
        (8 < n || hashPairsOk (Model.hashPairsAvx2 useAVX2) (2 * n + 3) n)),
    ("KeccakF1600x4", each [1, 1000] keccakOk),
    ("ChunkCount", each numbers fun n =>
      ([0, 1, 2, 5, 8, 40, 320] : List UInt64).all (chunkCountOk n)),
    ("TreeDepth", each numbers treeDepthOk),
    ("MixIn", each ([0, 1, 255, 256, 65536, UInt64.ofNat (2 ^ 64 - 1)] : List UInt64) fun n =>
      [Root.zero, node 6, Model.zeroRoots[1]].all fun root => mixInOk root n),
    ("BinaryTree", binaryTreeInstances),
    ("ProgressiveTree", progressiveTreeInstances),
    ("Basics", [fun _ => basicsOk]),
    ("ByteVector", byteVectorInstances),
    ("ByteList", byteListInstances),
    ("ProgressiveByteList", progressiveByteListInstances),
    ("Bitvector", bitvectorInstances),
    ("Bitlist", bitlistInstances),
    ("ProgressiveBitlist", progressiveBitlistInstances),
    ("ListOf", listInstances),
    ("VectorOf", vectorInstances),
    ("ProgressiveListOf", progressiveListInstances),
    ("SequenceErrors", sequenceErrorsInstances),
    ("ContainerOf", (fun _ => containerOk (fields 2).1 (fields 2).2 (some .range)) ::
      each [1, 2, 3, 4, 5, 8, 9, 17] fun n => containerOk (fields n).1 (fields n).2),
    ("ContainerErrors", each valueLists containerErrorsOk),
    ("NewProgressiveContainerLegal", each activeFields legalFieldsOk),
    ("NewProgressiveContainerPanics", each illegalStrings fun s =>
      (Model.NewProgressiveContainer s).isNone),
    ("ProgressiveContainerOf", each (activeFields.take 8) fun active =>
      [active.count true, active.count true + 1, active.count true - 1].all
        (progressiveContainerOk active)),
    ("ProgressiveContainerErrors", progressiveContainerErrorsInstances),
    ("NewUnion", each [-3, 0, 1, 2, 3, 63, 64, 65, 66, 127, 128, 129, 130, 256, 257] fun options =>
      newUnionOk options false && newUnionOk options true),
    ("NewCompatibleUnion", each [[], [0], [1], [127], [128], [255], [1, 5, 127], [3, 3], [1, 0],
      [64, 63, 65], [2, 129], [5, 1, 5]] newCompatibleUnionOk),
    ("UnionOf", each [[some (.basic .uint64)], [none, some (.basic .uint64)],
      [some boxed, some (.basic .uint8)], List.replicate 128 (some boxed),
      none :: List.replicate 127 (some boxed)] unionOk),
    ("CompatibleUnionOf", each [[(1, boxed)], [(127, boxed), (1, .basic .uint8), (64, boxed)]]
      compatibleUnionOk),
    ("UnionErrors", each someUnions fun u => ([0, 1, 2, 200] : List UInt64).all fun s =>
      someValues.all (unionErrorsOk u s)),
    ("SigningHash", each toSign fun v => signingHashOk v (node 23)),
    ("SigHash", each toSign fun v => sigHashOk v #v[1, 2, 3, 4]),
    ("Build", each typed fun (t, x) => buildOk Model.hashPairs t x),
    ("BuildSound", each typed fun (t, x) => buildSoundOk Model.hashPairs t x),
    ("Kinds", [fun _ => decide Claims.Kinds]),
    ("KindSizes", each ((List.range 256).map UInt8.ofNat) kindSizeOk),
    ("ValueMethods", valueMethodsInstances),
    ("FirstError", each valueLists firstErrorOk),
    ("FromRootOf", (fun _ => [Root.zero, node 36].all fun root =>
      Model.FromRoot root == composite root) :: each typed fun (t, x) => fromRootOfOk t x),
    ("ZeroUnion", zeroUnionInstances),
    ("ZeroSequences", each [64, 96, 0] zeroSequencesOk),
    ("SequenceNew", each [0, 1, 5, 8, 9, 255] fun kind =>
      ([0, 1, 1024, UInt64.ofNat (2 ^ 64 - 1)] : List UInt64).all (sequenceNewOk kind)),
    ("BuildRoot", each typed fun (t, x) => buildRootOk Model.hashPairs t x),
    ("BuildRootSound", each typed fun (t, x) => buildRootSoundOk Model.hashPairs t x)]

end FvSsz2.Mutation

/-- Prints the claims that have a false instance, each as soon as it is found. -/
def main (args : List String) : IO Unit := do
  let stdout ← IO.getStdout
  for (name, instances) in FvSsz2.Mutation.claims do
    unless args.any (fun model => !FvSsz2.Mutation.dependsOn name model) ||
        instances.all (fun ok => ok ()) do
      stdout.putStrLn name
      stdout.flush
  stdout.putStrLn "done"
