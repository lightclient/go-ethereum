import FvSsz2.Model.Tree

/-!
# `Model.Reader`: transcription of `reader` of `ssz2/tree.go`

The methods of `reader` have a pointer receiver. Their models return the new value of the reader
together with the result.

`blockRoot` calls `hashPairs`, of which the package has two: that of `hash_generic.go`, and that of
`hash_amd64.go` with its AVX2 path. The models take it as the argument `hp`.
-/

namespace FvSsz2.Model

/-- `reader` (tree.go:122). -/
structure Reader where
  parts : List (List UInt8)
  /-- of the current part -/
  index : Nat
  /-- in the current part -/
  offset : Nat
  deriving Repr

/-- A model of `hashPairs(nodes[:n], nodes[:2*n])`: the new contents of `nodes`. -/
abbrev HashPairs := Array Root → Nat → Option (Array Root)

/-- `hashPairs` of `hash_generic.go`. -/
def hashPairs : HashPairs :=
  hashPairsGeneric rootEnv

/-- `blockDepth` (tree.go:183). -/
def blockDepth : Nat := 6

/-- The loop of `next` (tree.go:131-145), with `fuel` checks of its condition left:

    for n < chunkSize && r.index < len(r.parts) {
        part := r.parts[r.index][r.offset:]
        if n == 0 && len(part) >= chunkSize {
            *chunk = Root(part[:chunkSize])
            r.offset += chunkSize
            return
        }
        c := copy(chunk[n:], part)
        n += c
        r.offset += c
        if c == len(part) {
            r.index, r.offset = r.index+1, 0
        }
    }

An iteration that does not move to the next part fills the chunk, and is the last one. -/
def Reader.nextLoop : Nat → Reader → Root → Nat → Option (Reader × Root)
  | 0, _, _, _ => none
  | fuel + 1, r, chunk, n =>
    if n < chunkSize ∧ r.index < r.parts.length then do
      -- `r.parts[r.index]` panics past the end.
      let whole ← r.parts[r.index]?
      -- `r.parts[r.index][r.offset:]` panics for an offset past the end.
      if whole.length < r.offset then none
      else
        let part := whole.drop r.offset
        if n = 0 ∧ chunkSize ≤ part.length then
          -- `part[:chunkSize]` panics for fewer bytes, or returns what is behind the part.
          if part.length < chunkSize then none
          else some ({ r with offset := r.offset + chunkSize }, Root.ofList (part.take chunkSize))
        else
          let c := min (chunkSize - n) part.length
          let chunk := chunk.copyAt n part
          let r := { r with offset := r.offset + c }
          let r := if c = part.length then { r with index := r.index + 1, offset := 0 } else r
          nextLoop fuel r chunk (n + c)
    else some (r, chunk)

/-- tree.go:129 `func (r *reader) next(chunk *Root)`: the new values of `*r` and `*chunk`. -/
def Reader.next (r : Reader) (chunk : Root) : Option (Reader × Root) :=
  Reader.nextLoop (r.parts.length - r.index + 2) r chunk 0

/-- The first loop of `blockRoot` (tree.go:189-191), from `i` on, with `todo` iterations left:

    for i := range n {
        r.next(&nodes[i])
    }
-/
def Reader.readLoop : Nat → Nat → Reader → Array Root → Option (Reader × Array Root)
  | 0, _, r, nodes => some (r, nodes)
  | todo + 1, i, r, nodes => do
    let chunk ← nodes[i]?
    let (r, chunk) ← r.next chunk
    readLoop todo (i + 1) r (nodes.setIfInBounds i chunk)

/-- The second loop of `blockRoot` (tree.go:192-199), from `level` on, with `todo` iterations left:

    for level := range depth {
        if n&1 == 1 {
            nodes[n] = zeroRoots[level]
            n++
        }
        n /= 2
        hashPairs(nodes[:n], nodes[:2*n])
    }
-/
def Reader.levelLoop (hp : HashPairs) : Nat → Nat → Nat → Array Root → Option (Array Root)
  | 0, _, _, nodes => some nodes
  | todo + 1, level, n, nodes => do
    let (n, nodes) ←
      if n % 2 = 1 then do
        let zero ← zeroRoots[level]?
        if nodes.size ≤ n then none else some (n + 1, nodes.setIfInBounds n zero)
      else some (n, nodes)
    let n := n / 2
    -- `nodes[:2*n]` panics past the end of the array.
    if nodes.size < 2 * n then none
    else do
      let nodes ← hp nodes n
      levelLoop hp todo (level + 1) n nodes

/-- tree.go:187 `func (r *reader) blockRoot(n, depth int) Root`, for `n ≥ 0` and `depth ≥ 0`. -/
def Reader.blockRoot (hp : HashPairs) (r : Reader) (n depth : Nat) : Option (Reader × Root) := do
  -- var nodes [1 << blockDepth]Root
  let nodes : Array Root := Array.replicate (2 ^ blockDepth) Root.zero
  let (r, nodes) ← Reader.readLoop n 0 r nodes
  let nodes ← Reader.levelLoop hp depth 0 n nodes
  -- return nodes[0]
  let root ← nodes[0]?
  some (r, root)

/-- The loop of `binaryRoot` (tree.go:173-178), with `fuel` checks of its condition left:

    for n > 0 {
        size := min(n, 1<<blockDepth)
        root := r.blockRoot(int(size), blockDepth)
        t.add(&root, blockDepth)
        n -= size
    }
-/
def Reader.blocksLoop (hp : HashPairs) :
    Nat → Reader → Tree Root → UInt64 → Option (Reader × Tree Root)
  | 0, _, _, _ => none
  | fuel + 1, r, t, n =>
    if n > 0 then do
      let size := min n (shl 1 blockDepth)
      let (r, root) ← r.blockRoot hp size.toNat blockDepth
      let t ← t.add rootEnv root blockDepth
      blocksLoop hp fuel r t (n - size)
    else some (r, t)

/-- tree.go:161 `func (r *reader) binaryRoot(n uint64, depth int) Root`, for `depth ≥ 0`.

The model of `int(n)` is `n.toNat`. It differs from Go for `n ≥ 2 ^ 63`, which no caller passes
with a depth of at most `blockDepth`. -/
def Reader.binaryRoot (hp : HashPairs) (r : Reader) (n : UInt64) (depth : Nat) :
    Option (Reader × Root) :=
  -- case n == 0: return zeroRoots[depth]
  if n = 0 then zeroRoots[depth]?.map fun root => (r, root)
  -- case depth == 0: var chunk Root; r.next(&chunk); return chunk
  else if depth = 0 then r.next Root.zero
  -- case depth <= blockDepth: return r.blockRoot(int(n), depth)
  else if depth ≤ blockDepth then r.blockRoot hp n.toNat depth
  else do
    -- var t tree[binaryStack]
    let t : Tree Root := Tree.new Root.zero 64
    let (r, t) ← Reader.blocksLoop hp (n.toNat / 2 ^ blockDepth + 2) r t n
    -- return t.root(depth)
    let root ← t.root rootEnv depth
    some (r, root)

/-- tree.go:149 `func (r *reader) progressiveRoot(n uint64, depth int) Root`, for `depth ≥ 0`, with
`fuel` calls left.

    if n == 0 {
        return Root{}
    }
    size := min(n, 1<<depth)
    left := r.binaryRoot(size, depth)
    right := r.progressiveRoot(n-size, depth+2)
    hash(&left, &left, &right)
    return left

The depth grows by 2 with every call, and `binaryRoot` panics for a depth above 64, so that there
are at most 34 calls. -/
def Reader.progressiveRootFuel (hp : HashPairs) :
    Nat → Reader → UInt64 → Nat → Option (Reader × Root)
  | 0, _, _, _ => none
  | fuel + 1, r, n, depth =>
    if n = 0 then some (r, Root.zero)
    else do
      let size := min n (shl 1 depth)
      let (r, left) ← r.binaryRoot hp size depth
      let (r, right) ← progressiveRootFuel hp fuel r (n - size) (depth + 2)
      some (r, hash left right)

/-- tree.go:149 `func (r *reader) progressiveRoot(n uint64, depth int) Root`. -/
def Reader.progressiveRoot (hp : HashPairs) (r : Reader) (n : UInt64) (depth : Nat) :
    Option (Reader × Root) :=
  Reader.progressiveRootFuel hp 36 r n depth

end FvSsz2.Model
