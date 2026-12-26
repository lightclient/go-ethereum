import FvSsz2.Model.Hash

/-!
# `Model.Tree`: transcription of `tree[S]` and the helpers of `ssz2/tree.go`

`tree[S]` is generic in the node stack `S`, an array of 64 or 96 roots. The model is generic in the
node type as well: it takes an `Env` instead of using `hash`, `Root{}` and `zeroRoots` directly.
Package `ssz2` is the instance `rootEnv`.
-/

namespace FvSsz2.Model

variable {α : Type}

/-- `tree[S]` (tree.go:46). `stack` has the size of `S`: 64 for `binaryStack` and `vectorStack`,
96 for `progressiveStack`. -/
structure Tree (α : Type) where
  progressive : Bool
  /-- progressive: depth of the current binary tree -/
  depth : Nat
  /-- chunks in the current binary tree -/
  count : UInt64
  /-- nodes on the stack -/
  nodes : Nat
  stack : Array α

/-- The zero value of `tree[S]` for a stack of `size` slots, or `tree[S]{progressive: true}`. -/
def Tree.new (zero : α) (size : Nat) (progressive : Bool := false) : Tree α :=
  { progressive := progressive, depth := 0, count := 0, nodes := 0,
    stack := Array.replicate size zero }

/-- `stack[i]` for an `int` index: a panic below zero or past the end. -/
def getInt (stack : Array α) (i : Int) : Option α :=
  if i < 0 then none else stack[i.toNat]?

/-- The loop of `add` (tree.go:62-65), with `fuel` checks of its condition left:

    for c := t.count >> depth; c&1 == 1; c >>= 1 {
        t.nodes--
        hash(&t.stack[t.nodes], &t.stack[t.nodes], &t.stack[t.nodes+1])
    }

It returns `t.nodes` and `t.stack`. The condition holds at most 64 times in a row. -/
def Tree.addLoop (env : Env α) : Nat → UInt64 → Nat → Array α → Option (Nat × Array α)
  | 0, _, _, _ => none
  | fuel + 1, c, nodes, stack =>
    if c &&& 1 == 1 then
      match nodes with
      -- `t.nodes` is -1, and `&t.stack[t.nodes]` panics.
      | 0 => none
      | nodes + 1 => do
        let left ← stack[nodes]?
        let right ← stack[nodes + 1]?
        addLoop env fuel (c >>> 1) nodes (stack.setIfInBounds nodes (env.hash left right))
    else some (nodes, stack)

/-- tree.go:57 `func (t *tree[S]) add(node *Root, depth int)`: the new value of `*t`. -/
def Tree.add (env : Env α) (t : Tree α) (node : α) (depth : Nat) : Option (Tree α) :=
  -- t.stack[t.nodes] = *node
  if t.stack.size ≤ t.nodes then none
  else do
    let stack := t.stack.setIfInBounds t.nodes node
    let (nodes, stack) ← Tree.addLoop env 65 (shr t.count depth) t.nodes stack
    -- t.nodes++
    let nodes := nodes + 1
    -- t.count += 1 << depth
    let count := t.count + shl 1 depth
    -- if t.progressive && t.depth < 64 && t.count == 1<<t.depth { t.count = 0; t.depth += 2 }
    if t.progressive ∧ t.depth < 64 ∧ count = shl 1 t.depth then
      some { t with depth := t.depth + 2, count := 0, nodes := nodes, stack := stack }
    else
      some { t with count := count, nodes := nodes, stack := stack }

/-- The first loop of `binaryRoot` (tree.go:98-101), with `fuel` checks of its condition left:

    for count != 0 && t.stack[top] == zeroRoots[bits.TrailingZeros64(count)] {
        top--
        count &= count - 1
    }

It returns `top` and `count`. Every iteration clears a bit of `count`. -/
def Tree.trimLoop [DecidableEq α] (env : Env α) (stack : Array α) :
    Nat → Int → UInt64 → Option (Int × UInt64)
  | 0, _, _ => none
  | fuel + 1, top, count =>
    if count = 0 then some (top, count)
    else do
      let node ← getInt stack top
      let zero ← env.zeroRoots[trailingZeros64 count]?
      if node = zero then trimLoop env stack fuel (top - 1) (count &&& (count - 1))
      else some (top, count)

/-- The second loop of `binaryRoot` (tree.go:108-116), with `steps = depth - level` iterations left:

    for c := count>>level - 1; level < depth; level++ {
        if c&1 == 1 {
            top--
            hash(&node, &t.stack[top], &node)
        } else {
            hash(&node, &node, &zeroRoots[level])
        }
        c >>= 1
    }

It returns `node`. -/
def Tree.foldLoop (env : Env α) (stack : Array α) : Nat → Nat → UInt64 → Int → α → Option α
  | 0, _, _, _, node => some node
  | steps + 1, level, c, top, node =>
    if c &&& 1 == 1 then do
      let left ← getInt stack (top - 1)
      foldLoop env stack steps (level + 1) (c >>> 1) (top - 1) (env.hash left node)
    else do
      let zero ← env.zeroRoots[level]?
      foldLoop env stack steps (level + 1) (c >>> 1) top (env.hash node zero)

/-- tree.go:94 `func (t *tree[S]) binaryRoot(depth int) Root`. -/
def Tree.binaryRoot [DecidableEq α] (env : Env α) (t : Tree α) (depth : Nat) : Option α := do
  -- top, count := t.nodes-1, t.count
  let (top, count) ← Tree.trimLoop env t.stack 65 ((t.nodes : Int) - 1) t.count
  -- if count == 0 { return zeroRoots[depth] }
  if count = 0 then env.zeroRoots[depth]?
  else
    -- node, level := t.stack[top], bits.TrailingZeros64(count)
    let node ← getInt t.stack top
    let level := trailingZeros64 count
    Tree.foldLoop env t.stack (depth - level) level (shr count level - 1) top node

/-- The loop of `root` (tree.go:86-88), from `i = next - 1` down to 0:

    for i := t.depth/2 - 1; i >= 0; i-- {
        hash(&node, &t.stack[i], &node)
    }
-/
def Tree.rootLoop (env : Env α) (stack : Array α) : Nat → α → Option α
  | 0, node => some node
  | next + 1, node => do
    let left ← stack[next]?
    rootLoop env stack next (env.hash left node)

/-- tree.go:77 `func (t *tree[S]) root(depth int) Root`. It does not change `*t`. -/
def Tree.root [DecidableEq α] (env : Env α) (t : Tree α) (depth : Nat) : Option α :=
  if ¬ t.progressive then t.binaryRoot env depth
  else do
    -- var node Root
    -- if t.count > 0 { last := t.binaryRoot(t.depth); hash(&node, &last, &node) }
    let node ←
      if t.count > 0 then (t.binaryRoot env t.depth).map fun last => env.hash last env.zero
      else some env.zero
    Tree.rootLoop env t.stack (t.depth / 2) node

/-- tree.go:204 `func chunkCount(n, perChunk uint64) uint64`. A zero `perChunk` panics. -/
def chunkCount (n perChunk : UInt64) : Option UInt64 :=
  if perChunk = 0 then none
  else if n % perChunk ≠ 0 then some (n / perChunk + 1)
  else some (n / perChunk)

/-- tree.go:212 `func treeDepth(chunks uint64) int`. -/
def treeDepth (chunks : UInt64) : Nat :=
  if chunks = 0 then 0 else len64 (chunks - 1)

/-- tree.go:220 `func mixIn(root Root, n uint64) Root`. -/
def mixIn (root : Root) (n : UInt64) : Root :=
  if n = 0 ∧ root = zeroRoots[0] then zeroRoots[1]
  else
    -- var chunk Root; binary.LittleEndian.PutUint64(chunk[:], n); hash(&root, &root, &chunk)
    hash root (Root.zero.copyAt 0 (le64Bytes n))

end FvSsz2.Model
