import EthLib.Serialization.Proofs.Ssz.Merkle.Merkleize
import FvSsz2.Claims

/-!
Instances of the laws of `Claims.BinaryTreeLaws` and `Claims.ProgressiveTreeLaws`, evaluated with
numbers as nodes and a hash that is neither commutative nor associative, so that a tree of another
shape gives another root (up to a collision modulo `2 ^ 61 - 1`). Tests of the statements, not
theorems.
-/

open FvSsz2 FvSsz2.Model
open EthLib.Serialization.Ssz (subtreeRoot zeroRoot depthFor padded progressiveRoot)

namespace FvSsz2.Tests.TreeLaws

def h (l r : Nat) : Nat := (l * 1000003 + r * 998244353 + l * r + 12345) % (2 ^ 61 - 1)

/-- A lawful environment: the table holds the roots of the zeroed trees. -/
def env : Env Nat :=
  { hash := h, zero := 0, zeroRoots := Vector.ofFn fun d : Fin 65 => zeroRoot h 0 d.val }

/-- Chunk `i` of a test input: a zeroed chunk where `zeroAt i`, a distinct one elsewhere. -/
def chunk (zeroAt : Nat → Bool) (i : Nat) : Nat := if zeroAt i then 0 else 7919 * i + 1

def addAll (t : Tree Nat) (cs : List Nat) : Option (Tree Nat) :=
  cs.foldlM (fun t c => t.add env c 0) t

/-- `root(depth)` after adding the chunks one by one is `merkleize(chunks, limit=1<<depth)`. -/
def binaryOk (zeroAt : Nat → Bool) (n depth : Nat) : Bool :=
  let cs := (List.range n).map (chunk zeroAt)
  ((addAll (Tree.new 0 64) cs).bind fun t => t.root env depth) ==
    some (subtreeRoot h depth (padded 0 cs.toArray))

/-- The same with blocks of `2 ^ d` chunks added as subtrees, the last one short. -/
def blocksOk (zeroAt : Nat → Bool) (n d depth : Nat) : Bool :=
  let cs := (List.range n).map (chunk zeroAt)
  let blocks := (Spec.groups (2 ^ d) cs)
  let t := blocks.foldlM (fun t block =>
    t.add env (subtreeRoot h d (padded 0 block.toArray)) d) (Tree.new 0 64)
  (t.bind fun t => t.root env depth) == some (subtreeRoot h depth (padded 0 cs.toArray))

/-- `root` of a progressive tree is `merkleize_progressive(chunks)`. -/
def progressiveOk (zeroAt : Nat → Bool) (slots n : Nat) : Bool :=
  let cs := (List.range n).map (chunk zeroAt)
  ((addAll (Tree.new 0 slots true) cs).bind fun t => t.root env 0) ==
    some (progressiveRoot h 0 cs)

def patterns : List (Nat → Bool) :=
  [fun _ => false, fun _ => true, fun i => i % 2 == 1, fun i => i ≥ 5, fun i => i % 4 != 0,
    fun i => i ≥ 16 && i < 40]

#guard patterns.all fun z => (List.range 70).all fun n =>
  [depthFor n, depthFor n + 1, depthFor n + 3].all fun depth => binaryOk z n depth
#guard patterns.all fun z => [64, 65, 100, 127, 128, 129, 200].all fun n => binaryOk z n 8
#guard patterns.all fun z => [0, 1, 3, 4, 5, 8, 9, 15, 16, 17, 33].all fun n =>
  [1, 2].all fun d => [depthFor n + d, 9].all fun depth => blocksOk z n d depth
#guard patterns.all fun z => [1, 63, 64, 65, 128, 200, 257].all fun n => blocksOk z n 6 9
#guard patterns.all fun z => (List.range 90).all fun n => progressiveOk z 96 n && progressiveOk z 64 n
#guard patterns.all fun z => [340, 341, 342, 400].all fun n => progressiveOk z 96 n
#guard [319, 320].all fun n => progressiveOk (fun _ => false) 64 n

end FvSsz2.Tests.TreeLaws
