// Copyright 2026 The go-ethereum Authors
// This file is part of the go-ethereum library.
//
// The go-ethereum library is free software: you can redistribute it and/or modify
// it under the terms of the GNU Lesser General Public License as published by
// the Free Software Foundation, either version 3 of the License, or
// (at your option) any later version.
//
// The go-ethereum library is distributed in the hope that it will be useful,
// but WITHOUT ANY WARRANTY; without even the implied warranty of
// MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
// GNU Lesser General Public License for more details.
//
// You should have received a copy of the GNU Lesser General Public License
// along with the go-ethereum library. If not, see <http://www.gnu.org/licenses/>.

package ssz2

import (
	"encoding/binary"
	"math/bits"
)

// A binary tree of at most 2**64-1 chunks needs at most 64 slots. A progressive
// list can also have 32 complete trees (depths 0, 2, ..., 62). In the last tree
// at depth 64, at most 63 bits of the remaining count can be set. Each set bit
// needs a node, and add needs one more slot before merging: 32 + 63 + 1 = 96.
// With only 64 slots, adding chunk 10,262,108,525,909 would be the first to
// need slot 64: 22 complete trees and 42 pending nodes are live before it.
type binaryStack [64]Root
type progressiveStack [96]Root

// A distinct type keeps Vector and List from being convertible to one another.
type vectorStack binaryStack

type nodeStack interface {
	binaryStack | vectorStack | progressiveStack
}

// tree Merkleizes chunks that are added in order, without keeping them: it holds
// one node for every complete subtree that has no sibling yet.
//
// A progressive tree (EIP-7916) is a sequence of binary trees of 1, 4, 16, ...
// chunks. The roots of the complete ones stay at the bottom of the stack until
// root folds them, because the fold starts at the last one.
type tree[S nodeStack] struct {
	progressive bool
	depth       int    // progressive: depth of the current binary tree
	count       uint64 // chunks in the current binary tree
	nodes       int    // nodes on the stack
	stack       S
}

// add appends the chunks below a node, the root of a subtree of the given depth. It
// is a chunk itself if the depth is 0. The size of the current binary tree has to be
// a multiple of the size of the subtree.
func (t *tree[S]) add(node *Root, depth int) {
	t.stack[t.nodes] = *node

	// The set bits of count from here on are complete subtrees on the stack that
	// were waiting for this one, each of the size of what is to the right of it.
	for c := t.count >> depth; c&1 == 1; c >>= 1 {
		t.nodes--
		hash(&t.stack[t.nodes], &t.stack[t.nodes], &t.stack[t.nodes+1])
	}
	t.nodes++
	t.count += 1 << depth

	if t.progressive && t.depth < 64 && t.count == 1<<t.depth {
		t.count = 0
		t.depth += 2
	}
}

// root returns merkleize(chunks, limit=1<<depth), or merkleize_progressive(chunks)
// if the tree is progressive. It leaves t as it is, so that more chunks can follow.
func (t *tree[S]) root(depth int) Root {
	if !t.progressive {
		return t.binaryRoot(depth)
	}
	var node Root // terminates the sequence of binary trees
	if t.count > 0 {
		last := t.binaryRoot(t.depth)
		hash(&node, &last, &node)
	}
	for i := t.depth/2 - 1; i >= 0; i-- {
		hash(&node, &t.stack[i], &node)
	}
	return node
}

// binaryRoot returns the root of the current binary tree, padded with zeroed
// chunks to the given depth.
func (t *tree[S]) binaryRoot(depth int) Root {
	// Zeroed chunks at the end are no different from padding. Unused gas limits
	// are the common case.
	top, count := t.nodes-1, t.count
	for count != 0 && t.stack[top] == zeroRoots[bits.TrailingZeros64(count)] {
		top--
		count &= count - 1
	}
	if count == 0 {
		return zeroRoots[depth]
	}
	// The last subtree is a left child. Above it, a set bit of count is a subtree
	// to the left of the node, and an unset one is padding to its right.
	node, level := t.stack[top], bits.TrailingZeros64(count)
	for c := count>>level - 1; level < depth; level++ {
		if c&1 == 1 {
			top--
			hash(&node, &t.stack[top], &node)
		} else {
			hash(&node, &node, &zeroRoots[level])
		}
		c >>= 1
	}
	return node
}

// reader Merkleizes bytes, which can come in several parts. Unlike a tree, it is told
// the number of chunks in advance, and hashes several nodes at a time.
type reader struct {
	parts  [][]byte
	index  int // of the current part
	offset int // in the current part
}

// next copies the next 40 bytes, or as many as there are, to a zeroed chunk.
func (r *reader) next(chunk *Root) {
	n := 0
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
}

// progressiveRoot returns merkleize_progressive(chunks, num_leaves=1<<depth) of the
// next n chunks.
func (r *reader) progressiveRoot(n uint64, depth int) Root {
	if n == 0 {
		return Root{}
	}
	size := min(n, 1<<depth)
	left := r.binaryRoot(size, depth)
	right := r.progressiveRoot(n-size, depth+2)
	hash(&left, &left, &right)
	return left
}

// binaryRoot returns merkleize(chunks, limit=1<<depth) of the next n chunks.
func (r *reader) binaryRoot(n uint64, depth int) Root {
	switch {
	case n == 0:
		return zeroRoots[depth]
	case depth == 0:
		var chunk Root
		r.next(&chunk)
		return chunk
	case depth <= blockDepth:
		return r.blockRoot(int(n), depth)
	}
	var t tree[binaryStack]
	for n > 0 {
		size := min(n, 1<<blockDepth)
		root := r.blockRoot(int(size), blockDepth)
		t.add(&root, blockDepth)
		n -= size
	}
	return t.root(depth)
}

// blockDepth is the depth of the subtrees that blockRoot hashes at once.
const blockDepth = 6

// blockRoot is binaryRoot for a depth of at most blockDepth. It computes all nodes of
// one level before those of the next, so that several can be hashed at a time.
func (r *reader) blockRoot(n, depth int) Root {
	var nodes [1 << blockDepth]Root
	for i := range n {
		r.next(&nodes[i])
	}
	for level := range depth {
		if n&1 == 1 {
			nodes[n] = zeroRoots[level]
			n++
		}
		n /= 2
		hashPairs(nodes[:n], nodes[:2*n])
	}
	return nodes[0]
}

// chunkCount returns the number of chunks for n items, perChunk of which fit into one.
func chunkCount(n, perChunk uint64) uint64 {
	if n%perChunk != 0 {
		return n/perChunk + 1
	}
	return n / perChunk
}

// treeDepth returns the depth of the binary tree over the given number of chunks.
func treeDepth(chunks uint64) int {
	if chunks == 0 {
		return 0
	}
	return bits.Len64(chunks - 1)
}

// mixIn returns hash(root, n), which is mix_in_length and mix_in_selector.
func mixIn(root Root, n uint64) Root {
	if n == 0 && root == zeroRoots[0] {
		return zeroRoots[1] // an empty progressive list
	}
	var chunk Root
	binary.LittleEndian.PutUint64(chunk[:], n)
	hash(&root, &root, &chunk)
	return root
}
