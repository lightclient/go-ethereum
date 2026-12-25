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

import "math"

// Vector collects the elements of a Vector[type, length].
type Vector struct{ sequence[vectorStack] }

// NewVector returns a Vector[elem, length] that has no elements yet. For a vector of
// bytes, there is [ByteVector].
func NewVector(elem Kind, length uint64) Vector {
	return Vector{sequence[vectorStack]{kind: elem, max: length, vector: true}}
}

// List collects the elements of a List[type, limit].
type List struct{ sequence[binaryStack] }

// NewList returns a List[elem, limit] that has no elements yet. For a list of bytes,
// there is [ByteList].
func NewList(elem Kind, limit uint64) List {
	return List{sequence[binaryStack]{kind: elem, max: limit}}
}

// ProgressiveList collects the elements of a ProgressiveList[type] of EIP-7916.
type ProgressiveList struct{ sequence[progressiveStack] }

// NewProgressiveList returns a ProgressiveList[elem] that has no elements yet. For a
// list of bytes, there is [ProgressiveByteList].
func NewProgressiveList(elem Kind) ProgressiveList {
	return ProgressiveList{sequence[progressiveStack]{
		kind: elem, max: math.MaxUint64, tree: tree[progressiveStack]{progressive: true},
	}}
}

// noCopy lets go vet report a list or vector passed by value.
type noCopy struct{}

func (*noCopy) Lock()   {}
func (*noCopy) Unlock() {}

// sequence Merkleizes the elements of a vector or list. Basic values are packed, as many
// whole ones as fit into a chunk. The root of a composite value fills one.
type sequence[S nodeStack] struct {
	_      noCopy
	kind   Kind   // of every element
	vector bool   // it has max elements, and its length is not mixed in
	max    uint64 // a list has up to max elements

	count uint64 // elements so far
	err   error  // the first error, after which elements are ignored
	chunk Root   // the last elements, which do not fill a chunk yet
	used  int    // bytes used in chunk
	tree  tree[S]
}

// Append adds the next element.
//
// It checks the element's own error first, then its [Kind] ([ErrElementType]),
// then whether there are too many elements ([ErrLimit] for a list, [ErrLength]
// for a vector). It keeps the first error for Value and ignores later elements.
func (s *sequence[S]) Append(elem Value) {
	if s.err == nil {
		s.err = s.append(&elem)
	}
}

func (s *sequence[S]) append(elem *Value) error {
	if err := elem.Err(); err != nil {
		return err
	}
	switch {
	case elem.kind != s.kind:
		return ErrElementType
	case s.count == s.max && s.vector:
		return ErrLength
	case s.count == s.max:
		return ErrLimit
	}
	s.count++
	size := s.kind.size()
	s.used += copy(s.chunk[s.used:], elem.root[:size])
	if s.used+size > chunkSize {
		s.tree.add(&s.chunk, 0)
		s.chunk, s.used = Root{}, 0
	}
	return nil
}

// Value returns the value of the elements added so far. More elements can follow. It
// fails with [ErrIllegalType] for an unknown kind or a vector of length zero.
// Otherwise it returns the first error of Append, or [ErrLength] if a vector
// does not have all its elements.
func (s *sequence[S]) Value() Value {
	size := s.kind.size()
	switch {
	case size == 0 || s.vector && s.max == 0:
		return fail(ErrIllegalType)
	case s.err != nil:
		return fail(s.err)
	case s.vector && s.count != s.max:
		return fail(ErrLength)
	}
	var (
		depth = treeDepth(chunkCount(s.max, uint64(chunkSize/size)))
		root  Root
	)
	if s.used == 0 {
		root = s.tree.root(depth)
	} else {
		t := s.tree
		t.add(&s.chunk, 0)
		root = t.root(depth)
	}
	if !s.vector {
		root = mixIn(root, s.count)
	}
	return composite(root)
}
