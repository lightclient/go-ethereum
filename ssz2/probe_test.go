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

package ssz2_test

import (
	"crypto/sha3"
	"encoding/binary"
	"errors"
	"fmt"
	"math"
	"math/bits"
	"testing"

	"github.com/ethereum/go-ethereum/ssz2"
)

// This file has a third implementation of the Merkle trees, by a reviewer of this
// package. It hashes a tree level by level, where that of reference_test.go starts at
// the root, and shares no code with either of the others.

func probeHash(left, right ssz2.Root) ssz2.Root {
	var in [80]byte
	copy(in[:40], left[:])
	copy(in[40:], right[:])
	return ssz2.Root(sha3.SumSHAKE256(in[:], 40))
}

var probeZero = func() (zero [65]ssz2.Root) {
	for i := 1; i < len(zero); i++ {
		zero[i] = probeHash(zero[i-1], zero[i-1])
	}
	return zero
}()

func probeMerkleize(chunks []ssz2.Root, depth int) ssz2.Root {
	if len(chunks) == 0 {
		return probeZero[depth]
	}
	layer := chunks
	for d := range depth {
		next := make([]ssz2.Root, 0, (len(layer)+1)/2)
		for i := 0; i < len(layer); i += 2 {
			if i+1 < len(layer) {
				next = append(next, probeHash(layer[i], layer[i+1]))
			} else {
				next = append(next, probeHash(layer[i], probeZero[d]))
			}
		}
		layer = next
	}
	if len(layer) != 1 {
		panic("too many chunks for the depth")
	}
	return layer[0]
}

func probeMerkleizeProgressive(chunks []ssz2.Root) (acc ssz2.Root) {
	var roots []ssz2.Root
	for n, depth := 1, 0; len(chunks) > 0; n, depth = 4*n, depth+2 {
		k := min(n, len(chunks))
		roots = append(roots, probeMerkleize(chunks[:k], depth))
		chunks = chunks[k:]
	}
	for i := len(roots) - 1; i >= 0; i-- {
		acc = probeHash(roots[i], acc)
	}
	return acc
}

func probeMixIn(root ssz2.Root, n uint64) ssz2.Root {
	var chunk ssz2.Root
	binary.LittleEndian.PutUint64(chunk[:], n)
	return probeHash(root, chunk)
}

func probePack(b []byte) (chunks []ssz2.Root) {
	for len(b) > 0 {
		var chunk ssz2.Root
		b = b[copy(chunk[:], b):]
		chunks = append(chunks, chunk)
	}
	return chunks
}

// probeDepth returns the depth of the tree for n items, perChunk of which fit a chunk.
func probeDepth(n, perChunk uint64) int {
	if n <= perChunk {
		return 0
	}
	return bits.Len64((n - 1) / perChunk)
}

func probeFill(b []byte, seed uint64) {
	x := seed*0x9e3779b97f4a7c15 + 1
	for i := range b {
		x ^= x << 13
		x ^= x >> 7
		x ^= x << 17
		b[i] = byte(x >> 24)
	}
}

func probeRoots(n int, seed uint64) []ssz2.Root {
	roots := make([]ssz2.Root, n)
	for i := range roots {
		probeFill(roots[i][:], seed+uint64(i)*977+3)
	}
	return roots
}

func probeCheck(t *testing.T, value ssz2.Value, want ssz2.Root, format string, args ...any) {
	t.Helper()
	if got, err := value.Root(); err != nil || got != want {
		t.Errorf("%s: root is %x, %v, want %x", fmt.Sprintf(format, args...), got, err, want)
	}
}

func probeCheckError(t *testing.T, value ssz2.Value, want error, format string, args ...any) {
	t.Helper()
	if root, err := value.Root(); !errors.Is(err, want) || root != (ssz2.Root{}) {
		t.Errorf("%s: root is %x, %v, want error %v", fmt.Sprintf(format, args...), root, err, want)
	}
}

// TestProbeBytes compares the types of bytes and bits for every size up to past 64
// chunks, which is where the package starts to split a tree into blocks, and around the
// ends of blocks, of blocks of blocks and of the binary trees of a progressive tree.
func TestProbeBytes(t *testing.T) {
	var sizes []int
	for n := 0; n <= 2700; n++ {
		if testing.Short() && n > 200 && n%40 > 1 && n%40 < 39 {
			continue
		}
		sizes = append(sizes, n)
	}
	for _, chunks := range []int{84, 85, 86, 128, 149, 192, 256, 340, 341, 342, 350, 405, 1364, 1365, 1366, 1429, 5460, 5461, 5462, 5525, 21845, 21909} {
		if testing.Short() && chunks > 1000 {
			continue
		}
		for _, d := range []int{-1, 0, 1} {
			sizes = append(sizes, chunks*40+d)
		}
	}
	data := make([]byte, 21910*40)
	probeFill(data, 42)
	for _, n := range sizes {
		probeBytes(t, data[:n])
	}
}

func probeBytes(t *testing.T, b []byte) {
	var (
		n           = uint64(len(b))
		chunks      = probePack(b)
		progressive = probeMixIn(probeMerkleizeProgressive(chunks), n)
		limits      = []uint64{n, 1 << 40}
		lists       []ssz2.Root
	)
	if n <= 2700 {
		limits = append(limits, n+1, n+77, 1<<20, math.MaxUint64)
	}
	for _, limit := range limits {
		lists = append(lists, probeMixIn(probeMerkleize(chunks, probeDepth(limit, 40)), n))
	}
	probePaths(func(path string) {
		probeCheck(t, ssz2.ProgressiveByteList(b), progressive, "%s: ProgressiveByteList of %d bytes", path, n)
		probeCheck(t, ssz2.ProgressiveByteList(uneven(b)...), progressive, "%s: ProgressiveByteList of %d bytes in parts", path, n)
		for i, limit := range limits {
			probeCheck(t, ssz2.ByteList(limit, b), lists[i], "%s: ByteList[%d] of %d bytes", path, limit, n)
			probeCheck(t, ssz2.ByteList(limit, uneven(b)...), lists[i], "%s: ByteList[%d] of %d bytes in parts", path, limit, n)
		}
	})
	if n == 0 {
		return
	}
	probeCheck(t, ssz2.ByteVector(n, b), probeMerkleize(chunks, probeDepth(n, 40)), "ByteVector[%d]", n)
	probeCheckError(t, ssz2.ByteVector(n+1, b), ssz2.ErrLength, "ByteVector[%d] of %d bytes", n+1, n)
	probeCheckError(t, ssz2.ByteList(n-1, b), ssz2.ErrLimit, "ByteList[%d] of %d bytes", n-1, n)

	// The same bytes, except for the last 3 bits, as bitfields.
	var (
		length = 8*n - 3
		packed = append([]byte(nil), b...)
	)
	packed[n-1] &= 0x1f
	chunks = probePack(packed)
	var (
		vector = probeMerkleize(chunks, probeDepth(length, 320))
		list   = probeMixIn(probeMerkleize(chunks, probeDepth(1<<40, 320)), length)
	)
	progressive = probeMixIn(probeMerkleizeProgressive(chunks), length)
	probePaths(func(path string) {
		probeCheck(t, ssz2.ProgressiveBitlist(length, packed), progressive, "%s: ProgressiveBitlist of %d bits", path, length)
		probeCheck(t, ssz2.Bitvector(length, packed), vector, "%s: Bitvector[%d]", path, length)
		probeCheck(t, ssz2.Bitlist(length, length, packed), probeMixIn(vector, length), "%s: Bitlist[%d] of as many bits", path, length)
		probeCheck(t, ssz2.Bitlist(1<<40, length, packed), list, "%s: Bitlist[2**40] of %d bits", path, length)
	})
	probeCheckError(t, ssz2.Bitlist(length-1, length, packed), ssz2.ErrLimit, "Bitlist[%d] of %d bits", length-1, length)
}

// probePaths runs a check with the code that hashes several nodes at a time, if this
// machine and build have it, and with the code that hashes one.
func probePaths(check func(path string)) {
	if ssz2.DisableAVX2 != nil {
		check("avx2")
		defer ssz2.DisableAVX2()()
	}
	check("scalar")
}

// TestProbeZeros compares sequences of chunks that end in zeroed ones, or are zeroed up
// to the last one. The package does not hash the zeroed chunks at the end.
func TestProbeZeros(t *testing.T) {
	roots := probeRoots(90, 11)
	for n := 1; n <= len(roots); n++ {
		for zeros := 0; zeros <= n; zeros++ {
			if n > 23 && zeros > 3 && zeros < n-3 && zeros%16 > 1 {
				continue
			}
			end, start := make([]ssz2.Root, n), make([]ssz2.Root, n)
			copy(end, roots[:n-zeros])
			copy(start[zeros:], roots)
			for _, chunks := range [][]ssz2.Root{end, start} {
				var (
					vector      = ssz2.NewVector(ssz2.KindComposite, uint64(n))
					list        = ssz2.NewList(ssz2.KindComposite, 1<<40)
					progressive = ssz2.NewProgressiveList(ssz2.KindComposite)
				)
				for _, chunk := range chunks {
					vector.Append(ssz2.FromRoot(chunk))
					list.Append(ssz2.FromRoot(chunk))
					progressive.Append(ssz2.FromRoot(chunk))
				}
				probeCheck(t, vector.Value(), probeMerkleize(chunks, probeDepth(uint64(n), 1)), "Vector[Root, %d] with %d zeroed", n, zeros)
				probeCheck(t, list.Value(), probeMixIn(probeMerkleize(chunks, 40), uint64(n)), "List of %d elements with %d zeroed", n, zeros)
				probeCheck(t, progressive.Value(), probeMixIn(probeMerkleizeProgressive(chunks), uint64(n)), "ProgressiveList of %d elements with %d zeroed", n, zeros)
			}
		}
	}
}

// TestProbeLists compares lists of packed and of composite elements.
func TestProbeLists(t *testing.T) {
	for _, limit := range []uint64{0, 1, 2, 3, 4, 5, 6, 10, 11, 1 << 32, 1 << 40, 1 << 63, 1<<63 + 1, math.MaxUint64 - 1, math.MaxUint64} {
		for n := range uint64(13) {
			var (
				packed    = ssz2.NewList(ssz2.KindUint64, limit)
				composite = ssz2.NewList(ssz2.KindComposite, limit)
				roots     = probeRoots(int(n), limit)
				b         []byte
			)
			for i := range n {
				x := (i + 1) * 0x0123456789abcdef
				b = binary.LittleEndian.AppendUint64(b, x)
				packed.Append(ssz2.Uint64(x))
				composite.Append(ssz2.FromRoot(roots[i]))
			}
			if n > limit {
				probeCheckError(t, packed.Value(), ssz2.ErrLimit, "List[uint64, %d] of %d elements", limit, n)
				probeCheckError(t, composite.Value(), ssz2.ErrLimit, "List[Root, %d] of %d elements", limit, n)
				continue
			}
			probeCheck(t, packed.Value(), probeMixIn(probeMerkleize(probePack(b), probeDepth(limit, 5)), n), "List[uint64, %d] of %d elements", limit, n)
			probeCheck(t, composite.Value(), probeMixIn(probeMerkleize(roots, probeDepth(limit, 1)), n), "List[Root, %d] of %d elements", limit, n)
		}
	}
	// One list, whose root is taken again and again.
	var (
		roots = probeRoots(5500, 7)
		list  = ssz2.NewProgressiveList(ssz2.KindComposite)
	)
	for n := range roots {
		if n <= 90 || n >= 340 && n <= 342 || n >= 1365 && n <= 1366 || n >= 5461 && n <= 5462 {
			probeCheck(t, list.Value(), probeMixIn(probeMerkleizeProgressive(roots[:n]), uint64(n)), "ProgressiveList[Root] of %d elements", n)
		}
		list.Append(ssz2.FromRoot(roots[n]))
	}
}
