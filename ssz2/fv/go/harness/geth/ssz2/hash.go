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

	"github.com/ethereum/go-ethereum/crypto/keccak"
)

const (
	// chunkSize is BYTES_PER_CHUNK of Hasher.shake256_320.
	chunkSize    = 40
	bitsPerChunk = 8 * chunkSize

	// blockSize is the rate of SHAKE256 in bytes. All inputs are shorter, so that
	// every hash is a single permutation.
	blockSize = 136

	// The input of SHAKE256 is padded with a byte that holds its domain separation
	// and the first bit of the padding, and with a last bit at the end of the block.
	padFirst = 0x1f
	padLast  = 0x80
)

// Root is a hash_tree_root under SHAKE256/320. The chunks and the nodes of a
// Merkle tree have the same type.
type Root [40]byte

// zeroRoots holds the root of a tree of zeroed chunks for every depth that a
// 64-bit limit can ask for.
var zeroRoots = func() (roots [65]Root) {
	for i := range roots[1:] {
		hash(&roots[i+1], &roots[i], &roots[i])
	}
	return roots
}()

// hash sets dst to the parent node of left and right, which it may overlap:
// SHAKE256(left || right) with an output of 40 bytes.
func hash(dst, left, right *Root) {
	var a [25]uint64
	a[0] = binary.LittleEndian.Uint64(left[0:])
	a[1] = binary.LittleEndian.Uint64(left[8:])
	a[2] = binary.LittleEndian.Uint64(left[16:])
	a[3] = binary.LittleEndian.Uint64(left[24:])
	a[4] = binary.LittleEndian.Uint64(left[32:])
	a[5] = binary.LittleEndian.Uint64(right[0:])
	a[6] = binary.LittleEndian.Uint64(right[8:])
	a[7] = binary.LittleEndian.Uint64(right[16:])
	a[8] = binary.LittleEndian.Uint64(right[24:])
	a[9] = binary.LittleEndian.Uint64(right[32:])
	a[10] = padFirst
	a[16] = padLast << 56

	keccak.F1600(&a)

	binary.LittleEndian.PutUint64(dst[0:], a[0])
	binary.LittleEndian.PutUint64(dst[8:], a[1])
	binary.LittleEndian.PutUint64(dst[16:], a[2])
	binary.LittleEndian.PutUint64(dst[24:], a[3])
	binary.LittleEndian.PutUint64(dst[32:], a[4])
}

// shake256 returns SHAKE256(data) with an output of 40 bytes. The data has to be
// shorter than a block.
func shake256(data []byte) (out Root) {
	var (
		block [blockSize]byte
		a     [25]uint64
	)
	block[copy(block[:], data)] = padFirst
	block[blockSize-1] |= padLast
	for i := range blockSize / 8 {
		a[i] = binary.LittleEndian.Uint64(block[8*i:])
	}
	keccak.F1600(&a)
	for i := range chunkSize / 8 {
		binary.LittleEndian.PutUint64(out[8*i:], a[i])
	}
	return out
}
