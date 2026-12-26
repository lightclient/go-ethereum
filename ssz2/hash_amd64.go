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

//go:build amd64 && !purego && gc

package ssz2

import (
	"encoding/binary"

	"golang.org/x/sys/cpu"
)

var useAVX2 = cpu.X86.HasAVX2

// roundConstants are the constants of the iota step of Keccak-f[1600].
var roundConstants = [24]uint64{
	0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
	0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
	0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
	0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
	0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
	0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
}

// keccakF1600x4 permutes four states. Lane i of state j is a[i][j].
//
//go:noescape
func keccakF1600x4(a *[25][4]uint64, rc *[24]uint64)

// hashPairs sets every dst[i] to the parent node of src[2*i] and src[2*i+1]. It is
// fine if dst is the start of src.
func hashPairs(dst, src []Root) {
	// Four permutations at once take little longer than a single one.
	for useAVX2 && len(dst) > 1 {
		var (
			a [25][4]uint64
			n = min(len(dst), 4)
		)
		for i := range n {
			for j := range 5 {
				a[j][i] = binary.LittleEndian.Uint64(src[2*i][8*j:])
				a[5+j][i] = binary.LittleEndian.Uint64(src[2*i+1][8*j:])
			}
			a[10][i] = 0x1f // see hash
			a[16][i] = 1 << 63
		}
		keccakF1600x4(&a, &roundConstants)
		for i := range n {
			for j := range 5 {
				binary.LittleEndian.PutUint64(dst[i][8*j:], a[j][i])
			}
		}
		dst, src = dst[n:], src[2*n:]
	}
	for i := range dst {
		hash(&dst[i], &src[2*i], &src[2*i+1])
	}
}
