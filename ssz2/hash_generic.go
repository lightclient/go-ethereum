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

//go:build !amd64 || purego || !gc

package ssz2

// hashPairs sets every dst[i] to the parent node of src[2*i] and src[2*i+1]. It is
// fine if dst is the start of src.
func hashPairs(dst, src []Root) {
	for i := range dst {
		hash(&dst[i], &src[2*i], &src[2*i+1])
	}
}
