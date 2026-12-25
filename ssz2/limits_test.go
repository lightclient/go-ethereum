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
	"encoding/hex"
	"math"
	"math/rand/v2"
	"slices"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/ssz2"
	"github.com/holiman/uint256"
)

// uneven splits b into parts that do not end where a chunk does.
func uneven(b []byte) [][]byte {
	switch n := len(b); {
	case n < 6:
		return [][]byte{nil, b, {}}
	case n < 10000:
		return [][]byte{b[:3], b[3 : n/2], nil, b[n/2:]}
	}
	return slices.Collect(slices.Chunk(b, 4093))
}

// TestListLimits checks lists with extreme limits. They have at most one chunk, so the
// root follows from the depth of the tree, which is given as a number.
func TestListLimits(t *testing.T) {
	list := func(elem ssz2.Kind, limit uint64, elems ...ssz2.Value) ssz2.Value {
		l := ssz2.NewList(elem, limit)
		for _, elem := range elems {
			l.Append(elem)
		}
		return l.Value()
	}
	for _, test := range []struct {
		name   string
		list   ssz2.Value
		chunk  []byte
		length uint64
		depth  int
	}{
		{"List[Root, 0]", list(ssz2.KindComposite, 0), nil, 0, 0},
		{"List[uint64, 0]", list(ssz2.KindUint64, 0), nil, 0, 0},
		{"ByteList[0]", ssz2.ByteList(0), nil, 0, 0},
		{"Bitlist[0]", ssz2.Bitlist(0, 0, nil), nil, 0, 0},

		{"List[uint64, 5]", list(ssz2.KindUint64, 5, ssz2.Uint64(7)), []byte{7}, 1, 0},
		{"List[uint64, 6]", list(ssz2.KindUint64, 6, ssz2.Uint64(7)), []byte{7}, 1, 1},
		{"Bitlist[320]", ssz2.Bitlist(320, 1, []byte{1}), []byte{1}, 1, 0},
		{"Bitlist[321]", ssz2.Bitlist(321, 1, []byte{1}), []byte{1}, 1, 1},

		{"List[uint64, 2**40]", list(ssz2.KindUint64, 1<<40, ssz2.Uint64(1), ssz2.Uint64(2), ssz2.Uint64(3)), cat(le(1, 8), le(2, 8), le(3, 8)), 3, 38},
		{"Bitlist[2**40]", ssz2.Bitlist(1<<40, 3, []byte{5}), []byte{5}, 3, 32},
		{"List[Root, 2**63]", list(ssz2.KindComposite, 1<<63, ssz2.FromRoot(ssz2.Root{7})), []byte{7}, 1, 63},
		{"List[Root, 2**63+1]", list(ssz2.KindComposite, 1<<63+1, ssz2.FromRoot(ssz2.Root{7})), []byte{7}, 1, 64},

		{"List[Root, 2**64-1]", list(ssz2.KindComposite, math.MaxUint64), nil, 0, 64},
		{"ByteList[2**64-1]", ssz2.ByteList(math.MaxUint64, []byte{5}), []byte{5}, 1, 59},
		{"Bitlist[2**64-1]", ssz2.Bitlist(math.MaxUint64, 1, []byte{1}), []byte{1}, 1, 56},
		{"List[boolean, 2**64-1]", list(ssz2.KindBool, math.MaxUint64, ssz2.Bool(true)), []byte{1}, 1, 59},
		{"List[uint8, 2**64-1]", list(ssz2.KindUint8, math.MaxUint64, ssz2.Uint8(5)), []byte{5}, 1, 59},
		{"List[uint16, 2**64-1]", list(ssz2.KindUint16, math.MaxUint64, ssz2.Uint16(5)), []byte{5}, 1, 60},
		{"List[uint32, 2**64-1]", list(ssz2.KindUint32, math.MaxUint64, ssz2.Uint32(5)), []byte{5}, 1, 61},
		{"List[uint64, 2**64-1]", list(ssz2.KindUint64, math.MaxUint64, ssz2.Uint64(5)), []byte{5}, 1, 62},
		{"List[uint128, 2**64-1]", list(ssz2.KindUint128, math.MaxUint64, ssz2.Uint128(uint256.NewInt(5))), []byte{5}, 1, 63},
		{"List[uint256, 2**64-1]", list(ssz2.KindUint256, math.MaxUint64, ssz2.Uint256(uint256.NewInt(5))), []byte{5}, 1, 64},
	} {
		root, zero := refPad(test.chunk), refPad(nil)
		for range test.depth {
			root, zero = refHash(root, zero), refHash(zero, zero)
		}
		checkRoot(t, test.name, test.list, hex.EncodeToString(refMixInLength(root, test.length)))
	}
}

// TestProgressiveListDepth streams enough elements to need more than 32 slots:
// 11 complete trees, 21 subtrees in the next one and a chunk about to be added.
func TestProgressiveListDepth(t *testing.T) {
	if testing.Short() {
		t.Skip("streams 3.5 million chunks")
	}
	const count = (1<<22-1)/3 + 1<<21
	list := ssz2.NewProgressiveList(ssz2.KindComposite)
	zero := ssz2.FromRoot(ssz2.Root{})
	for range count - 1 {
		list.Append(zero)
	}
	// Before this element, 11 complete trees and 21 pending nodes fill 32 slots.
	list.Append(zero)
	var want ssz2.Root
	for d := 22; d >= 0; d -= 2 {
		want = probeHash(probeZero[d], want)
	}
	probeCheck(t, list.Value(), probeMixIn(want, count), "ProgressiveList of %d zero chunks", count)
}

// TestFullActiveFields checks progressive containers with as many active_fields as there
// can be, and around the ends of their binary trees.
func TestFullActiveFields(t *testing.T) {
	for _, length := range []int{1, 2, 4, 5, 6, 20, 21, 22, 84, 85, 86, 319, 320} {
		for _, activeFields := range []string{
			strings.Repeat("1", length),
			strings.Repeat("0", length-1) + "1",
			strings.Repeat("0110001", 46)[322-length:],
		} {
			var (
				chunks [][]byte
				bits   []int
				fields []ssz2.Value
			)
			for i, digit := range activeFields {
				chunk := make([]byte, 40)
				if digit == '1' {
					chunk[0], chunk[39] = byte(i), byte(i>>8)+1
					fields = append(fields, ssz2.FromRoot(ssz2.Root(chunk)))
				}
				chunks = append(chunks, chunk)
				bits = append(bits, int(digit-'0'))
			}
			want := refMixInActiveFields(refMerkleizeProgressive(chunks, 1), bits)
			checkRoot(t, activeFields, ssz2.NewProgressiveContainer(activeFields).Value(fields...), hex.EncodeToString(want))
		}
	}
}

// TestUnionSelectors checks all selectors of the largest unions.
func TestUnionSelectors(t *testing.T) {
	var (
		value      = ssz2.FromRoot(ssz2.Root{0xab})
		selectors  []uint8
		union      = ssz2.NewUnion(128, false)
		withNone   = ssz2.NewUnion(128, true)
		compatible ssz2.Union
	)
	for selector := uint8(1); selector <= 127; selector++ {
		selectors = append(selectors, selector)
	}
	compatible = ssz2.NewCompatibleUnion(selectors...)

	for selector := range uint64(1000) {
		for name, test := range map[string]struct {
			value ssz2.Value
			valid bool
		}{
			"Union":           {union.Value(selector, value), selector <= 127},
			"Union with None": {withNone.Value(selector, value), selector >= 1 && selector <= 127},
			"CompatibleUnion": {compatible.Value(selector, value), selector >= 1 && selector <= 127},
		} {
			if test.valid {
				checkRoot(t, name, test.value, hex.EncodeToString(refMixInSelector([]byte{0xab}, selector)))
			} else if err := test.value.Err(); err != ssz2.ErrSelector {
				t.Errorf("%s: error for selector %d is %v, want %v", name, selector, err, ssz2.ErrSelector)
			}
		}
	}
}

// TestLengthMixIn checks lengths up to the largest one. No test can have a list that
// long, except for one of bits.
func TestLengthMixIn(t *testing.T) {
	lengths := []uint64{0, 1, 255, 256, math.MaxUint32, 1 << 32, 1<<32 + 1, 1 << 40, 1 << 63, math.MaxUint64}
	for _, root := range []ssz2.Root{{}, {1}} {
		for _, length := range lengths {
			if got, want := ssz2.MixIn(root, length), ssz2.Root(refMixInLength(root[:], length)); got != want {
				t.Errorf("length %d mixed into %x is %x, want %x", length, root, got, want)
			}
		}
	}
	if testing.Short() {
		return
	}
	// 1<<32 + 8 unset bits. All chunks are zeroed, and so are all binary trees of the
	// progressive tree: those of 1, 4, 16, ... chunks, with the last one padded.
	const length = 1<<32 + 8
	var (
		bits = make([]byte, length/8)
		zero = [][]byte{refPad(nil)}
		root = refPad(nil)
	)
	for depth := range 32 {
		zero = append(zero, refHash(zero[depth], zero[depth]))
	}
	for depth := 24; depth >= 0; depth -= 2 { // (4**13 - 1) / 3 chunks are the first ones with enough bits
		root = refHash(zero[depth], root)
	}
	checkRoot(t, "ProgressiveBitlist", ssz2.ProgressiveBitlist(length, bits), hex.EncodeToString(refMixInLength(root, length)))
	checkRoot(t, "Bitlist[2**40]", ssz2.Bitlist(1<<40, length, bits), hex.EncodeToString(refMixInLength(zero[32], length)))
}

// TestLargeByteList checks byte lists of some megabytes.
func TestLargeByteList(t *testing.T) {
	// The root was computed with progressive_byte_list_root of frame_tx_hashes.py in
	// assets/eip-8141 of ethereum/EIPs, for bytes(range(256)) * 16384 + b'\x01'.
	const want = "f6b064f1fc25750f481021aaf96195d0f33d039bbe83e3af697f1adb87880b11d42e1ee50d1a5b78"
	data := append(seq(4<<20), 1)

	random := make([]byte, 5<<20+1)
	rand.NewChaCha8([32]byte{3}).Read(random)

	probePaths(func(path string) {
		checkRoot(t, path+", in one part", ssz2.ProgressiveByteList(data), want)
		checkRoot(t, path+", in 1025 parts", ssz2.ProgressiveByteList(uneven(data)...), want)
	})
	if testing.Short() {
		return
	}
	elem := &sszType{Kind: "uint", Bits: 8}
	checkReference(t, &sszType{Kind: "progressive_list", Elem: elem}, random)
	checkReference(t, &sszType{Kind: "vector", Elem: elem, Length: uint64(len(random))}, random)
	checkReference(t, &sszType{Kind: "list", Elem: elem, Limit: 1 << 40}, random)
}
