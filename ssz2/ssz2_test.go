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
	"bytes"
	"crypto/sha3"
	"errors"
	"fmt"
	"math"
	"math/rand/v2"
	"reflect"
	"slices"
	"strings"
	"sync"
	"testing"

	"github.com/holiman/uint256"
)

func vectorOf(elem Kind, length uint64, elems ...Value) Value {
	v := NewVector(elem, length)
	for _, elem := range elems {
		v.Append(elem)
	}
	return v.Value()
}

func listOf(elem Kind, limit uint64, elems ...Value) Value {
	l := NewList(elem, limit)
	for _, elem := range elems {
		l.Append(elem)
	}
	return l.Value()
}

func progressiveListOf(elem Kind, elems ...Value) Value {
	l := NewProgressiveList(elem)
	for _, elem := range elems {
		l.Append(elem)
	}
	return l.Value()
}

// TestMisfits checks that a value that does not fit its type has an error, and
// never a root.
func TestMisfits(t *testing.T) {
	var (
		one     = Uint64(1)
		bytes32 = ByteVector(32, make([]byte, 32))
		bad     = Uint8(256) // ErrRange
		pow128  = new(uint256.Int).Lsh(uint256.NewInt(1), 128)
		pow192  = new(uint256.Int).Lsh(uint256.NewInt(1), 192)
		maximum = new(uint256.Int).SetAllOne()

		square     = NewProgressiveContainer("101")
		option     = NewUnion(2, true)
		pair       = NewUnion(2, false)
		compatible = NewCompatibleUnion(1, 127)
	)
	for _, test := range []struct {
		name  string
		value Value
		want  error
	}{
		{"uint8 of 256", Uint8(256), ErrRange},
		{"uint8 of 2**64-1", Uint8(math.MaxUint64), ErrRange},
		{"uint16 of 2**16", Uint16(1 << 16), ErrRange},
		{"uint32 of 2**32", Uint32(1 << 32), ErrRange},
		{"uint128 of 2**128", Uint128(pow128), ErrRange},
		{"uint128 of 2**192", Uint128(pow192), ErrRange},
		{"uint128 of 2**256-1", Uint128(maximum), ErrRange},

		{"ByteVector[0]", ByteVector(0, nil), ErrIllegalType},
		{"ByteVector[20] of no bytes", ByteVector(20, nil), ErrLength},
		{"ByteVector[20] of 19 bytes", ByteVector(20, make([]byte, 19)), ErrLength},
		{"ByteVector[20] of 21 bytes", ByteVector(20, make([]byte, 21)), ErrLength},
		{"ByteVector[2**64-1]", ByteVector(math.MaxUint64, nil), ErrLength},
		{"ByteList[4] of 5 bytes", ByteList(4, make([]byte, 5)), ErrLimit},
		{"ByteList[4] of 3 and 2 bytes", ByteList(4, make([]byte, 3), make([]byte, 2)), ErrLimit},
		{"ByteList[0] of 1 byte", ByteList(0, make([]byte, 1)), ErrLimit},

		{"Bitvector[0]", Bitvector(0, nil), ErrIllegalType},
		{"Bitvector[9] of 1 byte", Bitvector(9, make([]byte, 1)), ErrLength},
		{"Bitvector[9] of 3 bytes", Bitvector(9, make([]byte, 3)), ErrLength},
		{"Bitvector[9] with bit 9", Bitvector(9, []byte{0, 2}), ErrRange},
		{"Bitvector[8] with a delimiting bit", Bitvector(8, []byte{0, 1}), ErrLength},
		{"Bitvector[2**64-1] of no bytes", Bitvector(math.MaxUint64, nil), ErrLength},
		{"Bitlist[8] of 9 bits", Bitlist(8, 9, make([]byte, 2)), ErrLimit},
		{"Bitlist[0] of 1 bit", Bitlist(0, 1, make([]byte, 1)), ErrLimit},
		{"Bitlist[16] with 1 byte for 9 bits", Bitlist(16, 9, make([]byte, 1)), ErrLength},
		{"Bitlist[16] with 1 byte for no bits", Bitlist(16, 0, make([]byte, 1)), ErrLength},
		{"Bitlist[16] with a delimiting bit", Bitlist(16, 9, []byte{0, 2}), ErrRange},
		{"Bitlist[2**64-1] of no bytes", Bitlist(math.MaxUint64, math.MaxUint64, nil), ErrLength},
		{"ProgressiveBitlist with 1 byte for 9 bits", ProgressiveBitlist(9, make([]byte, 1)), ErrLength},
		{"ProgressiveBitlist with a delimiting bit", ProgressiveBitlist(9, []byte{0, 2}), ErrRange},

		{"Vector[uint64, 0]", vectorOf(KindUint64, 0), ErrIllegalType},
		{"Vector[uint64, 0] of 1 element", vectorOf(KindUint64, 0, one), ErrIllegalType},
		{"Vector[uint64, 2] of no elements", vectorOf(KindUint64, 2), ErrLength},
		{"Vector[uint64, 2] of 1 element", vectorOf(KindUint64, 2, one), ErrLength},
		{"Vector[uint64, 2] of 3 elements", vectorOf(KindUint64, 2, one, one, one), ErrLength},
		{"Vector[uint64, 2] of a uint32", vectorOf(KindUint64, 2, one, Uint32(1)), ErrElementType},
		{"Vector[uint256, 2] of a Bytes32", vectorOf(KindUint256, 2, Uint256(nil), bytes32), ErrElementType},
		{"Vector with a misfit", vectorOf(KindUint64, 2, one, bad), ErrRange},
		{"Vector with a zero Value", vectorOf(KindUint64, 2, Value{}, one), ErrNoValue},
		{"Vector of kind 0", vectorOf(0, 2), ErrIllegalType},
		{"zero Vector", new(Vector).Value(), ErrIllegalType},

		{"List[uint64, 2] of 3 elements", listOf(KindUint64, 2, one, one, one), ErrLimit},
		{"List[uint64, 0] of 1 element", listOf(KindUint64, 0, one), ErrLimit},
		{"List[uint32, 4] of a uint64", listOf(KindUint32, 4, one), ErrElementType},
		{"List[uint8, 4] of a boolean", listOf(KindUint8, 4, Uint8(1), Bool(true)), ErrElementType},
		{"List[boolean, 4] of a uint8", listOf(KindBool, 4, Bool(true), Uint8(1)), ErrElementType},
		{"List[uint256, 4] of a Bytes32", listOf(KindUint256, 4, bytes32), ErrElementType},
		{"List[Bytes32, 4] of a uint256", listOf(KindComposite, 4, bytes32, Uint256(nil)), ErrElementType},
		{"List with a misfit", listOf(KindUint8, 4, bad), ErrRange},
		{"List with a zero Value", listOf(KindUint64, 4, Value{}), ErrNoValue},
		{"List with a misfit past the limit", listOf(KindUint64, 1, one, one, bad), ErrLimit},
		{"List with a misfit before the limit", listOf(KindUint64, 1, bad, one, one), ErrRange},
		{"List of kind 0", listOf(0, 4), ErrIllegalType},
		{"List of kind 0 with a zero Value", listOf(0, 4, Value{}), ErrIllegalType},
		{"List of an unknown kind", listOf(KindComposite+1, 4), ErrIllegalType},
		{"List of an unknown kind of 1 element", listOf(KindComposite+1, 4, one), ErrIllegalType},
		{"zero List", new(List).Value(), ErrIllegalType},

		{"ProgressiveList[uint64] of a uint32", progressiveListOf(KindUint64, one, Uint32(1)), ErrElementType},
		{"ProgressiveList with a misfit", progressiveListOf(KindUint64, one, bad), ErrRange},
		{"ProgressiveList with a zero Value", progressiveListOf(KindComposite, Value{}), ErrNoValue},
		{"zero ProgressiveList", new(ProgressiveList).Value(), ErrIllegalType},

		{"Container without fields", Container(), ErrIllegalType},
		{"Container with a misfit", Container(one, bad), ErrRange},
		{"Container with a zero Value", Container(Value{}), ErrNoValue},

		{"ProgressiveContainer without fields", square.Value(), ErrLength},
		{"ProgressiveContainer with a field missing", square.Value(one), ErrLength},
		{"ProgressiveContainer with a field for the 0", square.Value(one, one, one), ErrLength},
		{"ProgressiveContainer with a misfit", square.Value(bad, one), ErrRange},
		{"ProgressiveContainer with a misfit too many", square.Value(one, one, bad), ErrRange},
		{"ProgressiveContainer with a zero Value", square.Value(one, Value{}), ErrNoValue},
		{"zero ProgressiveContainer", ProgressiveContainer{}.Value(), ErrIllegalType},
		{"zero ProgressiveContainer with a field", ProgressiveContainer{}.Value(one), ErrIllegalType},

		{"Union with the selector after the last", option.Value(2, one), ErrSelector},
		{"Union with selector 128", NewUnion(128, false).Value(128, one), ErrSelector},
		{"Union with selector 256", option.Value(256, one), ErrSelector},
		{"Union with selector 257", option.Value(257, one), ErrSelector},
		{"Union with a value for None", option.Value(0, one), ErrSelector},
		{"Union with None for a value", pair.None(), ErrSelector},
		{"Union with a misfit", pair.Value(0, bad), ErrRange},
		{"Union with a misfit and a bad selector", pair.Value(2, bad), ErrRange},
		{"Union with a zero Value", option.Value(1, Value{}), ErrNoValue},
		{"zero Union", Union{}.Value(0, one), ErrSelector},
		{"zero Union with None", Union{}.None(), ErrSelector},
		{"CompatibleUnion with selector 0", compatible.Value(0, one), ErrSelector},
		{"CompatibleUnion with selector 2", compatible.Value(2, one), ErrSelector},
		{"CompatibleUnion with selector 128", compatible.Value(128, one), ErrSelector},
		{"CompatibleUnion with selector 257", compatible.Value(257, one), ErrSelector},
		{"CompatibleUnion with None", compatible.None(), ErrSelector},
		{"CompatibleUnion with a misfit", compatible.Value(1, bad), ErrRange},
		{"CompatibleUnion with a zero Value", compatible.Value(1, Value{}), ErrNoValue},

		{"zero Value", Value{}, ErrNoValue},
		{"nested misfit", Container(one, compatible.Value(1, square.Value(progressiveListOf(KindComposite, bytes32, Container(bad)), one))), ErrRange},
		{"first of two misfits", Container(progressiveListOf(KindUint8, bad, Value{}), Value{}), ErrRange},
	} {
		if err := test.value.Err(); err != test.want || !errors.Is(err, test.want) {
			t.Errorf("%s: error is %v, want %v", test.name, err, test.want)
		}
		if root, err := test.value.Root(); err != test.want || root != (Root{}) {
			t.Errorf("%s: root is %x, %v, want error %v", test.name, root, err, test.want)
		}
		if hash, err := SigningHash(test.value, Domain{}); err != test.want || hash != (Root{}) {
			t.Errorf("%s: SigningHash is %x, %v, want error %v", test.name, hash, err, test.want)
		}
		if hash, err := SigHash(test.value, DomainType{}); err != test.want || hash != (Root{}) {
			t.Errorf("%s: SigHash is %x, %v, want error %v", test.name, hash, err, test.want)
		}
	}
}

// TestIllegalTypes checks that a type that SSZ does not have cannot be declared.
func TestIllegalTypes(t *testing.T) {
	for name, declare := range map[string]func(){
		"active_fields without entries":     func() { NewProgressiveContainer("") },
		"active_fields without a 1":         func() { NewProgressiveContainer("0") },
		"active_fields that end in 0":       func() { NewProgressiveContainer("10") },
		"321 active_fields":                 func() { NewProgressiveContainer(strings.Repeat("1", 321)) },
		"active_fields with a 2":            func() { NewProgressiveContainer("121") },
		"active_fields as a list":           func() { NewProgressiveContainer("1,0,1") },
		"Union without options":             func() { NewUnion(0, false) },
		"Union with -1 options":             func() { NewUnion(-1, false) },
		"Union with 129 options":            func() { NewUnion(129, false) },
		"Union[None]":                       func() { NewUnion(1, true) },
		"CompatibleUnion without options":   func() { NewCompatibleUnion() },
		"CompatibleUnion with selector 0":   func() { NewCompatibleUnion(1, 0) },
		"CompatibleUnion with selector 128": func() { NewCompatibleUnion(128) },
		"CompatibleUnion with selector 255": func() { NewCompatibleUnion(255) },
		"CompatibleUnion with 2 twice":      func() { NewCompatibleUnion(2, 1, 2) },
	} {
		func() {
			defer func() {
				if msg, ok := recover().(string); !ok || !strings.HasPrefix(msg, "ssz2: ") {
					t.Errorf("%s: panic is %q, want one of this package", name, msg)
				}
			}()
			declare()
		}()
	}
}

// TestLimits checks the largest values that fit their types.
func TestLimits(t *testing.T) {
	maximum := new(uint256.Int).SetAllOne()
	for _, test := range []struct {
		name  string
		value Value
		want  []byte // of the only chunk, without padding
	}{
		{"uint8", Uint8(math.MaxUint8), bytes.Repeat([]byte{0xff}, 1)},
		{"uint16", Uint16(math.MaxUint16), bytes.Repeat([]byte{0xff}, 2)},
		{"uint32", Uint32(math.MaxUint32), bytes.Repeat([]byte{0xff}, 4)},
		{"uint64", Uint64(math.MaxUint64), bytes.Repeat([]byte{0xff}, 8)},
		{"uint128", Uint128(new(uint256.Int).Rsh(maximum, 128)), bytes.Repeat([]byte{0xff}, 16)},
		{"uint256", Uint256(maximum), bytes.Repeat([]byte{0xff}, 32)},
		{"nil uint128", Uint128(nil), nil},
		{"nil uint256", Uint256(nil), nil},
		{"ByteVector[40]", ByteVector(40, bytes.Repeat([]byte{0xff}, 40)), bytes.Repeat([]byte{0xff}, 40)},
		{"Bitvector[320]", Bitvector(320, bytes.Repeat([]byte{0xff}, 40)), bytes.Repeat([]byte{0xff}, 40)},
		{"FromRoot", FromRoot(Root(bytes.Repeat([]byte{0xff}, 40))), bytes.Repeat([]byte{0xff}, 40)},
	} {
		root, err := test.value.Root()
		if err != nil || !bytes.Equal(root[:len(test.want)], test.want) || !bytes.Equal(root[len(test.want):], make([]byte, 40-len(test.want))) {
			t.Errorf("%s: root is %x, %v, want %x", test.name, root, err, test.want)
		}
	}
	for name, value := range map[string]Value{
		"List[uint8, 0]":             listOf(KindUint8, 0),
		"ByteList[0]":                ByteList(0),
		"Bitlist[0]":                 Bitlist(0, 0, nil),
		"last of 128 options":        NewUnion(128, true).Value(127, Bool(true)),
		"last compatible selector":   NewCompatibleUnion(127).Value(127, Bool(true)),
		"only option":                NewUnion(1, false).Value(0, Bool(true)),
		"None":                       NewUnion(2, true).None(),
		"ByteList[4] of 2 and 2":     ByteList(4, make([]byte, 2), nil, make([]byte, 2)),
		"root in a list":             listOf(KindComposite, 1, FromRoot(Root{})),
		"ProgressiveContainer of 1s": NewProgressiveContainer("1").Value(Bool(true)),
	} {
		if err := value.Err(); err != nil {
			t.Errorf("%s: %v", name, err)
		}
	}
}

// TestSequenceTypes checks that a conversion cannot give a list the wrong
// Merkleization, such as a length mix-in on a vector.
func TestSequenceTypes(t *testing.T) {
	types := []reflect.Type{reflect.TypeFor[Vector](), reflect.TypeFor[List](), reflect.TypeFor[ProgressiveList]()}
	for _, from := range types {
		for _, to := range types {
			if from != to && from.ConvertibleTo(to) {
				t.Errorf("%v converts to %v", from, to)
			}
		}
	}
}

// TestValueKeepsList checks that a list can grow after a call of Value.
func TestValueKeepsList(t *testing.T) {
	elems := make([]Value, 50)
	for i := range elems {
		elems[i] = Uint64(uint64(i))
	}
	var (
		progressive = NewProgressiveList(KindUint64)
		list        = NewList(KindUint64, 50)
		vector      = NewVector(KindUint64, 50)
	)
	for i := range elems {
		if got, want := progressive.Value(), progressiveListOf(KindUint64, elems[:i]...); got != want {
			t.Fatalf("ProgressiveList of %d elements is %x, want %x", i, got.root, want.root)
		}
		if got, want := list.Value(), listOf(KindUint64, 50, elems[:i]...); got != want {
			t.Fatalf("List of %d elements is %x, want %x", i, got.root, want.root)
		}
		if err := vector.Value().Err(); err != ErrLength {
			t.Fatalf("Vector of %d elements has error %v, want %v", i, err, ErrLength)
		}
		progressive.Append(elems[i])
		list.Append(elems[i])
		vector.Append(elems[i])
	}
	if got, want := vector.Value(), vectorOf(KindUint64, 50, elems...); got != want || got.err != nil {
		t.Fatalf("Vector is %x, %v, want %x", got.root, got.err, want.root)
	}
}

// TestPartLengths uses zero-sized elements so that even the largest possible
// slice takes no space. Two such parts and one element reach 2**64-1 on 64-bit
// machines and 2**32-1 on 32-bit machines.
func TestPartLengths(t *testing.T) {
	part := make([]struct{}, math.MaxInt)
	parts := [][]struct{}{part, part, part[:1]}
	limit := 2*uint64(math.MaxInt) + 1
	if n, err := totalLen(limit, parts); n != limit || err != nil {
		t.Errorf("length %d, %v, want %d", n, err, limit)
	}
	for _, extra := range []int{1, 2} {
		if _, err := totalLen(limit, append(parts, part[:extra])); err != ErrLimit {
			t.Errorf("%d extra bytes: %v, want ErrLimit", extra, err)
		}
	}
}

// TestListMaxLength fills all 64 slots of a bounded list with zero subtrees.
func TestListMaxLength(t *testing.T) {
	list := NewList(KindComposite, math.MaxUint64)
	for d := 63; d > 0; d-- {
		list.tree.add(&zeroRoots[d], d)
		list.count += 1 << d
	}
	list.Append(FromRoot(Root{}))
	want := mixIn(zeroRoots[64], math.MaxUint64)
	if got, err := list.Value().Root(); err != nil || got != want {
		t.Fatalf("root %x, %v, want %x", got, err, want)
	}
	list.Append(FromRoot(Root{}))
	if got, err := list.Value().Root(); err != ErrLimit || got != (Root{}) {
		t.Errorf("one too many: root %x, %v, want ErrLimit", got, err)
	}
}

// TestProgressiveListLimit adds whole zero subtrees in place of trillions of
// individual appends, then a single nonzero element through the public API.
func TestProgressiveListLimit(t *testing.T) {
	for _, test := range []struct {
		depth int
		count uint64 // chunks in the unfinished tree, before the last element
		nodes int
	}{
		{44, 1<<42 - 1, 64},              // before chunk 10,262,108,525,909
		{64, 1<<63 - 1, 95},              // the largest possible stack
		{64, math.MaxUint64*2/3 - 1, 64}, // the last element brings the length to 2**64-1
	} {
		list := NewProgressiveList(KindComposite)
		for d := 0; d < test.depth; d += 2 {
			list.tree.add(&zeroRoots[d], d)
			list.count += 1 << d
		}
		for d := test.depth - 1; d >= 0; d-- {
			if test.count>>d&1 != 0 {
				list.tree.add(&zeroRoots[d], d)
				list.count += 1 << d
			}
		}
		if list.tree.nodes != test.nodes {
			t.Fatalf("depth %d, count %d: %d nodes, want %d", test.depth, test.count, list.tree.nodes, test.nodes)
		}
		length := list.count + 1
		// Compute the path from the nonzero leaf through the last tree, then
		// fold the complete trees in front of it.
		leaf := Root{7}
		want := leaf
		for d := range test.depth {
			if test.count>>d&1 == 0 {
				hash(&want, &want, &zeroRoots[d])
			} else {
				hash(&want, &zeroRoots[d], &want)
			}
		}
		hash(&want, &want, &Root{})
		for d := test.depth - 2; d >= 0; d -= 2 {
			hash(&want, &zeroRoots[d], &want)
		}
		if test.depth == 44 {
			// A partially filled chunk is pushed by Value instead of Append.
			packed := NewProgressiveList(KindUint64)
			packed.tree, packed.count = list.tree, list.count*5
			packed.Append(Uint64(7))
			packedRoot := mixIn(want, list.count*5+1)
			if got, err := packed.Value().Root(); err != nil || got != packedRoot {
				t.Errorf("partial chunk: root %x, %v, want %x", got, err, packedRoot)
			}
		}
		list.Append(FromRoot(leaf))
		want = mixIn(want, length)
		if got, err := list.Value().Root(); err != nil || got != want {
			t.Errorf("length %d: root %x, %v, want %x", length, got, err, want)
		}
		if length == math.MaxUint64 {
			list.Append(FromRoot(leaf))
			if got, err := list.Value().Root(); err != ErrLimit || got != (Root{}) {
				t.Errorf("one too many: root %x, %v, want ErrLimit", got, err)
			}
		}
	}
}

// TestHash compares both ways of hashing a block with the standard library.
func TestHash(t *testing.T) {
	src := rand.NewChaCha8([32]byte{4})
	for range 1000 {
		var left, right, got Root
		src.Read(left[:])
		src.Read(right[:])
		want := Root(sha3.SumSHAKE256(append(left[:], right[:]...), 40))

		if hash(&got, &left, &right); got != want {
			t.Fatalf("hash is %x, want %x", got, want)
		}
		l, r := left, right
		if hash(&l, &l, &right); l != want {
			t.Fatalf("hash into the left node is %x, want %x", l, want)
		}
		if hash(&r, &left, &r); r != want {
			t.Fatalf("hash into the right node is %x, want %x", r, want)
		}
	}
	for n := range blockSize {
		data := make([]byte, n)
		src.Read(data)
		if got, want := shake256(data), Root(sha3.SumSHAKE256(data, 40)); got != want {
			t.Fatalf("SHAKE256 of %d bytes is %x, want %x", n, got, want)
		}
	}
}

// TestHashPairs compares the hashes of several nodes with those of single ones.
func TestHashPairs(t *testing.T) {
	src := rand.NewChaCha8([32]byte{5})
	for n := range 14 {
		for range 100 {
			var (
				nodes = make([]Root, 2*n)
				want  = make([]Root, n)
				got   = make([]Root, n)
			)
			for i := range nodes {
				src.Read(nodes[i][:])
			}
			for i := range want {
				hash(&want[i], &nodes[2*i], &nodes[2*i+1])
			}
			if hashPairs(got, nodes); !slices.Equal(got, want) {
				t.Fatalf("hashes of %d pairs are %x, want %x", n, got, want)
			}
			if hashPairs(nodes[:n], nodes); !slices.Equal(nodes[:n], want) {
				t.Fatalf("hashes of %d pairs in place are %x, want %x", n, nodes[:n], want)
			}
		}
	}
}

func BenchmarkHashPairs(b *testing.B) {
	for n := 1; n <= 8; n *= 2 {
		b.Run(fmt.Sprint(n), func(b *testing.B) {
			nodes := make([]Root, 2*n)
			for b.Loop() {
				hashPairs(nodes[:n], nodes)
			}
			b.ReportMetric(float64(b.Elapsed().Nanoseconds())/float64(b.N*n), "ns/node")
		})
	}
}

// TestConcurrent hashes in many goroutines, for the race detector. They share a type
// and a value.
func TestConcurrent(t *testing.T) {
	var (
		pair  = NewProgressiveContainer("11")
		part  = ByteList(4, []byte{1, 2, 3})
		data  = make([]byte, 10000)
		value = func() Value {
			return pair.Value(ProgressiveByteList(data), progressiveListOf(KindComposite, part, part))
		}
		want = value()
		wg   sync.WaitGroup
	)
	for range 16 {
		wg.Go(func() {
			for range 50 {
				if got := value(); got != want {
					t.Errorf("root is %x, want %x", got.root, want.root)
				}
			}
		})
	}
	wg.Wait()
}
