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
	"bytes"
	"encoding/hex"
	"fmt"
	"slices"
	"testing"

	"github.com/ethereum/go-ethereum/ssz2"
	"github.com/holiman/uint256"
)

// The types of the test cases of EIP-8526. The two types that the EIP lists as
// illegal mix hash functions. They have no counterpart here, since this package
// has a single one.

func vectorA(elems ...uint64) ssz2.Value { // Vector[uint64, 6]
	v := ssz2.NewVector(ssz2.KindUint64, 6)
	for _, x := range elems {
		v.Append(ssz2.Uint64(x))
	}
	return v.Value()
}

func vectorB(elems ...uint64) ssz2.Value { // Vector[uint128, 5]
	return uint128Vector(5, elems...)
}

func uint128Vector(length uint64, elems ...uint64) ssz2.Value {
	v := ssz2.NewVector(ssz2.KindUint128, length)
	for _, x := range elems {
		v.Append(ssz2.Uint128(uint256.NewInt(x)))
	}
	return v.Value()
}

func vectorC(set ...int) ssz2.Value { // Bitvector[577]
	return ssz2.Bitvector(577, packBits(577, set...))
}

func vectorD(elems ...[]byte) ssz2.Value { // List[ByteVector[80], 4]
	l := ssz2.NewList(ssz2.KindComposite, 4)
	for _, b := range elems {
		l.Append(ssz2.ByteVector(80, b))
	}
	return l.Value()
}

func vectorE(x uint64) ssz2.Value { // Container: x: uint64
	return ssz2.Container(ssz2.Uint64(x))
}

func vectorF(elems ...uint64) ssz2.Value { // List[uint64, 9]
	l := ssz2.NewList(ssz2.KindUint64, 9)
	for _, x := range elems {
		l.Append(ssz2.Uint64(x))
	}
	return l.Value()
}

func vectorG(elems ...uint64) ssz2.Value { // Vector[uint256, 3]
	return uint256Vector(3, elems...)
}

func uint256Vector(length uint64, elems ...uint64) ssz2.Value {
	v := ssz2.NewVector(ssz2.KindUint256, length)
	for _, x := range elems {
		v.Append(ssz2.Uint256(uint256.NewInt(x)))
	}
	return v.Value()
}

func vectorH(length uint64, set ...int) ssz2.Value { // Bitlist[577]
	return ssz2.Bitlist(577, length, packBits(length, set...))
}

func vectorI(elems ...uint64) ssz2.Value { // ProgressiveList[uint256]
	l := ssz2.NewProgressiveList(ssz2.KindUint256)
	for _, x := range elems {
		l.Append(ssz2.Uint256(uint256.NewInt(x)))
	}
	return l.Value()
}

func vectorJ(length uint64, set ...int) ssz2.Value { // ProgressiveBitlist
	return ssz2.ProgressiveBitlist(length, packBits(length, set...))
}

var (
	squareType = ssz2.NewProgressiveContainer("101") // side: uint16, color: uint8
	unionK     = ssz2.NewUnion(2, true)              // Union[None, uint64]
	unionL     = ssz2.NewCompatibleUnion(1, 2)       // CompatibleUnion({1: Square, 2: Circle})
)

func vectorSquare(side, color uint64) ssz2.Value {
	return squareType.Value(ssz2.Uint16(side), ssz2.Uint8(color))
}

// packBits returns a bitfield of the given length, with some of its bits set.
func packBits(length uint64, set ...int) []byte {
	bits := make([]byte, (length+7)/8)
	for _, i := range set {
		bits[i/8] |= 1 << (i % 8)
	}
	return bits
}

// le returns x.to_bytes(size, "little").
func le(x byte, size int) []byte {
	b := make([]byte, size)
	b[0] = x
	return b
}

func cat(parts ...[]byte) []byte { return bytes.Join(parts, nil) }

func seq(n int) []byte { // bytes(range(n))
	b := make([]byte, n)
	for i := range b {
		b[i] = byte(i)
	}
	return b
}

// TestEIP8526Nodes checks the tables of EIP-8526 that give the nodes of a tree. Each
// node is computed as the table says. If it is the root of an object as well, so that
// this package can compute it, the object is given.
func TestEIP8526Nodes(t *testing.T) {
	type node struct {
		gindex   int
		computed []byte
		want     string
		object   ssz2.Value
	}
	shake := func(left, right []byte) []byte { return refShake(cat(left, right)) }
	zero := make([]byte, 40)

	var (
		b0 = cat(le(1, 16), le(2, 16), make([]byte, 8))
		b1 = cat(le(3, 16), le(4, 16), make([]byte, 8))
		b2 = cat(le(5, 16), make([]byte, 24))

		dElem = refShake(seq(80))
		dData = shake(shake(dElem, zero), refShake(make([]byte, 80)))

		f0 = cat(le(1, 8), le(2, 8), le(3, 8), le(4, 8), le(5, 8))
		f1 = cat(le(6, 8), make([]byte, 32))

		h0 = cat([]byte{1}, make([]byte, 31), []byte{1}, make([]byte, 7))
		h1 = cat([]byte{1}, make([]byte, 39))

		field0       = cat(le(1, 2), make([]byte, 38))
		field2       = cat(le(2, 1), make([]byte, 39))
		left         = shake(zero, field2)
		subtree1     = shake(left, refShake(make([]byte, 80)))
		progressive1 = shake(subtree1, zero)
		squareData   = shake(field0, progressive1)

		kSome = cat(le(1, 8), make([]byte, 32))
	)
	tests := []struct {
		name  string
		value ssz2.Value
		nodes []node
	}{
		{"b", vectorB(1, 2, 3, 4, 5), []node{
			{4, b0, "01000000000000000000000000000000020000000000000000000000000000000000000000000000", uint128Vector(2, 1, 2)},
			{5, b1, "03000000000000000000000000000000040000000000000000000000000000000000000000000000", uint128Vector(2, 3, 4)},
			{6, b2, "05000000000000000000000000000000000000000000000000000000000000000000000000000000", uint128Vector(1, 5)},
			{2, shake(b0, b1), "60db0ac6a32324a255268ade9b31709f6bcd38d7503e7309c88c50b34cbdeab67a1a3c838161c018", uint128Vector(4, 1, 2, 3, 4)},
			{3, shake(b2, zero), "a58d71c48309f90ac937faf3d1092a2b9d9ce3f010bddd10d65d3df5156fc7baa2f4fc36f00e707b", uint128Vector(4, 5, 0, 0, 0)},
			{1, shake(shake(b0, b1), shake(b2, zero)), "4b8d49e8c364fec34f884a018c1886fe97eaac0fb68f4c50df9c88c82d17dfb12c08c90ec5841ebd", ssz2.Value{}},
		}},
		{"d_one", vectorD(seq(80)), []node{
			{8, dElem, "c2a11a26513bc86d6251bb14da1e7dd654e1072daa0bc8f06eadc4e6bf0d5a50ca54790545b0f2f9", ssz2.ByteVector(80, seq(80))},
			{4, shake(dElem, zero), "f652ab994c9707224ffec7020c9e36c0045e0df76907bbafe60a1602759044128fa916a05fbbed0b", ssz2.Value{}},
			{5, refShake(make([]byte, 80)), "e23705e003f45d695b63c3e87ab8fdc8226b493e61c42df923cc0f03b553aaafeb3e73f6eebbc399", ssz2.ByteVector(80, make([]byte, 80))},
			{2, dData, "eed27b52faed7a274e6499f63a0f641376832ebfdf7e85edde0c591fc28336d9b553aae9f2be4022", ssz2.Container(ssz2.ByteVector(80, seq(80)), ssz2.Uint8(0), ssz2.Uint8(0))},
			{1, shake(dData, le(1, 40)), "e469c66c2c0dcc9cc80c6b9a93db9e4c2282ff2fb3d6a34b9a33a2c96ca2173bff0fbfadeb8b788f", ssz2.Value{}},
		}},
		{"e", vectorE(1), []node{
			{1, cat(le(1, 8), make([]byte, 32)), "01000000000000000000000000000000000000000000000000000000000000000000000000000000", ssz2.Uint64(1)},
		}},
		{"f", vectorF(1, 2, 3, 4, 5, 6), []node{
			{4, f0, "01000000000000000200000000000000030000000000000004000000000000000500000000000000", ssz2.ByteVector(40, f0)},
			{5, f1, "06000000000000000000000000000000000000000000000000000000000000000000000000000000", ssz2.Uint64(6)},
			{2, shake(f0, f1), "e0ba061b2cfabf115e5dc6385ef6cb07a720bc9fd7392b7f27788183dacbd49b9ea9457368fe3adf", vectorA(1, 2, 3, 4, 5, 6)},
			{1, shake(shake(f0, f1), le(6, 40)), "3d39c44e3a67974c80711572ac457d9f7d532265ab549436105113033d541d9bf76a1c3f66360930", ssz2.Value{}},
		}},
		{"h_bits", vectorH(577, 0, 256, 320), []node{
			{4, h0, "01000000000000000000000000000000000000000000000000000000000000000100000000000000", ssz2.Bitvector(320, h0)},
			{5, h1, "01000000000000000000000000000000000000000000000000000000000000000000000000000000", ssz2.Bitvector(257, h1[:33])},
			{2, shake(h0, h1), "1c5d47c0c5c84cad68e87016f81762da0cac30c9ef32c2f968a4a80ec5719f880596214245d5c919", vectorC(0, 256, 320)},
			{1, shake(shake(h0, h1), cat([]byte{577 % 256, 577 / 256}, make([]byte, 38))), "840c79dc9ee4c2a963c24fe0df9959599487d60d8a4f8c6534d5bef8cf0401650438609c60d67460", ssz2.Value{}},
		}},
		{"i_empty", vectorI(), []node{
			{2, zero, "00000000000000000000000000000000000000000000000000000000000000000000000000000000", ssz2.Uint256(nil)},
			{1, shake(zero, le(0, 40)), "e23705e003f45d695b63c3e87ab8fdc8226b493e61c42df923cc0f03b553aaafeb3e73f6eebbc399", ssz2.Value{}},
		}},
		{"square", vectorSquare(1, 2), []node{
			{4, field0, "01000000000000000000000000000000000000000000000000000000000000000000000000000000", ssz2.Uint16(1)},
			{40, zero, "00000000000000000000000000000000000000000000000000000000000000000000000000000000", ssz2.Value{}},
			{41, field2, "02000000000000000000000000000000000000000000000000000000000000000000000000000000", ssz2.Uint8(2)},
			{20, left, "681238541dea88254c6b92669f79924b8358ad7e19d3dc39ee78459609a93dd3e93debaa312bd51f", uint256Vector(2, 0, 2)},
			{10, subtree1, "0521d489cd5df3fb34d6b41d26fe1b721b56b35785b1b6c3f09c03e5bb44e5d38dd6e83b51b93f03", uint256Vector(4, 0, 2, 0, 0)},
			{5, progressive1, "6ceb9ce653e9eaba3d3fc7a54975afcf9e45766d264c732346d65a3351d38be797489ce985d1fe34", ssz2.Container(uint256Vector(4, 0, 2, 0, 0), ssz2.Uint8(0))},
			{2, squareData, "bc5cbde216cf7a2148b0e3d9833cfe51c25c262438898c3190a98f2482460673f18c13c7f93a062a", ssz2.Value{}},
			{1, shake(squareData, le(5, 40)), "cdc2e51953ba909eea00328a4d870707b5c3407ed33dd0a58759d0a406661e5379b4738d67c44ed4", ssz2.Value{}},
		}},
		{"k_none", unionK.None(), []node{
			{1, shake(zero, le(0, 40)), "e23705e003f45d695b63c3e87ab8fdc8226b493e61c42df923cc0f03b553aaafeb3e73f6eebbc399", ssz2.Value{}},
		}},
		{"k_some", unionK.Value(1, ssz2.Uint64(1)), []node{
			{2, kSome, "01000000000000000000000000000000000000000000000000000000000000000000000000000000", ssz2.Uint64(1)},
			{1, shake(kSome, le(1, 40)), "b516c8f362fc2f816a36b40a83184f675ae33b261f60199c5a04fac7a85b858be6f45d22bfbb4b69", ssz2.Value{}},
		}},
		{"basic", ssz2.Uint64(1), []node{
			{1, cat(le(1, 8), make([]byte, 32)), "01000000000000000000000000000000000000000000000000000000000000000000000000000000", ssz2.Value{}},
		}},
	}
	for _, test := range tests {
		for _, n := range test.nodes {
			if got := hex.EncodeToString(n.computed); got != n.want {
				t.Errorf("%s: node %d is %s, want %s", test.name, n.gindex, got, n.want)
			}
			if n.object != (ssz2.Value{}) {
				checkRoot(t, fmt.Sprintf("%s: object at node %d", test.name, n.gindex), n.object, n.want)
			}
		}
		// The last row of every table is the root.
		checkRoot(t, test.name, test.value, test.nodes[len(test.nodes)-1].want)
	}
}

// TestEIP8526FurtherValues checks the table of further values of EIP-8526.
func TestEIP8526FurtherValues(t *testing.T) {
	for _, test := range []struct {
		name  string
		value ssz2.Value
		want  string
	}{
		{"A([1, 2, 3, 4, 5, 6])", vectorA(1, 2, 3, 4, 5, 6), "e0ba061b2cfabf115e5dc6385ef6cb07a720bc9fd7392b7f27788183dacbd49b9ea9457368fe3adf"},
		{"C([k in [0, 256, 320] for k in range(577)])", vectorC(0, 256, 320), "1c5d47c0c5c84cad68e87016f81762da0cac30c9ef32c2f968a4a80ec5719f880596214245d5c919"},
		{"D([])", vectorD(), "5aa47a6cc1181945fb9ccec08782030cbd1d85469edb636cd2bbe12228769246ad827dd3bf024749"},
		{"G([1, 2, 3])", vectorG(1, 2, 3), "b9de43be23ea0b4056026192fd00b00f2399193bcbf9c72c2aec006b80cbf7a266015fbb2c74182f"},
		{"H([])", vectorH(0), "95f95044f85bd866b2acad61852750b5bfe39fc298cc9367189df221e54a13b72ee52b412c4003c3"},
		{"I([1, 2, 3, 4, 5, 6])", vectorI(1, 2, 3, 4, 5, 6), "5059cc77c3f7eeb15ee0a4233082ebafdfda9cf3415f135e7ed6007c21afe21367ca7dc7219fd112"},
		{"J([])", vectorJ(0), "e23705e003f45d695b63c3e87ab8fdc8226b493e61c42df923cc0f03b553aaafeb3e73f6eebbc399"},
		{"J([k in [0, 256, 320] for k in range(321)])", vectorJ(321, 0, 256, 320), "108b35c628beb68e3fc0f712c86a03cf654800bec2087ac7fcbd747fc79df2e110886cf01ae91cca"},
		{"L(selector=1, data=Square(side=1, color=2))", unionL.Value(1, vectorSquare(1, 2)), "3fd5b3d00199ccfb8dfbc4ab62cbf3e02dc57259676372adec3b43e2c007d1cce903d5ab95bb688c"},
	} {
		checkRoot(t, test.name, test.value, test.want)
	}
}

// TestEIP6493 checks the test cases of EIP-6493.
func TestEIP6493(t *testing.T) {
	var (
		object     = ssz2.FromRoot(ssz2.Root(slices.Repeat([]byte{0x11}, 40)))
		domainType = ssz2.DomainType{0x22, 0x33, 0x44, 0x55}
		domain     = ssz2.Domain(cat(domainType[:], slices.Repeat([]byte{0x66}, 36)))
	)
	got, err := ssz2.SigningHash(object, domain)
	if want := "540f60754e9ca8011d7e9a23beeac1be9f038f0563ed6d397152f56b95d86584f226a633970078b8"; err != nil || hex.EncodeToString(got[:]) != want {
		t.Errorf("SigningHash is %x, %v, want %s", got, err, want)
	}
	got, err = ssz2.SigHash(object, domainType)
	if want := "179e83318fdbda5c9b724f81414a1b9fc9ebeba9ac1730f59872fe2c36ae1f2e0e87a57bcd958fc7"; err != nil || hex.EncodeToString(got[:]) != want {
		t.Errorf("SigHash is %x, %v, want %s", got, err, want)
	}
}

func checkRoot(t *testing.T, name string, value ssz2.Value, want string) {
	t.Helper()
	root, err := value.Root()
	if err != nil {
		t.Errorf("%s: %v", name, err)
	} else if got := hex.EncodeToString(root[:]); got != want {
		t.Errorf("%s: root is %s, want %s", name, got, want)
	}
}
