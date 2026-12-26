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
	"errors"
	"fmt"

	"github.com/ethereum/go-ethereum/ssz2"
)

// The types of the example in EIP-8016. The declarations leave out the types of the
// fields and options, because the values bring them along.
//
//	class Square(ProgressiveContainer(active_fields=[1, 0, 1])):
//	    side: uint16
//	    color: uint8
//
//	class Circle(ProgressiveContainer(active_fields=[0, 1, 1])):
//	    radius: uint16
//	    color: uint8
//
//	Shape = CompatibleUnion({1: Square, 2: Circle})
var (
	Square = ssz2.NewProgressiveContainer("101")
	Circle = ssz2.NewProgressiveContainer("011")
	Shape  = ssz2.NewCompatibleUnion(1, 2)
)

func Example() {
	square := Shape.Value(1, Square.Value(
		ssz2.Uint16(1), // side
		ssz2.Uint8(2),  // color
	))
	circle := Shape.Value(2, Circle.Value(
		ssz2.Uint16(3), // radius
		ssz2.Uint8(4),  // color
	))
	root, err := square.Root()
	fmt.Printf("%x %v\n", root, err)

	// List[Shape, 4]
	shapes := ssz2.NewList(ssz2.KindComposite, 4)
	shapes.Append(square)
	shapes.Append(circle)
	root, err = shapes.Value().Root()
	fmt.Printf("%x %v\n", root, err)

	// Output:
	// 3fd5b3d00199ccfb8dfbc4ab62cbf3e02dc57259676372adec3b43e2c007d1cce903d5ab95bb688c <nil>
	// 95caa6f891a0cefa29883eab185e7aeebcae8ffee31fe6b3f847758037fa07c3f4de22ee6477072c <nil>
}

// A value that does not fit its type has an error instead of a root, and so does
// everything that it is a part of.
func Example_misfit() {
	numbers := ssz2.NewList(ssz2.KindUint64, 2) // List[uint64, 2]
	for i := range uint64(3) {
		numbers.Append(ssz2.Uint64(i))
	}
	object := ssz2.Container(ssz2.Bool(true), numbers.Value())

	root, err := object.Root()
	fmt.Printf("%x\n", root[:4])
	fmt.Println(err)
	fmt.Println(errors.Is(err, ssz2.ErrLimit))

	// Output:
	// 00000000
	// ssz2: length exceeds the limit of the type
	// true
}

// The signing hash of an object of which only the root is at hand.
func ExampleSigHash() {
	root := ssz2.Root{1, 2, 3}
	hash, err := ssz2.SigHash(ssz2.FromRoot(root), ssz2.DomainType{0x06, 0x00, 0x00, 0x08})
	fmt.Printf("%x %v\n", hash, err)

	// Output:
	// 1bcd87d4d74eb972856ca78265ab41cd55efdbcddbf34760f8b9afc89a6dfb7fdeed9b80e5eecba2 <nil>
}
