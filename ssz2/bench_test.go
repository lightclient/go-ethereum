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
	"fmt"
	"testing"

	"github.com/ethereum/go-ethereum/ssz2"
	"github.com/holiman/uint256"
)

func benchmarkFrameTx(b *testing.B, hash func(*frameTx) error) {
	var vectors []frameTxVector
	readVectors(b, &vectors, "eip-8141", "transaction-hash-vectors.json")
	var mixed frameTxVector
	readVectors(b, &mixed, "eip-8141", "mixed-signatures.json")

	for _, v := range []frameTxVector{vectors[0], vectors[2], mixed} { // no-proofs, mixed, mixed-signatures
		b.Run(v.Name, func(b *testing.B) {
			tx := v.decode(b)
			b.ReportAllocs()
			for b.Loop() {
				if err := hash(tx); err != nil {
					b.Fatal(err)
				}
			}
		})
	}
}

func BenchmarkFrameTxSigHash(b *testing.B) {
	benchmarkFrameTx(b, func(tx *frameTx) error {
		_, err := ssz2.SigHash(tx.payload(), domainFrameTx)
		return err
	})
}

func BenchmarkFrameTxRoot(b *testing.B) {
	benchmarkFrameTx(b, func(tx *frameTx) error {
		_, err := tx.transaction().Root()
		return err
	})
}

func BenchmarkReceiptRoot(b *testing.B) {
	var vectors []receiptVector
	readVectors(b, &vectors, "eip-8141", "receipt-vectors.json")
	for _, v := range vectors { // four-frames
		b.Run(v.Name, func(b *testing.B) {
			receipt := v.receipt()
			b.ReportAllocs()
			for b.Loop() {
				if _, err := receipt.value().Root(); err != nil {
					b.Fatal(err)
				}
			}
		})
	}
}

func BenchmarkProgressiveByteList(b *testing.B) {
	for _, n := range []int{0, 40, 1024, 65536, 1048576} {
		b.Run(fmt.Sprint(n), func(b *testing.B) {
			data := seq(n)
			b.SetBytes(int64(n))
			b.ReportAllocs()
			for b.Loop() {
				if _, err := ssz2.ProgressiveByteList(data).Root(); err != nil {
					b.Fatal(err)
				}
			}
		})
	}
}

func BenchmarkListLimit(b *testing.B) {
	b.Run("2pow40", func(b *testing.B) {
		elems := []uint64{1, 2, 3}
		b.ReportAllocs()
		for b.Loop() {
			list := ssz2.NewList(ssz2.KindUint64, 1<<40)
			for _, elem := range elems {
				list.Append(ssz2.Uint64(elem))
			}
			if _, err := list.Value().Root(); err != nil {
				b.Fatal(err)
			}
		}
	})
}

// TestAllocs makes sure that hashing does not allocate, whether a value fits its type
// or not. There is a test of package core/types for the hashes that it computes.
func TestAllocs(t *testing.T) {
	var vectors []frameTxVector
	readVectors(t, &vectors, "eip-8141", "transaction-hash-vectors.json")
	var receipts []receiptVector
	readVectors(t, &receipts, "eip-8141", "receipt-vectors.json")

	var (
		tx      = vectors[2].decode(t)
		receipt = receipts[0].receipt()
		data    = seq(1 << 20)
		number  = uint256.NewInt(1)

		vector = func(elem ssz2.Kind, length uint64, value ssz2.Value) ssz2.Value {
			v := ssz2.NewVector(elem, length)
			for range 12 {
				v.Append(value)
			}
			return v.Value()
		}
		list = func(elem ssz2.Kind, limit uint64, value ssz2.Value) ssz2.Value {
			l := ssz2.NewList(elem, limit)
			for range 12 {
				l.Append(value)
			}
			return l.Value()
		}
		progressiveList = func(elem ssz2.Kind, value ssz2.Value) ssz2.Value {
			l := ssz2.NewProgressiveList(elem)
			for range 12 {
				l.Append(value)
			}
			return l.Value()
		}
	)
	for name, hash := range map[string]func(){
		"signature hash": func() { ssz2.SigHash(tx.payload(), domainFrameTx) },
		"transaction":    func() { tx.transaction().Root() },
		"receipt":        func() { receipt.value().Root() },

		"basic": func() {
			ssz2.Container(ssz2.Bool(true), ssz2.Uint8(1), ssz2.Uint16(1), ssz2.Uint32(1), ssz2.Uint64(1), ssz2.Uint128(number), ssz2.Uint256(number)).Root()
		},
		"byte vector":           func() { ssz2.ByteVector(1<<20, data).Root() },
		"byte list":             func() { ssz2.ByteList(1<<40, data[:3], data[3:]).Root() },
		"progressive byte list": func() { ssz2.ProgressiveByteList(data[:3], data[3:]).Root() },
		"bitvector":             func() { ssz2.Bitvector(8<<20, data).Root() },
		"bitlist":               func() { ssz2.Bitlist(1<<40, 8<<20, data).Root() },
		"progressive bitlist":   func() { ssz2.ProgressiveBitlist(8<<20, data).Root() },
		"vector":                func() { vector(ssz2.KindUint64, 12, ssz2.Uint64(1)).Root() },
		"list":                  func() { list(ssz2.KindComposite, 1<<40, ssz2.FromRoot(ssz2.Root{1})).Root() },
		"progressive list":      func() { progressiveList(ssz2.KindUint128, ssz2.Uint128(number)).Root() },
		"progressive container": func() { vectorSquare(1, 2).Root() },
		"union":                 func() { ssz2.Container(unionK.None(), unionK.Value(1, ssz2.Uint64(1))).Root() },
		"compatible union":      func() { unionL.Value(1, vectorSquare(1, 2)).Root() },

		"misfit integer":               func() { ssz2.Container(ssz2.Uint8(256), ssz2.ByteList(1, data)).Root() },
		"misfit byte list":             func() { ssz2.Container(ssz2.ByteList(1, data)).Root() },
		"misfit bitfield":              func() { ssz2.ProgressiveBitlist(1, []byte{2}).Root() },
		"misfit vector":                func() { vector(ssz2.KindUint64, 11, ssz2.Uint64(1)).Root() },
		"misfit list":                  func() { list(ssz2.KindUint64, 11, ssz2.Uint64(1)).Root() },
		"misfit element":               func() { progressiveList(ssz2.KindBool, ssz2.Uint8(1)).Root() },
		"misfit progressive container": func() { squareType.Value(ssz2.Uint16(1)).Root() },
		"misfit union":                 func() { unionL.Value(3, ssz2.Uint16(1)).Root() },
		"misfit signature hash":        func() { ssz2.SigHash(ssz2.Value{}, domainFrameTx) },
	} {
		if allocs := testing.AllocsPerRun(20, hash); allocs != 0 {
			t.Errorf("%s: %v allocations", name, allocs)
		}
	}
}
