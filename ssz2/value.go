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
	"math"

	"github.com/holiman/uint256"
)

// Value is a value of an SSZ type, reduced to its hash_tree_root.
//
// A Value that does not fit its type has an error instead of a root, and so does
// every Value that is made of it. The zero Value has no root either.
type Value struct {
	root Root
	kind Kind  // 0 if there is no root
	err  error // why there is none, nil for the zero Value
}

// Kind is what a list or vector has to know about the type of its elements: which of the
// basic types it is, whose values are packed into chunks, or that it is a composite one.
type Kind uint8

// The kinds of values. All that are not a boolean or an integer are composite.
const (
	KindBool Kind = iota + 1
	KindUint8
	KindUint16
	KindUint32
	KindUint64
	KindUint128
	KindUint256
	KindComposite
)

// size returns the number of bytes that a value takes up in a chunk, or 0 if k is
// not one of the constants. The root of a composite value fills the chunk.
func (k Kind) size() int {
	switch k {
	case KindBool, KindUint8:
		return 1
	case KindUint16:
		return 2
	case KindUint32:
		return 4
	case KindUint64:
		return 8
	case KindUint128:
		return 16
	case KindUint256:
		return 32
	case KindComposite:
		return chunkSize
	}
	return 0
}

func composite(root Root) Value {
	return Value{root: root, kind: KindComposite}
}

func fail(err error) Value {
	return Value{err: err}
}

// Root returns hash_tree_root(v), or the error of [Value.Err].
func (v Value) Root() (Root, error) {
	return v.root, v.Err()
}

// Err returns nil if v has a root. Otherwise it returns the first error in v.
// Containers and unions check their children first. Lists and vectors check the
// type itself before reporting the first error of Append. Err does not hash anything.
func (v Value) Err() error {
	switch {
	case v.kind != 0:
		return nil
	case v.err != nil:
		return v.err
	}
	return ErrNoValue
}

// firstError returns the first error of the values that a composite one is made of.
func firstError(values []Value) error {
	for i := range values {
		if err := values[i].Err(); err != nil {
			return err
		}
	}
	return nil
}

// FromRoot returns the composite value that has the given root. It is for a part of
// an object whose root was computed before.
func FromRoot(root Root) Value {
	return composite(root)
}

// Bool returns the value of a boolean.
func Bool(b bool) Value {
	if b {
		return basic(KindBool, 1)
	}
	return basic(KindBool, 0)
}

// Uint8 returns the value of a uint8. Like the other integer functions, it takes a
// larger type and fails with [ErrRange] if x overflows, so that callers have no reason
// to convert, and thereby truncate, an integer that was not validated.
func Uint8(x uint64) Value { return basic(KindUint8, x) }

// Uint16 returns the value of a uint16.
func Uint16(x uint64) Value { return basic(KindUint16, x) }

// Uint32 returns the value of a uint32.
func Uint32(x uint64) Value { return basic(KindUint32, x) }

// Uint64 returns the value of a uint64.
func Uint64(x uint64) Value { return basic(KindUint64, x) }

func basic(kind Kind, x uint64) Value {
	if x>>(8*kind.size()) != 0 {
		return fail(ErrRange)
	}
	v := Value{kind: kind}
	binary.LittleEndian.PutUint64(v.root[:], x)
	return v
}

// Uint128 returns the value of a uint128. Nil is zero, as in package rlp.
func Uint128(x *uint256.Int) Value {
	if x != nil && x[2]|x[3] != 0 {
		return fail(ErrRange)
	}
	v := Uint256(x)
	v.kind = KindUint128
	return v
}

// Uint256 returns the value of a uint256. Nil is zero, as in package rlp.
func Uint256(x *uint256.Int) Value {
	v := Value{kind: KindUint256}
	if x != nil {
		for i, word := range x {
			binary.LittleEndian.PutUint64(v.root[8*i:], word)
		}
	}
	return v
}

// ByteVector returns the value of a ByteVector[length], also written BytesN. It fails
// with [ErrLength] if b is shorter or longer.
func ByteVector(length uint64, b []byte) Value {
	switch {
	case length == 0:
		return fail(ErrIllegalType)
	case uint64(len(b)) != length:
		return fail(ErrLength)
	}
	n := chunkCount(length, chunkSize)
	r := reader{parts: [][]byte{b}}
	return composite(r.binaryRoot(n, treeDepth(n)))
}

// ByteList returns the value of a ByteList[limit] that consists of the given parts, one
// after the other. It fails with [ErrLimit] if they have more than limit bytes.
func ByteList(limit uint64, parts ...[]byte) Value {
	n, err := totalLen(limit, parts)
	if err != nil {
		return fail(err)
	}
	r := reader{parts: parts}
	return composite(mixIn(r.binaryRoot(chunkCount(n, chunkSize), treeDepth(chunkCount(limit, chunkSize))), n))
}

// ProgressiveByteList returns the value of a ProgressiveByteList that consists of the
// given parts, one after the other. It fails with [ErrLimit] if their total length
// exceeds 2**64-1.
func ProgressiveByteList(parts ...[]byte) Value {
	n, err := totalLen(math.MaxUint64, parts)
	if err != nil {
		return fail(err)
	}
	r := reader{parts: parts}
	return composite(mixIn(r.progressiveRoot(chunkCount(n, chunkSize), 0), n))
}

// Bitvector returns the value of a Bitvector[length].
//
// Like those of the other bitfields, its bits are packed: bit i is the bit i%8 of
// bits[i/8], counted from the least significant one. It fails with [ErrLength] if bits
// does not have the number of bytes that this takes, and with [ErrRange] if a bit past
// the length is set.
func Bitvector(length uint64, bits []byte) Value {
	if length == 0 {
		return fail(ErrIllegalType)
	}
	if err := checkBits(length, bits); err != nil {
		return fail(err)
	}
	n := chunkCount(length, bitsPerChunk)
	r := reader{parts: [][]byte{bits}}
	return composite(r.binaryRoot(n, treeDepth(n)))
}

// Bitlist returns the value of a Bitlist[limit] of the given length, which may be
// zero. It fails with [ErrLimit] if the length exceeds the limit. The packing and
// the checks for [ErrLength] and [ErrRange] are those of [Bitvector]. There is no
// delimiting bit, which exists in the serialization only.
func Bitlist(limit, length uint64, bits []byte) Value {
	if length > limit {
		return fail(ErrLimit)
	}
	if err := checkBits(length, bits); err != nil {
		return fail(err)
	}
	r := reader{parts: [][]byte{bits}}
	return composite(mixIn(r.binaryRoot(chunkCount(length, bitsPerChunk), treeDepth(chunkCount(limit, bitsPerChunk))), length))
}

// ProgressiveBitlist is like [Bitlist] without a limit. The length may be zero.
func ProgressiveBitlist(length uint64, bits []byte) Value {
	if err := checkBits(length, bits); err != nil {
		return fail(err)
	}
	r := reader{parts: [][]byte{bits}}
	return composite(mixIn(r.progressiveRoot(chunkCount(length, bitsPerChunk), 0), length))
}

// totalLen counts the elements of all parts, which may share their backing array.
// Check before adding: even a sum of slice lengths can overflow uint64.
func totalLen[T any](limit uint64, parts [][]T) (uint64, error) {
	var n uint64
	for _, part := range parts {
		size := uint64(len(part))
		if size > limit-n {
			return 0, ErrLimit
		}
		n += size
	}
	return n, nil
}

// checkBits returns an error unless bits is the packed form of length bits.
func checkBits(length uint64, bits []byte) error {
	if uint64(len(bits)) != chunkCount(length, 8) {
		return ErrLength
	}
	if rest := length % 8; rest != 0 && bits[len(bits)-1]>>rest != 0 {
		return ErrRange
	}
	return nil
}

// Container returns the value of a Container with the given fields. It fails with
// [ErrIllegalType] if there are none.
func Container(fields ...Value) Value {
	if err := firstError(fields); err != nil {
		return fail(err)
	}
	if len(fields) == 0 {
		return fail(ErrIllegalType)
	}
	var t tree[binaryStack]
	for i := range fields {
		t.add(&fields[i].root, 0)
	}
	return composite(t.root(treeDepth(uint64(len(fields)))))
}

// ProgressiveContainer is a type ProgressiveContainer(active_fields) of EIP-7495.
type ProgressiveContainer struct {
	active Root // active_fields as a chunk
	length int  // number of active_fields
	fields int  // number of those that are 1
}

// NewProgressiveContainer returns the type with the given active_fields, one digit for
// each: "101" stands for active_fields=[1, 0, 1].
//
// It panics if there is no such type, and is meant for package variables. There have to
// be 1 to 320 active_fields, and the last one has to be 1.
func NewProgressiveContainer(activeFields string) ProgressiveContainer {
	c := ProgressiveContainer{length: len(activeFields)}
	if c.length == 0 || c.length > bitsPerChunk || activeFields[c.length-1] != '1' {
		panic("ssz2: active_fields need 1 to 320 entries and a 1 as the last one")
	}
	for i := range c.length {
		switch activeFields[i] {
		case '0':
		case '1':
			c.active[i/8] |= 1 << (i % 8)
			c.fields++
		default:
			panic("ssz2: active_fields have an entry that is neither 0 nor 1")
		}
	}
	return c
}

// Value returns the value of the container with the given fields. It checks the
// fields first, then fails with [ErrIllegalType] for the zero ProgressiveContainer
// or [ErrLength] unless there is one field for every 1 in active_fields.
func (c ProgressiveContainer) Value(fields ...Value) Value {
	if err := firstError(fields); err != nil {
		return fail(err)
	}
	switch {
	case c.length == 0:
		return fail(ErrIllegalType)
	case len(fields) != c.fields:
		return fail(ErrLength)
	}
	// Even with all 320 positions, the smaller stack suffices.
	t := tree[binaryStack]{progressive: true}
	for i := range c.length {
		if c.active[i/8]>>(i%8)&1 == 0 {
			t.add(&zeroRoots[0], 0)
			continue
		}
		t.add(&fields[0].root, 0)
		fields = fields[1:]
	}
	root := t.root(0)
	hash(&root, &root, &c.active)
	return composite(root)
}

// maxSelector is the largest selector of a union. The others are reserved.
const maxSelector = 127

// Union is a Union type, or a CompatibleUnion type of EIP-8016. Both are defined by the
// selectors that they have. The zero Union has no options, not even None.
type Union struct {
	options [maxSelector/64 + 1]uint64 // the bit of every selector that has a type
	none    bool                       // selector 0 stands for None
}

// NewUnion returns the type Union[type_0, type_1, ...] with the given number of
// options. With hasNone, type_0 is None.
//
// It panics if there is no such type, and is meant for package variables. There have to
// be 1 to 128 options, and None cannot be the only one.
func NewUnion(options int, hasNone bool) Union {
	if options < 1 || options > maxSelector+1 || hasNone && options == 1 {
		panic("ssz2: a union needs 1 to 128 options, one of which is not None")
	}
	var u Union
	for i := range options {
		u.options[i/64] |= 1 << (i % 64)
	}
	if hasNone {
		u.options[0] &^= 1
		u.none = true
	}
	return u
}

// NewCompatibleUnion returns the type CompatibleUnion({selector: type, ...}) with the
// given selectors.
//
// It panics if there is no such type, and is meant for package variables. There has to
// be a selector, and each of them has to be unique and in the range of 1 to 127.
func NewCompatibleUnion(selectors ...uint8) Union {
	if len(selectors) == 0 {
		panic("ssz2: a compatible union needs a selector")
	}
	var u Union
	for _, s := range selectors {
		if s < 1 || s > maxSelector || u.has(uint64(s)) {
			panic("ssz2: the selectors of a compatible union have to be unique and in the range of 1 to 127")
		}
		u.options[s/64] |= 1 << (s % 64)
	}
	return u
}

func (u *Union) has(selector uint64) bool {
	return selector <= maxSelector && u.options[selector/64]>>(selector%64)&1 == 1
}

// Value returns the value of the union that holds v, a value of the type that the
// selector stands for. It returns the error of v first, then [ErrSelector] if
// there is no such type.
func (u Union) Value(selector uint64, v Value) Value {
	if err := v.Err(); err != nil {
		return fail(err)
	}
	if !u.has(selector) {
		return fail(ErrSelector)
	}
	return composite(mixIn(v.root, selector))
}

// None returns the value of the union that holds None. It fails with [ErrSelector] if
// this is not one of its options.
func (u Union) None() Value {
	if !u.none {
		return fail(ErrSelector)
	}
	return composite(mixIn(Root{}, 0))
}
