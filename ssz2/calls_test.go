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
	"math/rand/v2"
	"slices"
	"testing"

	"github.com/ethereum/go-ethereum/ssz2"
	"github.com/holiman/uint256"
)

// FuzzCalls makes the calls that the input encodes, in any order and with any arguments
// and results of earlier calls. No call may panic, every value must have the error that
// the documentation promises, and the same calls must have the same results again.
func FuzzCalls(f *testing.F) {
	src := rand.NewChaCha8([32]byte{6})
	for i := range 200 {
		calls := make([]byte, 5*i)
		src.Read(calls)
		f.Add(calls)
	}
	f.Fuzz(func(t *testing.T, calls []byte) {
		if len(calls) > 1<<12 {
			t.Skip("too slow")
		}
		first := caller{calls: calls}
		first.run(t)
		again := caller{calls: calls}
		again.run(t)
		if !slices.Equal(first.results, again.results) {
			t.Fatal("the same calls have other results")
		}
	})
}

// caller makes the calls of a test.
type caller struct {
	calls   []byte
	results []result
	lists   []*openList
}

// result is a value with the kind and the error that it should have.
type result struct {
	value ssz2.Value
	kind  ssz2.Kind
	err   error
}

// openList is a list or vector with the elements that were appended.
type openList struct {
	seq interface {
		Append(ssz2.Value)
		Value() ssz2.Value
	}
	kind   ssz2.Kind
	vector bool
	max    uint64
	elems  []result
}

// err returns the error that the value of the list should have.
func (l *openList) err() error {
	if l.kind < ssz2.KindBool || l.kind > ssz2.KindComposite || l.vector && l.max == 0 {
		return ssz2.ErrIllegalType
	}
	for i, elem := range l.elems {
		switch {
		case elem.err != nil:
			return elem.err
		case elem.kind != l.kind:
			return ssz2.ErrElementType
		case uint64(i) >= l.max && l.vector:
			return ssz2.ErrLength
		case uint64(i) >= l.max:
			return ssz2.ErrLimit
		}
	}
	if l.vector && uint64(len(l.elems)) != l.max {
		return ssz2.ErrLength
	}
	return nil
}

func (c *caller) byte() byte {
	if len(c.calls) == 0 {
		return 0
	}
	b := c.calls[0]
	c.calls = c.calls[1:]
	return b
}

// uint returns any number of up to 3 significant bits, small ones more often.
func (c *caller) uint() uint64 {
	b := c.byte()
	if b < 128 {
		return uint64(b % 16)
	}
	return uint64(b%8) << (b / 8 % 16 * 4)
}

// data returns some of the bytes that encode the next calls.
func (c *caller) data() []byte {
	return c.calls[:min(c.uint(), uint64(len(c.calls)))]
}

func (c *caller) result() result {
	if len(c.results) == 0 {
		return result{err: ssz2.ErrNoValue}
	}
	return c.results[c.uint()%uint64(len(c.results))]
}

func (c *caller) fields() (values []ssz2.Value, err error) {
	for range c.uint() % 32 {
		field := c.result()
		if values = append(values, field.value); err == nil {
			err = field.err
		}
	}
	return values, err
}

// run makes all calls and checks their results.
func (c *caller) run(t *testing.T) {
	for len(c.calls) > 0 {
		r, ok := c.call()
		if !ok {
			continue
		}
		c.results = append(c.results, r)

		root, err := r.value.Root()
		hash, hashErr := ssz2.SigHash(r.value, domainFrameTx)
		if !errors.Is(err, r.err) || r.value.Err() != err || hashErr != err {
			t.Fatalf("error of result %d is %v, that of Err %v, that of SigHash %v, want %v", len(c.results)-1, err, r.value.Err(), hashErr, r.err)
		}
		if err != nil && (root != ssz2.Root{} || hash != ssz2.Root{}) {
			t.Fatalf("result %d has root %x and signing hash %x with error %v", len(c.results)-1, root, hash, err)
		}
	}
}

// call makes the next call. It has no result if it only changes a list.
func (c *caller) call() (r result, ok bool) {
	composite := func(value ssz2.Value, err error) (result, bool) {
		return result{value, ssz2.KindComposite, err}, true
	}
	switch op := c.byte() % 24; op {
	case 0:
		return result{ssz2.Bool(c.byte()&1 == 1), ssz2.KindBool, nil}, true
	case 1, 2, 3, 4:
		x := c.uint()
		r = []result{
			{ssz2.Uint8(x), ssz2.KindUint8, errorIf(x>>8 != 0, ssz2.ErrRange)},
			{ssz2.Uint16(x), ssz2.KindUint16, errorIf(x>>16 != 0, ssz2.ErrRange)},
			{ssz2.Uint32(x), ssz2.KindUint32, errorIf(x>>32 != 0, ssz2.ErrRange)},
			{ssz2.Uint64(x), ssz2.KindUint64, nil},
		}[op-1]
		return r, true
	case 5:
		x := &uint256.Int{c.uint(), c.uint(), c.uint(), 0}
		return result{ssz2.Uint128(x), ssz2.KindUint128, errorIf(x.BitLen() > 128, ssz2.ErrRange)}, true
	case 6:
		return result{ssz2.Uint128(nil), ssz2.KindUint128, nil}, true
	case 7:
		return result{ssz2.Uint256(&uint256.Int{c.uint(), c.uint(), c.uint(), c.uint()}), ssz2.KindUint256, nil}, true
	case 8:
		length, b := c.uint(), c.data()
		return composite(ssz2.ByteVector(length, b), firstErr(
			errorIf(length == 0, ssz2.ErrIllegalType),
			errorIf(uint64(len(b)) != length, ssz2.ErrLength),
		))
	case 9:
		limit, a, b := c.uint(), c.data(), c.data()
		return composite(ssz2.ByteList(limit, a, b), errorIf(uint64(len(a)+len(b)) > limit, ssz2.ErrLimit))
	case 10:
		return composite(ssz2.ProgressiveByteList(c.data(), c.data(), c.data()), nil)
	case 11, 12, 13:
		limit, length, bits := c.uint(), c.uint(), c.data()
		var (
			unused  = 8*uint64(len(bits)) - length
			misfits = firstErr(
				errorIf(length > 8*uint64(len(bits)) || unused > 7, ssz2.ErrLength),
				errorIf(len(bits) > 0 && uint64(bits[max(1, len(bits))-1])>>((8-unused)%64) != 0, ssz2.ErrRange),
			)
		)
		switch op {
		case 11:
			return composite(ssz2.Bitvector(length, bits), firstErr(errorIf(length == 0, ssz2.ErrIllegalType), misfits))
		case 12:
			return composite(ssz2.Bitlist(limit, length, bits), firstErr(errorIf(length > limit, ssz2.ErrLimit), misfits))
		}
		return composite(ssz2.ProgressiveBitlist(length, bits), misfits)
	case 14:
		return composite(ssz2.FromRoot(ssz2.Root{c.byte()}), nil)
	case 15:
		return result{err: ssz2.ErrNoValue}, true

	case 16:
		fields, err := c.fields()
		return composite(ssz2.Container(fields...), firstErr(err, errorIf(len(fields) == 0, ssz2.ErrIllegalType)))
	case 17:
		fields, err := c.fields()
		return composite(ssz2.ProgressiveContainer{}.Value(fields...), firstErr(err, ssz2.ErrIllegalType))
	case 18:
		var (
			activeFields = fmt.Sprintf("%b", c.uint()|1)
			count        int
		)
		for _, digit := range activeFields {
			count += int(digit - '0')
		}
		fields, err := c.fields()
		return composite(ssz2.NewProgressiveContainer(activeFields).Value(fields...), firstErr(err, errorIf(len(fields) != count, ssz2.ErrLength)))
	case 19:
		var (
			options  = 2 + c.uint()%127
			selector = c.uint()
			union    = ssz2.NewUnion(int(options), options%2 == 1)
			value    = c.result()
		)
		if c.byte()%4 == 0 {
			return composite(union.None(), errorIf(options%2 == 0, ssz2.ErrSelector))
		}
		valid := selector < options && (selector > 0 || options%2 == 0)
		return composite(union.Value(selector, value.value), firstErr(value.err, errorIf(!valid, ssz2.ErrSelector)))
	case 20:
		var (
			option   = 1 + c.uint()%126
			selector = c.uint()
			value    = c.result()
			valid    = selector == option || selector == 127
		)
		return composite(ssz2.NewCompatibleUnion(127, uint8(option)).Value(selector, value.value), firstErr(value.err, errorIf(!valid, ssz2.ErrSelector)))

	case 21:
		l := &openList{kind: ssz2.Kind(c.byte() % 10), max: c.uint()}
		switch c.byte() % 3 {
		case 0:
			list := ssz2.NewList(l.kind, l.max)
			l.seq = &list
		case 1:
			vector := ssz2.NewVector(l.kind, l.max)
			l.seq, l.vector = &vector, true
		case 2:
			list := ssz2.NewProgressiveList(l.kind)
			l.seq, l.max = &list, 1<<64-1
		}
		c.lists = append(c.lists, l)
		return r, false
	}
	// The other calls are those of a list.
	if len(c.lists) == 0 {
		return r, false
	}
	l := c.lists[c.uint()%uint64(len(c.lists))]
	for range c.uint() % 128 {
		elem := c.result()
		l.seq.Append(elem.value)
		l.elems = append(l.elems, elem)
	}
	return composite(l.seq.Value(), l.err())
}

func errorIf(condition bool, err error) error {
	if condition {
		return err
	}
	return nil
}

// firstErr returns the first error, if there is one.
func firstErr(errs ...error) error {
	for _, err := range errs {
		if err != nil {
			return err
		}
	}
	return nil
}
