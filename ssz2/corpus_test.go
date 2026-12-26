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
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common/hexutil"
	"github.com/ethereum/go-ethereum/ssz2"
	"github.com/holiman/uint256"
)

// sszType is an SSZ type that is known at run time only. Its JSON form is the TYPE
// of the reference corpus.
type sszType struct {
	Kind         string     `json:"kind"`
	Bits         int        `json:"bits"`
	Elem         *sszType   `json:"elem"`
	Length       uint64     `json:"length"`
	Limit        uint64     `json:"limit"`
	ActiveFields []int      `json:"active_fields"`
	Fields       []sszField `json:"fields"`
	Options      sszOptions `json:"options"`
}

type sszField struct {
	Name string   `json:"name"`
	Type *sszType `json:"type"`
}

// sszOptions are the options of a union by selector. The None option is nil.
type sszOptions map[uint64]*sszType

// UnmarshalJSON takes the array of a union or the object of a compatible union.
func (o *sszOptions) UnmarshalJSON(data []byte) error {
	*o = make(sszOptions)
	if data[0] == '[' {
		var list []*sszType
		if err := json.Unmarshal(data, &list); err != nil {
			return err
		}
		for i, typ := range list {
			(*o)[uint64(i)] = typ
		}
		return nil
	}
	var object map[string]*sszType
	if err := json.Unmarshal(data, &object); err != nil {
		return err
	}
	for key, typ := range object {
		selector, err := strconv.ParseUint(key, 10, 64)
		if err != nil {
			return err
		}
		(*o)[selector] = typ
	}
	return nil
}

// The values of an sszType are:
//
//	uint                             *uint256.Int
//	boolean                          bool
//	vector, list, progressive_list   []byte if the elements are uint8, or []any
//	bitvector, bitlist, ...          []bool
//	container, progressive_container []any, in the order of the fields
//	union, compatible_union          unionValue
type unionValue struct {
	selector uint64
	value    any // nil for None
}

func (typ *sszType) isBytes() bool {
	return typ.Elem != nil && typ.Elem.Kind == "uint" && typ.Elem.Bits == 8
}

// parse returns the value of the type for a VALUE of the reference corpus.
func (typ *sszType) parse(data json.RawMessage) (any, error) {
	switch typ.Kind {
	case "uint":
		var dec string
		if err := json.Unmarshal(data, &dec); err != nil {
			return nil, err
		}
		return uint256.FromDecimal(dec)

	case "boolean":
		var b bool
		err := json.Unmarshal(data, &b)
		return b, err

	case "vector", "list", "progressive_list":
		if typ.isBytes() {
			var b hexutil.Bytes
			err := json.Unmarshal(data, &b)
			return []byte(b), err
		}
		var list []json.RawMessage
		if err := json.Unmarshal(data, &list); err != nil {
			return nil, err
		}
		values := make([]any, len(list))
		for i := range list {
			value, err := typ.Elem.parse(list[i])
			if err != nil {
				return nil, fmt.Errorf("element %d: %w", i, err)
			}
			values[i] = value
		}
		return values, nil

	case "bitvector", "bitlist", "progressive_bitlist":
		var digits string
		if err := json.Unmarshal(data, &digits); err != nil {
			return nil, err
		}
		bits := make([]bool, len(digits))
		for i, digit := range digits {
			if digit != '0' && digit != '1' {
				return nil, fmt.Errorf("invalid bit %q", digit)
			}
			bits[i] = digit == '1'
		}
		return bits, nil

	case "container", "progressive_container":
		var object map[string]json.RawMessage
		if err := json.Unmarshal(data, &object); err != nil {
			return nil, err
		}
		if len(object) != len(typ.Fields) {
			return nil, fmt.Errorf("%d values for %d fields", len(object), len(typ.Fields))
		}
		values := make([]any, len(typ.Fields))
		for i, field := range typ.Fields {
			if _, ok := object[field.Name]; !ok {
				return nil, fmt.Errorf("no value for field %s", field.Name)
			}
			value, err := field.Type.parse(object[field.Name])
			if err != nil {
				return nil, fmt.Errorf("field %s: %w", field.Name, err)
			}
			values[i] = value
		}
		return values, nil

	case "union", "compatible_union":
		var object struct {
			Selector *uint64
			Value    json.RawMessage
		}
		if err := json.Unmarshal(data, &object); err != nil {
			return nil, err
		}
		if object.Selector == nil {
			return nil, errors.New("no selector")
		}
		option, ok := typ.Options[*object.Selector]
		if !ok {
			return nil, fmt.Errorf("no option for selector %d", *object.Selector)
		}
		if option == nil {
			if string(object.Value) != "null" {
				return nil, fmt.Errorf("value %s for the None option", object.Value)
			}
			return unionValue{*object.Selector, nil}, nil
		}
		value, err := option.parse(object.Value)
		return unionValue{*object.Selector, value}, err
	}
	return nil, fmt.Errorf("unknown kind %q", typ.Kind)
}

// kind returns the element type of this package for the type.
func (typ *sszType) kind() ssz2.Kind {
	switch typ.Kind {
	case "boolean":
		return ssz2.KindBool
	case "uint":
		return map[int]ssz2.Kind{
			8: ssz2.KindUint8, 16: ssz2.KindUint16, 32: ssz2.KindUint32,
			64: ssz2.KindUint64, 128: ssz2.KindUint128, 256: ssz2.KindUint256,
		}[typ.Bits]
	}
	return ssz2.KindComposite
}

// declare returns the result of a constructor for a type. It panics if SSZ does not have
// the type, in which case ok is false.
func declare[T any](constructor func() T) (typ T, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			if msg, isString := r.(string); !isString || !strings.HasPrefix(msg, "ssz2: ") {
				panic(r)
			}
		}
	}()
	return constructor(), true
}

// value builds a value of the type with the API of this package. Its error is not
// always the right one if the API has no way to express the misfit.
func (typ *sszType) value(v any) ssz2.Value {
	switch typ.Kind {
	case "uint":
		x := v.(*uint256.Int)
		switch {
		case typ.Bits == 256:
			return ssz2.Uint256(x)
		case typ.Bits == 128:
			return ssz2.Uint128(x)
		case !x.IsUint64():
			return ssz2.Value{}
		}
		return map[int]func(uint64) ssz2.Value{8: ssz2.Uint8, 16: ssz2.Uint16, 32: ssz2.Uint32, 64: ssz2.Uint64}[typ.Bits](x.Uint64())

	case "boolean":
		return ssz2.Bool(v.(bool))

	case "vector":
		if b, ok := v.([]byte); ok {
			return ssz2.ByteVector(typ.Length, b)
		}
		list := ssz2.NewVector(typ.Elem.kind(), typ.Length)
		for _, elem := range v.([]any) {
			list.Append(typ.Elem.value(elem))
		}
		return list.Value()

	case "list":
		if b, ok := v.([]byte); ok {
			return ssz2.ByteList(typ.Limit, b)
		}
		list := ssz2.NewList(typ.Elem.kind(), typ.Limit)
		for _, elem := range v.([]any) {
			list.Append(typ.Elem.value(elem))
		}
		return list.Value()

	case "progressive_list":
		if b, ok := v.([]byte); ok {
			return ssz2.ProgressiveByteList(b)
		}
		list := ssz2.NewProgressiveList(typ.Elem.kind())
		for _, elem := range v.([]any) {
			list.Append(typ.Elem.value(elem))
		}
		return list.Value()

	case "bitvector", "bitlist", "progressive_bitlist":
		var (
			bits   = v.([]bool)
			length = uint64(len(bits))
			set    []int
		)
		for i, bit := range bits {
			if bit {
				set = append(set, i)
			}
		}
		switch typ.Kind {
		case "bitvector":
			if length != typ.Length {
				return ssz2.Value{} // The packed form does not always tell.
			}
			return ssz2.Bitvector(typ.Length, packBits(length, set...))
		case "bitlist":
			return ssz2.Bitlist(typ.Limit, length, packBits(length, set...))
		}
		return ssz2.ProgressiveBitlist(length, packBits(length, set...))

	case "container", "progressive_container":
		var fields []ssz2.Value
		for i, field := range typ.Fields {
			fields = append(fields, field.Type.value(v.([]any)[i]))
		}
		if typ.Kind == "container" {
			return ssz2.Container(fields...)
		}
		var activeFields strings.Builder
		for _, active := range typ.ActiveFields {
			activeFields.WriteString(strconv.Itoa(active))
		}
		container, ok := declare(func() ssz2.ProgressiveContainer { return ssz2.NewProgressiveContainer(activeFields.String()) })
		if !ok {
			return ssz2.Value{}
		}
		return container.Value(fields...)

	case "union", "compatible_union":
		union, ok := declare(typ.union)
		if !ok {
			return ssz2.Value{}
		}
		u := v.(unionValue)
		if u.value == nil {
			if u.selector != 0 {
				return ssz2.Value{}
			}
			return union.None()
		}
		data := ssz2.Bool(true)
		if option := typ.Options[u.selector]; option != nil {
			data = option.value(u.value)
		}
		return union.Value(u.selector, data)
	}
	panic("unknown kind " + typ.Kind)
}

// union returns the union type of this package for the type, or panics.
func (typ *sszType) union() ssz2.Union {
	if typ.Kind == "union" {
		none, ok := typ.Options[0]
		return ssz2.NewUnion(len(typ.Options), ok && none == nil)
	}
	var selectors []uint8
	for selector := range typ.Options {
		selectors = append(selectors, uint8(min(selector, 255)))
	}
	return ssz2.NewCompatibleUnion(selectors...)
}

// TestCorpus checks the cases of the reference corpus. The naive implementation has
// to agree with them as well, since the other tests rely on it.
func TestCorpus(t *testing.T) {
	dir := filepath.Join("testdata", "corpus")
	files, err := filepath.Glob(filepath.Join(dir, "*.json"))
	if err != nil {
		t.Fatal(err)
	}
	if len(files) == 0 {
		t.Fatalf("no corpus files in %s", dir)
	}
	for _, family := range []string{
		"basic", "bits", "bytes", "composite_sequences", "containers", "eip8141",
		"progressive_containers", "random", "uints", "unions",
	} {
		if !slices.Contains(files, filepath.Join(dir, family+".json")) {
			t.Errorf("missing corpus family %s", family)
		}
	}
	for _, file := range files {
		t.Run(filepath.Base(file), func(t *testing.T) {
			data, err := os.ReadFile(file)
			if err != nil {
				t.Fatal(err)
			}
			var corpus struct {
				Format int
				Cases  []struct {
					Name  string
					Type  *sszType
					Value json.RawMessage
					Root  hexutil.Bytes
				}
			}
			if err := json.Unmarshal(data, &corpus); err != nil {
				t.Fatal(err)
			}
			if corpus.Format != 1 {
				t.Fatalf("corpus has format %d, want 1", corpus.Format)
			}
			if len(corpus.Cases) == 0 {
				t.Fatal("corpus has no cases")
			}
			for _, c := range corpus.Cases {
				value, err := c.Type.parse(c.Value)
				if err != nil {
					t.Errorf("%s: %v", c.Name, err)
					continue
				}
				checkRoot(t, c.Name, c.Type.value(value), fmt.Sprintf("%x", []byte(c.Root)))

				if ref, err := refRoot(c.Type, value); err != nil || !bytes.Equal(ref, c.Root) {
					t.Errorf("%s: naive root is %x, %v, want %x", c.Name, ref, err, []byte(c.Root))
				}
			}
			t.Logf("%d cases", len(corpus.Cases))
		})
	}
}
