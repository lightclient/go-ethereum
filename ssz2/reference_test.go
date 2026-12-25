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
	"crypto/sha3"
	"encoding/binary"
	"errors"
	"fmt"
	"math"
	"math/big"
	"math/rand/v2"
	"slices"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/ssz2"
	"github.com/holiman/uint256"
)

// This file has a second implementation of hash_tree_root. It follows the text of
// the specifications, which the comments quote, and shares no code with the
// package. Where they conflict, the later one applies, in this order:
// simple-serialize.md, EIP-7916, EIP-7495, EIP-8016, EIP-8526.

const refBytesPerChunk = 40

// refError is raised for a value that does not fit its type.
type refError string

func refAssert(ok bool, msg string) {
	if !ok {
		panic(refError(msg))
	}
}

// refRoot returns hash_tree_root(value, hash=Hasher.shake256_320).
func refRoot(typ *sszType, value any) (root []byte, err error) {
	defer func() {
		if r := recover(); r != nil {
			msg, ok := r.(refError)
			if !ok {
				panic(r)
			}
			root, err = nil, errors.New(string(msg))
		}
	}()
	return refHashTreeRoot(typ, value), nil
}

// "SHAKE256/320, the SHAKE256 function of FIPS 202 with an output of 40 bytes".
func refShake(data []byte) []byte {
	return sha3.SumSHAKE256(data, 40)
}

func refPad(b []byte) []byte {
	refAssert(len(b) <= refBytesPerChunk, "more than a chunk")
	return append(slices.Clone(b), make([]byte, refBytesPerChunk-len(b))...)
}

// "hash(a, b): Given a and b of at most BYTES_PER_CHUNK bytes each, right-pad each
// with zeroes to BYTES_PER_CHUNK bytes and return H(a + b)."
func refHash(a, b []byte) []byte {
	return refShake(append(refPad(a), refPad(b)...))
}

func refIsBasic(typ *sszType) bool {
	return typ.Kind == "uint" || typ.Kind == "boolean"
}

// "size_of(B), where B is a basic type: the length, in bytes, of the serialized
// form of the basic type."
func refSizeOf(typ *sszType) uint64 {
	if typ.Kind == "boolean" {
		return 1
	}
	return uint64(typ.Bits) / 8
}

// refSerialize returns the serialization of a basic value.
func refSerialize(typ *sszType, value any) []byte {
	if typ.Kind == "boolean" {
		if value.(bool) {
			return []byte{1}
		}
		return []byte{0}
	}
	// "value.to_bytes(N // BITS_PER_BYTE, "little")"
	x := value.(*uint256.Int).ToBig()
	refAssert(x.BitLen() <= typ.Bits, "integer overflow")
	b := x.FillBytes(make([]byte, typ.Bits/8))
	slices.Reverse(b)
	return b
}

// "chunk_count(type)":
func refChunkCount(typ *sszType) *big.Int {
	n := new(big.Int).SetUint64(typ.Limit)
	if typ.Kind == "bitvector" {
		n.SetUint64(typ.Length)
	}
	ceilDiv := func(per uint64) *big.Int {
		d := new(big.Int).SetUint64(per)
		n.Add(n, d)
		n.Sub(n, big.NewInt(1))
		return n.Div(n, d)
	}
	switch {
	case typ.Kind == "bitlist" || typ.Kind == "bitvector":
		// "Bitlist[N] and Bitvector[N]: (N + 8 * BYTES_PER_CHUNK - 1) // (8 * BYTES_PER_CHUNK)"
		return ceilDiv(8 * refBytesPerChunk)
	case refIsBasic(typ.Elem):
		// "List[B, N] and Vector[B, N], where B is a basic type: (N + n - 1) // n,
		// where n = BYTES_PER_CHUNK // size_of(B)"
		return ceilDiv(refBytesPerChunk / refSizeOf(typ.Elem))
	}
	// "List[C, N] and Vector[C, N], where C is a composite type: N"
	return n
}

// "pack(values): Given ordered objects of the same basic type B:"
func refPack(typ *sszType, values []any) (chunks [][]byte) {
	// "Partition values into groups of BYTES_PER_CHUNK // size_of(B) objects; the
	// last group can hold fewer, and no values give no group."
	for group := range slices.Chunk(values, int(refBytesPerChunk/refSizeOf(typ))) {
		// "Serialize each group into bytes and right-pad with zeroes to
		// BYTES_PER_CHUNK bytes."
		var b []byte
		for _, value := range group {
			b = append(b, refSerialize(typ, value)...)
		}
		chunks = append(chunks, refPad(b))
	}
	return chunks
}

// refPackBytes is refPack for bytes, which are their own serialization.
func refPackBytes(b []byte) (chunks [][]byte) {
	for group := range slices.Chunk(b, refBytesPerChunk) {
		chunks = append(chunks, refPad(group))
	}
	return chunks
}

// "pack_bits(bits): Given the bits of bitlist or bitvector, get bitfield_bytes by
// packing them in bytes and aligning to the start. The length-delimiting bit for
// bitlists is excluded. Then return pack(bitfield_bytes)."
func refPackBits(bits []bool) [][]byte {
	bitfieldBytes := make([]byte, (len(bits)+7)/8)
	for i, bit := range bits {
		if bit {
			bitfieldBytes[i/8] |= 1 << (i % 8)
		}
	}
	return refPackBytes(bitfieldBytes)
}

// "merkleize(chunks, limit=None): Given ordered BYTES_PER_CHUNK-byte chunks,
// merkleize the chunks, and return the root". A nil limit is None.
func refMerkleize(chunks [][]byte, limit *big.Int) []byte {
	count := big.NewInt(int64(len(chunks)))
	if limit == nil {
		// "if no limit: pad the chunks with zeroed chunks to
		// next_pow_of_two(len(chunks)) (virtually for memory efficiency)."
		limit = count
	}
	// "if limit < len(chunks): do not merkleize, input exceeds limit. Raise an error
	// instead."
	refAssert(limit.Cmp(count) >= 0, "input exceeds limit")

	// "if limit >= len(chunks), pad the chunks with zeroed chunks to
	// next_pow_of_two(limit)", "with 0 mapping to 1"
	depth := 0
	for pow := big.NewInt(1); pow.Cmp(limit) < 0; pow.Lsh(pow, 1) {
		depth++
	}
	return refSubtree(chunks, depth)
}

// refSubtree Merkleizes 1<<depth chunks as a binary tree. The chunks past the end
// of the given ones are zeroed.
func refSubtree(chunks [][]byte, depth int) []byte {
	if depth == 0 {
		// "If 1 chunk: the root is the chunk itself."
		if len(chunks) == 0 {
			return make([]byte, refBytesPerChunk)
		}
		return chunks[0]
	}
	if len(chunks) == 0 {
		// Both halves are padding, and equal.
		child := refSubtree(nil, depth-1)
		return refHash(child, child)
	}
	// "If > 1 chunks: merkleize as binary tree."
	half := len(chunks)
	if depth <= 31 {
		half = min(half, 1<<(depth-1))
	}
	return refHash(refSubtree(chunks[:half], depth-1), refSubtree(chunks[half:], depth-1))
}

// "merkleize_progressive(chunks, num_leaves=1): Given ordered BYTES_PER_CHUNK-byte
// chunks":
func refMerkleizeProgressive(chunks [][]byte, numLeaves int) []byte {
	// "If len(chunks) == 0: the root is a zeroed chunk."
	if len(chunks) == 0 {
		return make([]byte, refBytesPerChunk)
	}
	// "Otherwise: compute the root using hash(a, b)"
	n := min(numLeaves, len(chunks))
	return refHash(
		// "merkleize(chunks[:num_leaves], num_leaves)"
		refMerkleize(chunks[:n], big.NewInt(int64(numLeaves))),
		// "merkleize_progressive(chunks[num_leaves:], num_leaves * 4)"
		refMerkleizeProgressive(chunks[n:], numLeaves*4),
	)
}

// "mix_in_length: Given a Merkle root root and a length length ("uint256"
// little-endian serialization) return hash(root, length)."
func refMixInLength(root []byte, length uint64) []byte {
	return refHash(root, refSerialize(&sszType{Kind: "uint", Bits: 256}, uint256.NewInt(length)))
}

// "mix_in_selector: Given a Merkle root root and a type selector selector ("uint8"
// serialization) return hash(root, selector)."
func refMixInSelector(root []byte, selector uint64) []byte {
	return refHash(root, refSerialize(&sszType{Kind: "uint", Bits: 8}, uint256.NewInt(selector)))
}

// "mix_in_active_fields: Given a Merkle root root and an active_fields configuration
// return hash(root, merkleize(pack_bits(active_fields), limit=1))."
func refMixInActiveFields(root []byte, activeFields []int) []byte {
	bits := make([]bool, len(activeFields))
	for i, active := range activeFields {
		bits[i] = active == 1
	}
	return refHash(root, refMerkleize(refPackBits(bits), big.NewInt(1)))
}

// refElements returns the chunks for the elements of a vector or list, and their
// number: pack(value) for basic objects, and [hash_tree_root(element) for element in
// value] for composite ones.
func refElements(elem *sszType, value any) (chunks [][]byte, length int) {
	if b, ok := value.([]byte); ok {
		return refPackBytes(b), len(b)
	}
	values := value.([]any)
	if refIsBasic(elem) {
		return refPack(elem, values), len(values)
	}
	for _, v := range values {
		chunks = append(chunks, refHashTreeRoot(elem, v))
	}
	return chunks, len(values)
}

func refHashTreeRoot(typ *sszType, value any) []byte {
	switch typ.Kind {
	case "uint", "boolean":
		// "merkleize(pack(value)) if value is a basic object"
		return refMerkleize(refPack(typ, []any{value}), nil)

	case "vector":
		chunks, length := refElements(typ.Elem, value)
		// "Empty vector types (Vector[type, 0], BitVector[0]) are illegal."
		refAssert(typ.Length > 0, "empty vector type")
		refAssert(uint64(length) == typ.Length, "wrong vector length")
		// "merkleize(pack(value)) if value is [...] a vector of basic objects."
		// "merkleize([hash_tree_root(element) for element in value]) if value is a
		// vector of composite objects or a container."
		return refMerkleize(chunks, nil)

	case "list":
		chunks, length := refElements(typ.Elem, value)
		refAssert(uint64(length) <= typ.Limit, "list exceeds limit")
		// "mix_in_length(merkleize(pack(value), limit=chunk_count(type)), len(value))
		// if value is a list of basic objects."
		// "mix_in_length(merkleize([hash_tree_root(element) for element in value],
		// limit=chunk_count(type)), len(value)) if value is a list of composite
		// objects."
		return refMixInLength(refMerkleize(chunks, refChunkCount(typ)), uint64(length))

	case "progressive_list":
		chunks, length := refElements(typ.Elem, value)
		// "mix_in_length(merkleize_progressive(pack(value)), len(value)) if value is a
		// progressive list of basic objects."
		// "mix_in_length(merkleize_progressive([hash_tree_root(element) for element in
		// value]), len(value)) if value is a progressive list of composite objects."
		return refMixInLength(refMerkleizeProgressive(chunks, 1), uint64(length))

	case "bitvector":
		bits := value.([]bool)
		refAssert(typ.Length > 0, "empty bitvector type")
		refAssert(uint64(len(bits)) == typ.Length, "wrong bitvector length")
		// "merkleize(pack_bits(value), limit=chunk_count(type)) if value is a
		// bitvector."
		return refMerkleize(refPackBits(bits), refChunkCount(typ))

	case "bitlist":
		bits := value.([]bool)
		refAssert(uint64(len(bits)) <= typ.Limit, "bitlist exceeds limit")
		// "mix_in_length(merkleize(pack_bits(value), limit=chunk_count(type)),
		// len(value)) if value is a bitlist."
		return refMixInLength(refMerkleize(refPackBits(bits), refChunkCount(typ)), uint64(len(bits)))

	case "progressive_bitlist":
		bits := value.([]bool)
		// "mix_in_length(merkleize_progressive(pack_bits(value)), len(value)) if value
		// is a progressive bitlist."
		return refMixInLength(refMerkleizeProgressive(refPackBits(bits), 1), uint64(len(bits)))

	case "container":
		// "Containers with no fields are illegal."
		refAssert(len(typ.Fields) > 0, "container without fields")
		var fieldRoots [][]byte
		for i, field := range typ.Fields {
			fieldRoots = append(fieldRoots, refHashTreeRoot(field.Type, value.([]any)[i]))
		}
		return refMerkleize(fieldRoots, nil)

	case "progressive_container":
		refCheckActiveFields(typ)
		// "mix_in_active_fields(merkleize_progressive(field_roots),
		// get_active_fields(value)) if value is a progressive container, where
		// field_roots contains hash_tree_root(field) for each active position and a
		// zeroed chunk for each inactive position."
		var (
			fieldRoots [][]byte
			next       int
		)
		for _, active := range typ.ActiveFields {
			if active == 0 {
				fieldRoots = append(fieldRoots, make([]byte, refBytesPerChunk))
				continue
			}
			fieldRoots = append(fieldRoots, refHashTreeRoot(typ.Fields[next].Type, value.([]any)[next]))
			next++
		}
		return refMixInActiveFields(refMerkleizeProgressive(fieldRoots, 1), typ.ActiveFields)

	case "union":
		refCheckUnion(typ)
		union := value.(unionValue)
		option, ok := typ.Options[union.selector]
		refAssert(ok, "invalid selector")
		refAssert((union.value == nil) == (option == nil), "None for another option, or a value for None")
		if union.value == nil {
			// "mix_in_selector(Bytes32(), 0) if value is of union type, and value.value
			// is None", where EIP-8526 has "the zero value of the root type of H".
			return refMixInSelector(make([]byte, refBytesPerChunk), 0)
		}
		// "mix_in_selector(hash_tree_root(value.value), value.selector) if value is of
		// union type, and value.value is not None"
		return refMixInSelector(refHashTreeRoot(option, union.value), union.selector)

	case "compatible_union":
		// "CompatibleUnion({}) without any type options are illegal."
		refAssert(len(typ.Options) > 0, "compatible union without options")
		// "CompatibleUnion({selector: type}) with a selector outside uint8(1) through
		// uint8(127) are illegal."
		for selector := range typ.Options {
			refAssert(selector >= 1 && selector <= 127, "illegal selector")
		}
		union := value.(unionValue)
		option, ok := typ.Options[union.selector]
		refAssert(ok, "invalid selector")
		refAssert(union.value != nil, "compatible union without value")
		// "mix_in_selector(hash_tree_root(value.data), value.selector) if value is of
		// compatible union type."
		return refMixInSelector(refHashTreeRoot(option, union.value), union.selector)
	}
	panic("unknown kind " + typ.Kind)
}

// refCheckUnion raises for the illegal types of simple-serialize.md. "A Union:"
func refCheckUnion(typ *sszType) {
	// "Must have at least 1 type option."
	refAssert(len(typ.Options) >= 1, "union without options")
	// "Should not use selectors above 127 (i.e. highest bit is set), these are
	// reserved for backwards compatible extensions."
	refAssert(len(typ.Options) <= 128, "too many options")
	// "Must have at least 2 type options if the first is None"
	refAssert(len(typ.Options) >= 2 || typ.Options[0] != nil, "union of None")
	for selector, option := range typ.Options {
		refAssert(selector < uint64(len(typ.Options)), "options are not a list")
		// "The None type option in a Union type is only legal as the first option"
		refAssert(option != nil || selector == 0, "None is not the first option")
	}
}

// refCheckActiveFields raises for the illegal types of EIP-7495.
func refCheckActiveFields(typ *sszType) {
	// "ProgressiveContainer with no fields are illegal."
	refAssert(len(typ.Fields) > 0, "progressive container without fields")
	// "ProgressiveContainer with an active_fields configuration of more than
	// 8 * BYTES_PER_CHUNK entries are illegal."
	refAssert(len(typ.ActiveFields) <= 8*refBytesPerChunk, "too many active_fields")
	// "ProgressiveContainer with an active_fields configuration with a different count
	// of 1 than fields are illegal."
	count := 0
	for _, active := range typ.ActiveFields {
		count += active
	}
	refAssert(count == len(typ.Fields), "active_fields do not match the fields")
	// "ProgressiveContainer with an active_fields configuration ending in 0 are
	// illegal."
	refAssert(typ.ActiveFields[len(typ.ActiveFields)-1] == 1, "active_fields end in 0")
}

// generator derives types and values from a string of bytes, which is random in the
// property tests and controlled by the fuzzer in the fuzz tests.
type generator struct {
	data []byte
}

// intn returns a number below n, which is 0 after the end of the data. This bounds
// the size of types and values.
func (g *generator) intn(n int) int {
	var word [2]byte
	g.data = g.data[copy(word[:], g.data):]
	return int(binary.LittleEndian.Uint16(word[:])) % n
}

func (g *generator) bytes(n int) []byte {
	b := make([]byte, n)
	g.data = g.data[copy(b, g.data):]
	return b
}

// rarely returns true in one of 64 cases, for what does not fit a type.
func (g *generator) rarely() bool {
	return g.intn(64) == 63
}

// size returns a number of elements. Most are next to one where the tree changes:
// where a chunk is full, or a binary tree of a progressive tree. Nested lists are
// small.
func (g *generator) size(perChunk, depth int) int {
	chunks := []int{0, 1, 2, 3, 4, 5, 6, 8, 16, 21, 22, 64, 65, 85, 86}
	if depth > 0 {
		chunks = chunks[:4]
	}
	return max(0, chunks[g.intn(len(chunks))]*perChunk+g.intn(5)-2)
}

// newType returns a type at the given depth of another one.
func (g *generator) newType(depth int) *sszType {
	kinds := 16
	if depth == 3 {
		kinds = 8 // those without further types
	}
	switch kind := g.intn(kinds); kind {
	case 0, 1, 2:
		return &sszType{Kind: "uint", Bits: 8 << g.intn(6)}
	case 3:
		return &sszType{Kind: "boolean"}
	case 4:
		return &sszType{Kind: "bitvector", Length: g.newLength(8*refBytesPerChunk, depth)}
	case 5:
		return &sszType{Kind: "bitlist", Limit: g.newLimit(8*refBytesPerChunk, depth)}
	case 6:
		return &sszType{Kind: "progressive_bitlist"}
	case 7:
		return g.newSequence(&sszType{Kind: "uint", Bits: 8}, depth)
	case 8, 9, 10:
		return g.newSequence(g.newType(depth+1), depth)
	case 11:
		return &sszType{Kind: "container", Fields: g.newFields(g.intn(18), depth)}
	case 12, 13:
		return g.newProgressiveContainer(depth)
	case 14:
		return g.newUnion(depth)
	default:
		return g.newCompatibleUnion(depth)
	}
}

func (g *generator) newLength(perChunk, depth int) uint64 {
	if g.rarely() {
		return 0
	}
	return uint64(max(1, g.size(perChunk, depth)))
}

func (g *generator) newLimit(perChunk, depth int) uint64 {
	switch g.intn(6) {
	case 0:
		return 1<<g.intn(64) - 1
	case 1:
		return 1 << g.intn(64)
	case 2:
		return 1<<g.intn(64) + 1
	case 3:
		return ^uint64(0) - uint64(g.intn(3))
	}
	return uint64(g.size(perChunk, depth))
}

func perChunk(elem *sszType) int {
	if refIsBasic(elem) {
		return refBytesPerChunk / int(refSizeOf(elem))
	}
	return 1
}

func (g *generator) newSequence(elem *sszType, depth int) *sszType {
	switch g.intn(3) {
	case 0:
		return &sszType{Kind: "vector", Elem: elem, Length: g.newLength(perChunk(elem), depth)}
	case 1:
		return &sszType{Kind: "list", Elem: elem, Limit: g.newLimit(perChunk(elem), depth)}
	}
	return &sszType{Kind: "progressive_list", Elem: elem}
}

func (g *generator) newFields(count, depth int) (fields []sszField) {
	for i := range count {
		fields = append(fields, sszField{fmt.Sprintf("field_%d", i), g.newType(depth + 1)})
	}
	return fields
}

func (g *generator) newProgressiveContainer(depth int) *sszType {
	active := make([]int, g.intn(24))
	if g.rarely() {
		active = make([]int, 318+g.intn(3)) // up to one entry too many
	}
	for i := range active[:min(len(active), 24)] {
		active[i] = min(1, g.intn(4))
	}
	if !g.rarely() {
		active = append(active, 1)
	}
	count := 0
	for _, bit := range active {
		count += bit
	}
	if g.rarely() {
		count = max(0, count+g.intn(2)*2-1)
	}
	return &sszType{Kind: "progressive_container", ActiveFields: active, Fields: g.newFields(count, depth)}
}

func (g *generator) newUnion(depth int) *sszType {
	typ := &sszType{Kind: "union", Options: make(sszOptions)}
	for i := range 1 + g.intn(4) {
		typ.Options[uint64(i)] = g.newType(depth + 1)
	}
	if g.rarely() {
		for i := range uint64(126 + g.intn(5)) { // up to two options too many
			typ.Options[i] = typ.Options[i%4%uint64(len(typ.Options))]
		}
	}
	if g.intn(2) == 1 {
		typ.Options[0] = nil // illegal if it is the only option
	}
	return typ
}

func (g *generator) newCompatibleUnion(depth int) *sszType {
	typ := &sszType{Kind: "compatible_union", Options: make(sszOptions)}
	for range 1 + g.intn(3) {
		selector := uint64(1 + g.intn(127))
		if g.rarely() {
			selector = 128 * uint64(g.intn(3)) // 0, 128, 256
		}
		typ.Options[selector] = g.newType(depth + 1)
	}
	return typ
}

// newValue returns a value of the type, which does not fit it now and then.
func (g *generator) newValue(typ *sszType, depth int) any {
	switch typ.Kind {
	case "uint":
		if g.rarely() {
			return new(uint256.Int).Lsh(uint256.NewInt(1), uint(typ.Bits)) // 0 as a uint256
		}
		return new(uint256.Int).SetBytes(g.bytes(typ.Bits / 8))

	case "boolean":
		return g.intn(2) == 1

	case "vector", "list", "progressive_list":
		count := g.newCount(typ, perChunk(typ.Elem), depth)
		if typ.isBytes() {
			return g.bytes(count)
		}
		values := make([]any, count)
		for i := range values {
			values[i] = g.newValue(typ.Elem, depth+1)
		}
		return values

	case "bitvector", "bitlist", "progressive_bitlist":
		bits := make([]bool, g.newCount(typ, 8*refBytesPerChunk, depth))
		packed := g.bytes((len(bits) + 7) / 8)
		for i := range bits {
			bits[i] = packed[i/8]>>(i%8)&1 == 1
		}
		return bits

	case "container", "progressive_container":
		values := make([]any, len(typ.Fields))
		for i, field := range typ.Fields {
			values[i] = g.newValue(field.Type, depth+1)
		}
		return values
	}
	// The iteration order of the options is random, so sort them.
	var selectors []uint64
	for selector := range typ.Options {
		selectors = append(selectors, selector)
	}
	slices.Sort(selectors)
	selector := selectors[g.intn(len(selectors))]
	if typ.Options[selector] == nil {
		return unionValue{selector, nil}
	}
	value := unionValue{selector, g.newValue(typ.Options[selector], depth+1)}
	if g.rarely() {
		wrong := selector + 1<<g.intn(10)
		if _, ok := typ.Options[wrong]; !ok {
			value.selector = wrong
		}
	}
	return value
}

// newCount returns the number of elements or bits of a value of the type.
func (g *generator) newCount(typ *sszType, perChunk, depth int) int {
	count := g.size(perChunk, depth)
	switch typ.Kind {
	case "vector", "bitvector":
		count = int(typ.Length)
		if g.rarely() {
			count += g.intn(2)*2 - 1
		}
	case "list", "bitlist":
		if g.rarely() && typ.Limit < 10000 {
			return int(typ.Limit) + 1
		}
		count = int(min(uint64(count), typ.Limit))
	}
	return max(0, count)
}

// checkReference compares the package with the naive implementation. Both have to
// return the same root, or both an error.
func checkReference(t *testing.T, typ *sszType, value any) (fits bool) {
	t.Helper()
	want, refErr := refRoot(typ, value)
	got, err := typ.value(value).Root()
	if (err != nil) != (refErr != nil) {
		t.Fatalf("error is %v, want %v\n%s", err, refErr, describe(typ))
	}
	if err != nil {
		if got != (ssz2.Root{}) {
			t.Fatalf("root %x with error %v", got, err)
		}
		return false
	}
	if !bytes.Equal(got[:], want) {
		t.Fatalf("root is %x, want %x\n%s", got, want, describe(typ))
	}
	return true
}

func describe(typ *sszType) string {
	switch {
	case typ == nil:
		return "None"
	case typ.Kind == "uint":
		return fmt.Sprintf("uint%d", typ.Bits)
	case typ.Elem != nil:
		return fmt.Sprintf("%s[%s, length=%d, limit=%d]", typ.Kind, describe(typ.Elem), typ.Length, typ.Limit)
	case typ.Options != nil:
		var options []string
		for selector, option := range typ.Options {
			options = append(options, fmt.Sprintf("%d: %s", selector, describe(option)))
		}
		return typ.Kind + "{" + strings.Join(options, ", ") + "}"
	case typ.Fields != nil:
		var fields []string
		for _, field := range typ.Fields {
			fields = append(fields, describe(field.Type))
		}
		return fmt.Sprintf("%s%v{%s}", typ.Kind, typ.ActiveFields, strings.Join(fields, ", "))
	}
	return fmt.Sprintf("%s[length=%d, limit=%d]", typ.Kind, typ.Length, typ.Limit)
}

// TestReference compares the package with the naive implementation on random types
// and values.
func TestReference(t *testing.T) {
	var (
		src          = rand.NewChaCha8([32]byte{1})
		rng          = rand.New(src)
		kinds        = make(map[string]int)
		fit, misfits int
	)
	rounds := 5000
	if testing.Short() {
		rounds = 1000
	}
	for range rounds {
		data := make([]byte, rng.IntN(4096))
		src.Read(data)
		g := generator{data}
		typ := g.newType(0)
		if checkReference(t, typ, g.newValue(typ, 0)) {
			fit++
			kinds[typ.Kind]++
		} else {
			misfits++
		}
	}
	// Make sure that the generator covers what it should.
	if len(kinds) != 12 {
		t.Errorf("only values of %d kinds: %v", len(kinds), kinds)
	}
	if misfits < rounds/100 || fit < rounds/2 {
		t.Errorf("%d values fit their type, %d do not", fit, misfits)
	}
	t.Logf("%d values fit their type, %d do not, kinds %v", fit, misfits, kinds)
}

// TestEveryLength compares lists and vectors of one element per chunk, for every
// number of chunks up to past the fourth binary tree of a progressive tree and for
// those around the ends of the fifth and the sixth one. The limits are the length, one
// more, and far more.
func TestEveryLength(t *testing.T) {
	var (
		elem   = &sszType{Kind: "uint", Bits: 256}
		values []any
	)
	for n := range 1370 {
		if n <= 90 || 336 <= n && n <= 346 || n >= 1360 {
			checkReference(t, &sszType{Kind: "progressive_list", Elem: elem}, values)
			for _, limit := range []uint64{uint64(n), uint64(n) + 1, 1 << 40, math.MaxUint64} {
				checkReference(t, &sszType{Kind: "list", Elem: elem, Limit: limit}, values)
			}
			checkReference(t, &sszType{Kind: "vector", Elem: elem, Length: uint64(n)}, values)
		}
		values = append(values, uint256.NewInt(uint64(n)))
	}
}

// TestEveryElementType compares lists and vectors of every element type that is packed,
// and of one that is not. The lengths are the first ones and those next to a full chunk,
// for every number of chunks up to past the third binary tree of a progressive tree and
// for those around the end of the fourth one.
func TestEveryElementType(t *testing.T) {
	src := rand.NewChaCha8([32]byte{2})
	elems := []*sszType{
		{Kind: "boolean"},
		{Kind: "uint", Bits: 8},
		{Kind: "uint", Bits: 16},
		{Kind: "uint", Bits: 32},
		{Kind: "uint", Bits: 64},
		{Kind: "uint", Bits: 128},
		{Kind: "uint", Bits: 256},
		{Kind: "vector", Elem: &sszType{Kind: "uint", Bits: 8}, Length: 32},
	}
	for _, elem := range elems {
		for size := 0; size <= 87*perChunk(elem); size++ {
			if n := size % perChunk(elem); size > 50 && n > 1 && n < perChunk(elem)-1 {
				continue
			}
			if n := size / perChunk(elem); n > 23 && n < 84 {
				continue
			}
			data := make([]byte, 40*size)
			src.Read(data)
			var (
				g      = generator{data}
				vector = &sszType{Kind: "vector", Elem: elem, Length: uint64(size)}
				value  = g.newValue(vector, 0)
			)
			checkReference(t, vector, value)
			checkReference(t, &sszType{Kind: "progressive_list", Elem: elem}, value)
			for _, limit := range []uint64{uint64(size), uint64(size) + 1, 1 << 40, ^uint64(0)} {
				checkReference(t, &sszType{Kind: "list", Elem: elem, Limit: limit}, value)
			}
		}
	}
}

// FuzzReference compares the package with the naive implementation on types and
// values that the fuzzer controls.
func FuzzReference(f *testing.F) {
	src := rand.NewChaCha8([32]byte{4})
	for i := range 64 {
		data := make([]byte, 16*i)
		src.Read(data)
		if i%4 != 0 {
			binary.LittleEndian.PutUint16(data, uint16(i)) // the kind of the type
		}
		f.Add(data)
	}
	f.Add([]byte(",00000\xff0\xff01")) // a field, but no active_fields
	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) > 1<<14 {
			t.Skip("too slow")
		}
		g := generator{data}
		typ := g.newType(0)
		checkReference(t, typ, g.newValue(typ, 0))
	})
}

// FuzzBytes compares the types of bytes. The data repeats, so that the fuzzer can
// reach trees that are larger than its input.
func FuzzBytes(f *testing.F) {
	for _, chunks := range []int{0, 1, 5, 21, 85, 341} {
		for _, extra := range []int{-1, 0, 1} {
			size := max(0, chunks*refBytesPerChunk+extra)
			f.Add(seq(size), uint8(0), uint64(size))
			f.Add(seq(size/7), uint8(7), uint64(1)<<(chunks%64))
			f.Add(make([]byte, size), uint8(0), uint64(size))
		}
	}
	f.Add([]byte{}, uint8(0), uint64(0))
	f.Add([]byte{1}, uint8(0), ^uint64(0))
	f.Fuzz(func(t *testing.T, data []byte, repeat uint8, limit uint64) {
		if len(data) > 1<<14 {
			t.Skip("too slow")
		}
		data = bytes.Repeat(data, 1+int(repeat)%8)
		elem := &sszType{Kind: "uint", Bits: 8}
		checkReference(t, &sszType{Kind: "progressive_list", Elem: elem}, data)
		checkReference(t, &sszType{Kind: "vector", Elem: elem, Length: uint64(len(data))}, data)
		checkReference(t, &sszType{Kind: "list", Elem: elem, Limit: uint64(len(data))}, data)
		checkReference(t, &sszType{Kind: "list", Elem: elem, Limit: limit}, data)
	})
}

// FuzzBits compares the bitfields, for bits that need not be packed correctly.
func FuzzBits(f *testing.F) {
	for _, length := range []uint64{0, 1, 7, 8, 9, 319, 320, 321, 1600, 1601, 6721} {
		f.Add(seq(int(length+7)/8), length, length)
		f.Add(packBits(length), length, uint64(1)<<(length%64))
	}
	f.Add([]byte{0xff}, uint64(7), uint64(7))
	f.Add([]byte{0x01, 0x00}, uint64(1), uint64(1))
	f.Add([]byte{}, ^uint64(0), ^uint64(0))
	f.Fuzz(func(t *testing.T, packed []byte, length, limit uint64) {
		// The value is valid if it is the packed form of its first bits.
		bits := make([]bool, min(length, uint64(8*len(packed))))
		var set []int
		for i := range bits {
			if bits[i] = packed[i/8]>>(i%8)&1 == 1; bits[i] {
				set = append(set, i)
			}
		}
		valid := uint64(len(bits)) == length && bytes.Equal(packBits(length, set...), packed)

		check := func(typ *sszType, value ssz2.Value) {
			t.Helper()
			want, refErr := refRoot(typ, bits)
			got, err := value.Root()
			if !valid || refErr != nil {
				if err == nil {
					t.Fatalf("%s: no error, want one", describe(typ))
				}
				return
			}
			if err != nil || !bytes.Equal(got[:], want) {
				t.Fatalf("%s: root is %x, %v, want %x", describe(typ), got, err, want)
			}
		}
		check(&sszType{Kind: "progressive_bitlist"}, ssz2.ProgressiveBitlist(length, packed))
		check(&sszType{Kind: "bitvector", Length: length}, ssz2.Bitvector(length, packed))
		check(&sszType{Kind: "bitlist", Limit: length}, ssz2.Bitlist(length, length, packed))
		check(&sszType{Kind: "bitlist", Limit: limit}, ssz2.Bitlist(limit, length, packed))
	})
}
