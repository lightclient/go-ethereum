package main

import (
	"fmt"
	"math/rand/v2"
	"strings"

	ssz2 "github.com/ethereum/go-ethereum/ssz2"
)

func generateBasics(rng *rand.Rand) {
	xs := []uint64{0, 1, 0xff, 0x100, 0xffff, 0x10000, 0xffffffff, 0x100000000, ^uint64(0)}
	for kind := range uint8(10) {
		for i, x := range xs {
			emit("basic", fmt.Sprintf("basic/kind%d/%d", kind, i), map[string]any{"kind": kind, "x": x}, func() any {
				return ssz2.DiffValue(ssz2.DiffBasic(kind, x))
			})
		}
		for i := range 5 {
			x := rng.Uint64()
			emit("basic", fmt.Sprintf("basic/kind%d/random%d", kind, i), map[string]any{"kind": kind, "x": x}, func() any {
				return ssz2.DiffValue(ssz2.DiffBasic(kind, x))
			})
		}
	}
}

func generateUints(rng *rand.Rand) {
	for i := range 40 {
		var words [4]uint64
		for j := range words {
			words[j] = rng.Uint64()
		}
		if i == 0 {
			words = [4]uint64{}
		}
		if i == 1 {
			words[2], words[3] = 0, 0
		}
		isNil := i == 2
		for _, width := range []int{128, 256} {
			args := map[string]any{"words": words[:], "nil": isNil}
			emit(fmt.Sprintf("uint%d", width), fmt.Sprintf("Uint%d/%d", width, i), args, func() any {
				if width == 128 {
					return ssz2.DiffValue(ssz2.DiffUint128(words, isNil))
				}
				return ssz2.DiffValue(ssz2.DiffUint256(words, isNil))
			})
		}
	}
}

func generateLengthsAndBits(rng *rand.Rand) {
	limits := []uint64{0, 1, 2, 8, 40, 320, ^uint64(0)}
	lengthSets := [][]int{{}, {0}, {1}, {0, 0, 0}, {1, 2, 3}, {39, 1}, {40, 1}, {7, 8, 9}}
	for i, limit := range limits {
		for j, lengths := range lengthSets {
			emit("total_len", fmt.Sprintf("totalLen/%d/%d", i, j), map[string]any{"limit": limit, "lengths": lengths}, func() any {
				n, err := ssz2.DiffTotalLen(limit, lengths)
				return fmt.Sprintf("%d:%s", n, ssz2.DiffError(err))
			})
		}
	}
	for i := range 80 {
		limit := rng.Uint64()
		lengths := make([]int, rng.IntN(8))
		for j := range lengths {
			lengths[j] = rng.IntN(100)
		}
		emit("total_len", fmt.Sprintf("totalLen/random%d", i), map[string]any{"limit": limit, "lengths": lengths}, func() any {
			n, err := ssz2.DiffTotalLen(limit, lengths)
			return fmt.Sprintf("%d:%s", n, ssz2.DiffError(err))
		})
	}
	for length := range uint64(71) {
		expected := int((length + 7) / 8)
		for _, size := range []int{expected - 1, expected, expected + 1} {
			if size < 0 {
				continue
			}
			bits := randomBytes(rng, size)
			if length%8 != 0 && size == expected && size > 0 {
				bits[size-1] &= byte(1<<(length%8)) - 1
			}
			emit("check_bits", fmt.Sprintf("checkBits/len%d/bytes%d", length, size), map[string]any{
				"length": length, "bits": fmt.Sprintf("%x", bits)}, func() any {
				return ssz2.DiffError(ssz2.DiffCheckBits(length, bits))
			})
		}
	}
	for _, length := range []uint64{1, 7, 9, 319, 321} {
		bits := make([]byte, (length+7)/8)
		bits[len(bits)-1] = 0xff
		emit("check_bits", fmt.Sprintf("checkBits/len%d/high-bits", length), map[string]any{
			"length": length, "bits": fmt.Sprintf("%x", bits)}, func() any {
			return ssz2.DiffError(ssz2.DiffCheckBits(length, bits))
		})
	}
}

func emitByteValue(op, id string, length, limit uint64, parts [][]byte, enabled bool) {
	args := map[string]any{"length": length, "limit": limit, "parts": hexParts(parts), "avx2": enabled}
	if op == "bitvector" || op == "bitlist" || op == "progressive_bitlist" || op == "byte_vector" {
		args["bits"] = args["parts"].([]string)[0]
	}
	emit(op, id, args, func() any {
		restore := ssz2.DiffUseAVX2(enabled)
		defer restore()
		var value ssz2.Value
		switch op {
		case "byte_vector":
			value = ssz2.ByteVector(length, parts[0])
		case "byte_list":
			value = ssz2.ByteList(limit, parts...)
		case "progressive_byte_list":
			value = ssz2.ProgressiveByteList(parts...)
		case "bitvector":
			value = ssz2.Bitvector(length, parts[0])
		case "bitlist":
			value = ssz2.Bitlist(limit, length, parts[0])
		case "progressive_bitlist":
			value = ssz2.ProgressiveBitlist(length, parts[0])
		}
		return ssz2.DiffValue(value)
	})
}

func generateByteValues(rng *rand.Rand) {
	for _, enabled := range []bool{false, true} {
		emitByteValue("byte_vector", fmt.Sprintf("ByteVector/avx2%t/wrong-length", enabled), 41, 41,
			[][]byte{make([]byte, 40)}, enabled)
		emitByteValue("byte_list", fmt.Sprintf("ByteList/avx2%t/over-limit", enabled), 41, 40,
			[][]byte{make([]byte, 41)}, enabled)
		shortBits := make([]byte, 6)
		shortBits[5] = 0xff
		emitByteValue("bitvector", fmt.Sprintf("Bitvector/avx2%t/high-bits", enabled), 41, 41,
			[][]byte{shortBits}, enabled)
		emitByteValue("bitlist", fmt.Sprintf("Bitlist/avx2%t/limit-before-bits", enabled), 41, 40,
			[][]byte{shortBits}, enabled)
		for _, length := range []uint64{0, 1, 39, 40, 41, 79, 80, 81, 320, 321} {
			data := randomBytes(rng, int(length))
			parts := [][]byte{data}
			emitByteValue("byte_vector", fmt.Sprintf("ByteVector/avx2%t/len%d", enabled, length), length, length, parts, enabled)
			emitByteValue("byte_list", fmt.Sprintf("ByteList/avx2%t/len%d", enabled, length), length, length, randomParts(rng, int(length)), enabled)
			emitByteValue("progressive_byte_list", fmt.Sprintf("ProgressiveByteList/avx2%t/len%d", enabled, length), length, 0,
				randomParts(rng, int(length)), enabled)

			bitLength := length
			byteLength := int((bitLength + 7) / 8)
			bits := randomBytes(rng, byteLength)
			if bitLength%8 != 0 && byteLength > 0 {
				bits[byteLength-1] &= byte(1<<(bitLength%8)) - 1
			}
			emitByteValue("bitvector", fmt.Sprintf("Bitvector/avx2%t/len%d", enabled, bitLength), bitLength, bitLength,
				[][]byte{bits}, enabled)
			emitByteValue("bitlist", fmt.Sprintf("Bitlist/avx2%t/len%d", enabled, bitLength), bitLength, bitLength,
				[][]byte{bits}, enabled)
			emitByteValue("progressive_bitlist", fmt.Sprintf("ProgressiveBitlist/avx2%t/len%d", enabled, bitLength), bitLength, 0,
				[][]byte{bits}, enabled)
		}
	}
}

func generateContainers(rng *rand.Rand) {
	sets := [][]ssz2.Value{{}, {ssz2.Uint64(1)}, {ssz2.Uint8(1), ssz2.Uint16(2), ssz2.Uint32(3)},
		{ssz2.Uint8(256)}, {ssz2.Uint8(1), ssz2.Uint8(256), ssz2.Uint16(65536)},
		{makeValue(0, ssz2.Root{}, "nil"), ssz2.Uint8(256)}}
	for range 20 {
		sets = append(sets, []ssz2.Value{ssz2.FromRoot(randomRoot(rng)), ssz2.FromRoot(randomRoot(rng)), ssz2.FromRoot(randomRoot(rng))})
	}
	for i, values := range sets {
		emit("container", fmt.Sprintf("Container/%d", i), map[string]any{"values": valueStrings(values)}, func() any {
			return ssz2.DiffValue(ssz2.Container(values...))
		})
	}

	activeFields := []string{"", "0", "1", "00", "01", "10", "11", "101", "1111111", "1021", "2", "1010",
		strings.Repeat("0", 319) + "1", strings.Repeat("1", 320), strings.Repeat("1", 321), "1\x001"}
	for i, active := range activeFields {
		emit("new_progressive", fmt.Sprintf("NewProgressiveContainer/%d", i), map[string]any{"active": fmt.Sprintf("%x", active)}, func() any {
			return ssz2.DiffProgressive(ssz2.NewProgressiveContainer(active))
		})
	}
	for _, active := range []string{"1", "101", "01101", strings.Repeat("01", 30) + "1"} {
		c := ssz2.NewProgressiveContainer(active)
		fieldCount := strings.Count(active, "1")
		fields := make([]ssz2.Value, fieldCount)
		for i := range fields {
			fields[i] = ssz2.FromRoot(randomRoot(rng))
		}
		for _, count := range []int{fieldCount - 1, fieldCount, fieldCount + 1} {
			if count < 0 {
				continue
			}
			input := fields[:min(count, len(fields))]
			if count > len(fields) {
				input = append(input, ssz2.Uint64(9))
			}
			emit("progressive_value", fmt.Sprintf("ProgressiveContainer.Value/%s/fields%d", active, count), map[string]any{
				"active": fmt.Sprintf("%x", active), "zero": false, "values": valueStrings(input)}, func() any {
				return ssz2.DiffValue(c.Value(input...))
			})
		}
	}
	errorFields := []ssz2.Value{ssz2.Uint8(256)}
	emit("progressive_value", "ProgressiveContainer.Value/error-before-length", map[string]any{
		"active": fmt.Sprintf("%x", "101"), "zero": false, "values": valueStrings(errorFields)}, func() any {
		return ssz2.DiffValue(ssz2.NewProgressiveContainer("101").Value(errorFields...))
	})
	emit("progressive_value", "ProgressiveContainer.Value/zero", map[string]any{"active": "", "zero": true, "values": []string{}}, func() any {
		return ssz2.DiffValue((ssz2.ProgressiveContainer{}).Value())
	})
}

func selectorArgs(selectors []uint8) []int {
	out := make([]int, len(selectors))
	for i, selector := range selectors {
		out[i] = int(selector)
	}
	return out
}

func unionDescriptor(regular bool, options int, hasNone bool, selectors []uint8) map[string]any {
	if regular {
		return map[string]any{"kind": "regular", "options": options, "has_none": hasNone}
	}
	if options == -1 {
		return map[string]any{"kind": "zero"}
	}
	return map[string]any{"kind": "compatible", "selectors": selectorArgs(selectors)}
}

func makeUnion(desc map[string]any) ssz2.Union {
	switch desc["kind"] {
	case "regular":
		return ssz2.NewUnion(desc["options"].(int), desc["has_none"].(bool))
	case "compatible":
		numbers := desc["selectors"].([]int)
		selectors := make([]uint8, len(numbers))
		for i, selector := range numbers {
			selectors[i] = uint8(selector)
		}
		return ssz2.NewCompatibleUnion(selectors...)
	default:
		return ssz2.Union{}
	}
}

func generateUnions(rng *rand.Rand) {
	for _, options := range []int{-3, 0, 1, 2, 63, 64, 65, 127, 128, 129} {
		for _, hasNone := range []bool{false, true} {
			emit("new_union", fmt.Sprintf("NewUnion/options%d/none%t", options, hasNone), map[string]any{
				"options": options, "has_none": hasNone}, func() any {
				return ssz2.DiffUnion(ssz2.NewUnion(options, hasNone))
			})
		}
	}
	selectorSets := [][]uint8{{}, {0}, {1}, {1, 2, 127}, {128}, {3, 3}, {64, 65}, {127}}
	for i, selectors := range selectorSets {
		emit("new_compatible", fmt.Sprintf("NewCompatibleUnion/%d", i), map[string]any{"selectors": selectorArgs(selectors)}, func() any {
			return ssz2.DiffUnion(ssz2.NewCompatibleUnion(selectors...))
		})
	}

	descriptors := []map[string]any{
		unionDescriptor(true, 2, true, nil), unionDescriptor(true, 128, false, nil),
		unionDescriptor(false, 0, false, []uint8{1, 63, 64, 127}), unionDescriptor(false, -1, false, nil),
	}
	for i, descriptor := range descriptors {
		for _, selector := range []uint64{0, 1, 63, 64, 127, 128, ^uint64(0)} {
			args := map[string]any{"selector": selector}
			for key, value := range descriptor {
				args[key] = value
			}
			emit("union_has", fmt.Sprintf("Union.has/%d/%d", i, selector), args, func() any {
				u := makeUnion(descriptor)
				return ssz2.DiffUnionHas(&u, selector)
			})
		}
		value := ssz2.FromRoot(randomRoot(rng))
		for _, selector := range []uint64{0, 1, 63, 64, 127, 128} {
			args := map[string]any{"selector": selector, "value": ssz2.DiffValue(value)}
			for key, entry := range descriptor {
				args[key] = entry
			}
			emit("union_value", fmt.Sprintf("Union.Value/%d/%d", i, selector), args, func() any {
				return ssz2.DiffValue(makeUnion(descriptor).Value(selector, value))
			})
		}
		emit("union_none", fmt.Sprintf("Union.None/%d", i), descriptor, func() any {
			return ssz2.DiffValue(makeUnion(descriptor).None())
		})
		bad := ssz2.Uint8(256)
		args := map[string]any{"selector": ^uint64(0), "value": ssz2.DiffValue(bad)}
		for key, entry := range descriptor {
			args[key] = entry
		}
		emit("union_value", fmt.Sprintf("Union.Value/%d/error-first", i), args, func() any {
			return ssz2.DiffValue(makeUnion(descriptor).Value(^uint64(0), bad))
		})
	}
}

func emitSequence(id, mode string, kind uint8, max uint64, values []ssz2.Value) {
	emit("sequence_run", id, map[string]any{"mode": mode, "kind": kind, "max": max, "values": valueStrings(values)}, func() any {
		s := ssz2.DiffNewSequence(mode, kind, max)
		out := make([]string, 0, len(values)+1)
		for _, value := range values {
			s.Append(value)
			out = append(out, s.State())
		}
		return append(out, "value="+ssz2.DiffValue(s.Value()))
	})
}

func generateSequences(rng *rand.Rand) {
	for kind := range uint8(10) {
		for _, mode := range []string{"vector", "list", "progressive"} {
			emitSequence(fmt.Sprintf("sequence/%s/kind%d/empty", mode, kind), mode, kind, 0, nil)
			value := makeValue(kind, randomRoot(rng), "nil")
			emitSequence(fmt.Sprintf("sequence/%s/kind%d/one", mode, kind), mode, kind, 1, []ssz2.Value{value})
		}
	}
	for kind := uint8(1); kind <= 8; kind++ {
		for _, mode := range []string{"vector", "list", "progressive"} {
			values := make([]ssz2.Value, 45)
			for i := range values {
				values[i] = makeValue(kind, randomRoot(rng), "nil")
			}
			emitSequence(fmt.Sprintf("sequence/%s/kind%d/packing", mode, kind), mode, kind, 45, values)
		}
	}
	for _, mode := range []string{"vector", "list"} {
		valid := ssz2.Uint8(1)
		wrong := ssz2.Uint16(2)
		rangeError := ssz2.Uint8(256)
		zero := makeValue(0, ssz2.Root{}, "nil")
		emitSequence("sequence/"+mode+"/limit", mode, 2, 1, []ssz2.Value{valid, valid, valid})
		emitSequence("sequence/"+mode+"/type-before-limit", mode, 2, 1, []ssz2.Value{valid, wrong, valid})
		emitSequence("sequence/"+mode+"/error-first", mode, 2, 1, []ssz2.Value{valid, rangeError, wrong})
		emitSequence("sequence/"+mode+"/zero-value", mode, 2, 1, []ssz2.Value{zero, valid})
	}
}

func generateSigning(rng *rand.Rand) {
	values := []ssz2.Value{ssz2.FromRoot(randomRoot(rng)), ssz2.Uint64(7), ssz2.Uint8(256), makeValue(0, ssz2.Root{}, "nil")}
	for i, value := range values {
		domain := ssz2.DiffDomain(ssz2.DiffHex(randomRoot(rng)))
		emit("signing_hash", fmt.Sprintf("SigningHash/%d", i), map[string]any{"value": ssz2.DiffValue(value),
			"domain": ssz2.DiffHex(ssz2.Root(domain))}, func() any {
			root, err := ssz2.SigningHash(value, domain)
			return ssz2.DiffRootError(root, err)
		})
		var domainType ssz2.DomainType
		copy(domainType[:], randomBytes(rng, 4))
		emit("sig_hash", fmt.Sprintf("SigHash/%d", i), map[string]any{"value": ssz2.DiffValue(value),
			"domain_type": fmt.Sprintf("%x", domainType[:])}, func() any {
			root, err := ssz2.SigHash(value, domainType)
			return ssz2.DiffRootError(root, err)
		})
	}
}

func generateValues() {
	rng := rand.New(rand.NewPCG(6493, 8016))
	generateBasics(rng)
	generateUints(rng)
	generateLengthsAndBits(rng)
	generateByteValues(rng)
	generateContainers(rng)
	generateUnions(rng)
	generateSequences(rng)
	generateSigning(rng)
}
