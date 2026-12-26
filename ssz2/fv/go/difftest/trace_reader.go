package main

import (
	"fmt"
	"math/bits"
	"math/rand/v2"

	ssz2 "github.com/ethereum/go-ethereum/ssz2"
)

func readerOperation(variant, op, id string, parts [][]byte, n uint64, depth int, enabled bool) {
	args := map[string]any{"parts": hexParts(parts), "index": 0, "offset": 0, "n": n, "depth": depth,
		"avx2": enabled, "variant": variant}
	emit(op, id, args, func() any {
		r := ssz2.DiffNewReader(parts, 0, 0)
		restore := ssz2.DiffUseAVX2(enabled)
		defer restore()
		var root ssz2.Root
		switch op {
		case "reader_block_root":
			root = r.BlockRoot(int(n), depth)
		case "reader_binary_root":
			root = r.BinaryRoot(n, depth)
		case "reader_progressive_root":
			root = r.ProgressiveRoot(n, depth)
		}
		return r.State(root)
	})
}

func generateReaders(variant string) {
	rng := rand.New(rand.NewPCG(7916, 40))
	lengths := []int{0, 1, 39, 40, 41, 79, 80, 81, 135, 136, 137, 500}
	for i, length := range lengths {
		parts, chunk := randomParts(rng, length), randomRoot(rng)
		args := map[string]any{"parts": hexParts(parts), "index": 0, "offset": 0,
			"chunk": ssz2.DiffHex(chunk)}
		emit("reader_next", fmt.Sprintf("reader.next/split%d", i), args, func() any {
			r := ssz2.DiffNewReader(parts, 0, 0)
			return r.State(r.Next(chunk))
		})
	}
	invalid := [][]byte{{1, 2, 3}}
	emit("reader_next", "reader.next/offset-past-end", map[string]any{"parts": hexParts(invalid),
		"index": 0, "offset": 4, "chunk": ssz2.DiffHex(ssz2.Root{})}, func() any {
		r := ssz2.DiffNewReader(invalid, 0, 4)
		return r.State(r.Next(ssz2.Root{}))
	})

	modes := []bool{false}
	if variant == "avx2" {
		modes = []bool{false, true}
	}
	for _, enabled := range modes {
		for _, n := range []int{0, 1, 2, 3, 31, 32, 33, 63, 64, 65} {
			for _, depth := range []int{0, 1, 5, 6} {
				parts := randomParts(rng, n*40)
				readerOperation(variant, "reader_block_root", fmt.Sprintf("%s/blockRoot/avx2%t/n%d/d%d", variant, enabled, n, depth),
					parts, uint64(n), depth, enabled)
			}
		}
		for _, n := range []uint64{0, 1, 2, 63, 64, 65, 127, 128, 129, 340, 341, 342} {
			depth := 0
			if n > 0 {
				depth = bits.Len64(n - 1)
			}
			length := int(n) * 40
			if n > 0 {
				length -= 7
			}
			parts := randomParts(rng, length)
			readerOperation(variant, "reader_binary_root", fmt.Sprintf("%s/binaryRoot/avx2%t/n%d", variant, enabled, n),
				parts, n, depth, enabled)
		}
		for _, n := range []uint64{0, 1, 2, 4, 5, 20, 21, 22, 84, 85, 86, 340, 341, 342} {
			length := int(n) * 40
			if n > 0 {
				length -= 11
			}
			parts := randomParts(rng, length)
			readerOperation(variant, "reader_progressive_root", fmt.Sprintf("%s/progressiveRoot/avx2%t/n%d", variant, enabled, n),
				parts, n, 0, enabled)
		}
	}
}
