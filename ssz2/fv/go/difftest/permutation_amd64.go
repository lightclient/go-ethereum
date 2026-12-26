//go:build amd64 && !purego && gc

package main

import (
	"fmt"
	"math/rand/v2"
	"strconv"
	"strings"

	ssz2 "github.com/ethereum/go-ethereum/ssz2"
)

func emitPermutations() {
	rng := rand.New(rand.NewPCG(1600, 24))
	for test := range 24 {
		var state [25][4]uint64
		input := make([]uint64, 0, 100)
		for i := range state {
			for j := range state[i] {
				if test > 0 {
					state[i][j] = rng.Uint64()
				}
				input = append(input, state[i][j])
			}
		}
		emit("keccak_f1600x4", fmt.Sprintf("keccakF1600x4/%d", test), map[string]any{"lanes": input}, func() any {
			out := state
			ssz2.DiffKeccakF1600x4(&out)
			lanes := make([]string, 0, 100)
			for i := range out {
				for j := range out[i] {
					lanes = append(lanes, strconv.FormatUint(out[i][j], 10))
				}
			}
			return strings.Join(lanes, ",")
		})
	}
}
