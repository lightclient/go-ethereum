package main

import (
	"fmt"
	"math/rand/v2"
	"strconv"

	ssz2 "github.com/ethereum/go-ethereum/ssz2"
)

func generateHash(variant string) {
	rng := rand.New(rand.NewPCG(8526, 320))
	for i := range 68 {
		left, right := randomRoot(rng), randomRoot(rng)
		switch i {
		case 0:
			left, right = ssz2.Root{}, ssz2.Root{}
		case 1:
			right = left
		case 2:
			right = ssz2.Root{}
		}
		args := map[string]any{"left": ssz2.DiffHex(left), "right": ssz2.DiffHex(right)}
		emit("hash", fmt.Sprintf("%s/hash/%d", variant, i), args, func() any {
			return ssz2.DiffHex(ssz2.DiffHash(left, right))
		})
	}
	for length := range 138 {
		data := randomBytes(rng, length)
		args := map[string]any{"data": fmt.Sprintf("%x", data)}
		emit("shake256", fmt.Sprintf("%s/shake256/len%d", variant, length), args, func() any {
			return ssz2.DiffHex(ssz2.DiffShake256(data))
		})
	}
	for depth := range 65 {
		emit("zero_root", fmt.Sprintf("zeroRoot/%d", depth), map[string]any{"depth": depth}, func() any {
			return ssz2.DiffHex(ssz2.DiffZeroRoot(depth))
		})
	}

	max := ^uint64(0)
	ns := []uint64{0, 1, 2, 7, 8, 9, 39, 40, 41, 319, 320, 321, max - 1, max}
	perChunk := []uint64{0, 1, 2, 8, 40, 320, max}
	caseID := 0
	for _, n := range ns {
		for _, per := range perChunk {
			emit("chunk_count", fmt.Sprintf("chunkCount/%d", caseID), map[string]any{"n": n, "per": per}, func() any {
				return strconv.FormatUint(ssz2.DiffChunkCount(n, per), 10)
			})
			caseID++
		}
	}
	for i := range 50 {
		n, per := rng.Uint64(), rng.Uint64()
		emit("chunk_count", fmt.Sprintf("chunkCount/random%d", i), map[string]any{"n": n, "per": per}, func() any {
			return strconv.FormatUint(ssz2.DiffChunkCount(n, per), 10)
		})
	}

	depthInputs := []uint64{0, 1, 2, 3, 4, 5, max - 1, max}
	for shift := 0; shift < 64; shift++ {
		power := uint64(1) << shift
		depthInputs = append(depthInputs, power-1, power, power+1)
	}
	for i, chunks := range depthInputs {
		emit("tree_depth", fmt.Sprintf("treeDepth/%d", i), map[string]any{"chunks": chunks}, func() any {
			return ssz2.DiffTreeDepth(chunks)
		})
	}
	for i := range 65 {
		root, n := randomRoot(rng), rng.Uint64()
		if i == 0 {
			root, n = ssz2.Root{}, 0
		}
		emit("mix_in", fmt.Sprintf("mixIn/%d", i), map[string]any{"root": ssz2.DiffHex(root), "n": n}, func() any {
			return ssz2.DiffHex(ssz2.DiffMixIn(root, n))
		})
	}
}

func generateHashPairs(variant string) {
	rng := rand.New(rand.NewPCG(1600, 4))
	modes := []bool{false}
	op := "hash_pairs_generic"
	if variant == "avx2" {
		modes = []bool{false, true}
		op = "hash_pairs_avx2"
	}
	for _, enabled := range modes {
		for n := range 25 {
			nodes := make([]ssz2.Root, 2*n+3)
			for i := range nodes {
				nodes[i] = randomRoot(rng)
			}
			args := map[string]any{"nodes": nodeHex(nodes), "n": n, "avx2": enabled}
			emit(op, fmt.Sprintf("%s/hashPairs/avx2%t/n%d", variant, enabled, n), args, func() any {
				out := cloneNodes(nodes)
				ssz2.DiffHashPairs(out, n, enabled)
				return ssz2.DiffNodes(out)
			})
		}
		for _, n := range []int{1, 4} {
			nodes := make([]ssz2.Root, 2*n-1)
			for i := range nodes {
				nodes[i] = randomRoot(rng)
			}
			args := map[string]any{"nodes": nodeHex(nodes), "n": n, "avx2": enabled}
			emit(op, fmt.Sprintf("%s/hashPairs/avx2%t/short%d", variant, enabled, n), args, func() any {
				out := cloneNodes(nodes)
				ssz2.DiffHashPairs(out, n, enabled)
				return ssz2.DiffNodes(out)
			})
		}
	}
}
