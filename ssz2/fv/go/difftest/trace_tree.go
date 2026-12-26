package main

import (
	"fmt"
	"math/bits"
	"math/rand/v2"

	ssz2 "github.com/ethereum/go-ethereum/ssz2"
)

type treeAction struct {
	Action string `json:"action"`
	Node   string `json:"node"`
	Depth  int    `json:"depth"`
}

func emitTree(id string, size int, progressive bool, actions []treeAction) {
	args := map[string]any{"size": size, "progressive": progressive, "actions": actions}
	emit("tree_run", id, args, func() any {
		t := ssz2.DiffNewTree(size, progressive)
		out := make([]string, 0, len(actions))
		for _, action := range actions {
			if action.Action == "add" {
				node := ssz2.DiffRoot(action.Node)
				t.Add(node, action.Depth)
				out = append(out, "add="+t.State())
			} else {
				root := t.Root(action.Depth)
				out = append(out, "root="+ssz2.DiffHex(root)+";"+t.State())
			}
		}
		return out
	})
}

func generateTrees() {
	rng := rand.New(rand.NewPCG(7916, 96))
	bases := []int{1, 5, 21, 85, 341, 1365}
	configs := []struct {
		size        int
		progressive bool
		name        string
	}{{64, false, "binary64"}, {64, true, "progressive64"}, {96, true, "progressive96"}}
	for _, config := range configs {
		for _, base := range bases {
			for delta := -1; delta <= 1; delta++ {
				count := base + delta
				if count < 0 {
					continue
				}
				actions := make([]treeAction, 0, count+1)
				zeroTail := 0
				if (base+delta)%2 == 0 {
					zeroTail = count / 3
				}
				for i := range count {
					node := randomRoot(rng)
					if i >= count-zeroTail {
						node = ssz2.Root{}
					}
					actions = append(actions, treeAction{Action: "add", Node: ssz2.DiffHex(node), Depth: 0})
				}
				depth := 0
				if !config.progressive && count > 0 {
					depth = bits.Len64(uint64(count - 1))
				}
				actions = append(actions, treeAction{Action: "root", Depth: depth})
				emitTree(fmt.Sprintf("tree/%s/chunks%d", config.name, count), config.size, config.progressive, actions)
			}
		}
		// An all-zero suffix exercises the trimming loop all the way to an empty tree.
		actions := make([]treeAction, 0, 10)
		for range 9 {
			actions = append(actions, treeAction{Action: "add", Node: ssz2.DiffHex(ssz2.Root{}), Depth: 0})
		}
		depth := 4
		if config.progressive {
			depth = 0
		}
		actions = append(actions, treeAction{Action: "root", Depth: depth})
		emitTree("tree/"+config.name+"/all-zero", config.size, config.progressive, actions)
	}

	// Subtree additions exercise add at depths other than zero.
	actions := []treeAction{}
	for i := range 8 {
		depth := 0
		if i < 4 {
			depth = 2
		}
		actions = append(actions, treeAction{Action: "add", Node: ssz2.DiffHex(randomRoot(rng)), Depth: depth})
	}
	actions = append(actions, treeAction{Action: "root", Depth: 5})
	emitTree("tree/binary64/subtree-depths", 64, false, actions)
}
