package main

import (
	"bufio"
	"encoding/json"
	"fmt"
	"math/rand/v2"
	"os"

	ssz2 "github.com/ethereum/go-ethereum/ssz2"
)

type trace struct {
	Op           string         `json:"op"`
	ID           string         `json:"id"`
	Args         map[string]any `json:"args"`
	Expected     any            `json:"expected"`
	PanicMessage string         `json:"panic_message,omitempty"`
}

var encoder *json.Encoder
var traceCount int

func capture(fn func() any) (expected any, panicMessage string) {
	defer func() {
		if recovered := recover(); recovered != nil {
			expected = "panic"
			panicMessage = fmt.Sprint(recovered)
		}
	}()
	return fn(), ""
}

func emit(op, id string, args map[string]any, fn func() any) {
	expected, panicMessage := capture(fn)
	if err := encoder.Encode(trace{Op: op, ID: id, Args: args, Expected: expected, PanicMessage: panicMessage}); err != nil {
		panic(err)
	}
	traceCount++
}

func randomRoot(rng *rand.Rand) ssz2.Root {
	var root ssz2.Root
	for i := range root {
		root[i] = byte(rng.Uint32())
	}
	return root
}

func randomBytes(rng *rand.Rand, length int) []byte {
	out := make([]byte, length)
	for i := range out {
		out[i] = byte(rng.Uint32())
	}
	return out
}

func randomParts(rng *rand.Rand, length int) [][]byte {
	data := randomBytes(rng, length)
	parts := [][]byte{{}, {}}
	for len(data) > 0 {
		n := 1 + rng.IntN(47)
		if n > len(data) {
			n = len(data)
		}
		parts = append(parts, data[:n])
		if rng.IntN(3) == 0 {
			parts = append(parts, []byte{})
		}
		data = data[n:]
	}
	return append(parts, []byte{})
}

func hexParts(parts [][]byte) []string {
	out := make([]string, len(parts))
	for i, part := range parts {
		out[i] = fmt.Sprintf("%x", part)
	}
	return out
}

func cloneNodes(nodes []ssz2.Root) []ssz2.Root {
	return append([]ssz2.Root(nil), nodes...)
}

func nodeHex(nodes []ssz2.Root) []string {
	out := make([]string, len(nodes))
	for i := range nodes {
		out[i] = ssz2.DiffHex(nodes[i])
	}
	return out
}

func makeValue(kind uint8, root ssz2.Root, err string) ssz2.Value {
	return ssz2.DiffMakeValue(root, kind, err)
}

func valueStrings(values []ssz2.Value) []string {
	out := make([]string, len(values))
	for i, value := range values {
		out[i] = ssz2.DiffValue(value)
	}
	return out
}

func main() {
	if len(os.Args) != 3 || (os.Args[2] != "generic" && os.Args[2] != "avx2") {
		fmt.Fprintln(os.Stderr, "usage: difftest-go OUTPUT.jsonl generic|avx2")
		os.Exit(2)
	}
	output, err := os.Create(os.Args[1])
	if err != nil {
		panic(err)
	}
	writer := bufio.NewWriterSize(output, 1<<20)
	encoder = json.NewEncoder(writer)
	variant := os.Args[2]

	generateHash(variant)
	generateHashPairs(variant)
	generateReaders(variant)
	if variant == "avx2" {
		generateTrees()
		generateValues()
	}
	emitPermutations()

	if err := writer.Flush(); err != nil {
		panic(err)
	}
	if err := output.Close(); err != nil {
		panic(err)
	}
	fmt.Fprintf(os.Stderr, "Go %s driver: %d traces\n", variant, traceCount)
}
