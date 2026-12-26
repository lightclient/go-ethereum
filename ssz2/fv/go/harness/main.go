// Command harness is the binary under verification: it links package ssz2 of
// go-ethereum at the pinned commit (see geth/go.mod) and keeps every exported
// function and method of the package alive, so that the linker emits their code
// and the code they reach, the AVX2 kernel keccakF1600x4 included.
package main

import (
	"os"
	_ "unsafe" // for go:linkname

	"github.com/ethereum/go-ethereum/ssz2"
)

// Keep holds the exported API of ssz2. The linker cannot drop what it refers to.
var Keep = []any{
	ssz2.NewVector, ssz2.NewList, ssz2.NewProgressiveList,
	(*ssz2.Vector).Append, (*ssz2.Vector).Value,
	(*ssz2.List).Append, (*ssz2.List).Value,
	(*ssz2.ProgressiveList).Append, (*ssz2.ProgressiveList).Value,
	ssz2.SigningHash, ssz2.SigHash,
	ssz2.Value.Root, ssz2.Value.Err,
	ssz2.FromRoot, ssz2.Bool,
	ssz2.Uint8, ssz2.Uint16, ssz2.Uint32, ssz2.Uint64, ssz2.Uint128, ssz2.Uint256,
	ssz2.ByteVector, ssz2.ByteList, ssz2.ProgressiveByteList,
	ssz2.Bitvector, ssz2.Bitlist, ssz2.ProgressiveBitlist,
	ssz2.Container,
	ssz2.NewProgressiveContainer, ssz2.ProgressiveContainer.Value,
	ssz2.NewUnion, ssz2.NewCompatibleUnion, ssz2.Union.Value, ssz2.Union.None,
}

// Three small functions of ssz2 are not exported, and the compiler inlines them
// into every caller, so the linker would drop the code it compiled for them.
// The declarations below refer to that code, with the names the linker gives it;
// the package itself is not changed.

//go:linkname chunkCount github.com/ethereum/go-ethereum/ssz2.chunkCount
func chunkCount(n, perChunk uint64) uint64

//go:linkname treeDepth github.com/ethereum/go-ethereum/ssz2.treeDepth
func treeDepth(chunks uint64) int

//go:linkname kindSize github.com/ethereum/go-ethereum/ssz2.Kind.size
func kindSize(k ssz2.Kind) int

// KeepInternal holds them.
var KeepInternal = []any{chunkCount, treeDepth, kindSize}

func main() { println(len(Keep), len(KeepInternal), len(os.Args)) }
