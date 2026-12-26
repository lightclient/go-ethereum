package ssz2

// This file is copied into the pinned source tree by scripts/conformance.sh.
// It exposes transcriptions' inputs, outputs, and intermediate state to the driver.

import (
	"encoding/hex"
	"fmt"
	"strconv"
	"strings"

	"github.com/holiman/uint256"
)

func DiffRoot(text string) Root {
	data, err := hex.DecodeString(strings.TrimPrefix(text, "0x"))
	if err != nil || len(data) != len(Root{}) {
		panic("invalid root in differential driver")
	}
	return Root(data)
}

func DiffBytes(text string) []byte {
	data, err := hex.DecodeString(strings.TrimPrefix(text, "0x"))
	if err != nil {
		panic("invalid bytes in differential driver")
	}
	return data
}

func DiffHex(root Root) string { return hex.EncodeToString(root[:]) }

func diffError(text string) error {
	switch text {
	case "nil":
		return nil
	case "range":
		return ErrRange
	case "length":
		return ErrLength
	case "limit":
		return ErrLimit
	case "elementType":
		return ErrElementType
	case "selector":
		return ErrSelector
	case "illegalType":
		return ErrIllegalType
	case "noValue":
		return ErrNoValue
	default:
		panic("unknown error in differential driver")
	}
}

func DiffError(err error) string {
	switch err {
	case nil:
		return "nil"
	case ErrRange:
		return "range"
	case ErrLength:
		return "length"
	case ErrLimit:
		return "limit"
	case ErrElementType:
		return "elementType"
	case ErrSelector:
		return "selector"
	case ErrIllegalType:
		return "illegalType"
	case ErrNoValue:
		return "noValue"
	default:
		return "unknown"
	}
}

func DiffMakeValue(root Root, kind uint8, err string) Value {
	return Value{root: root, kind: Kind(kind), err: diffError(err)}
}

func DiffValue(value Value) string {
	return fmt.Sprintf("%d:%s:%s", value.kind, DiffHex(value.root), DiffError(value.err))
}

func DiffRootError(root Root, err error) string {
	return DiffHex(root) + ":" + DiffError(err)
}

func DiffHash(left, right Root) (out Root) {
	hash(&out, &left, &right)
	return out
}

func DiffShake256(data []byte) Root { return shake256(data) }
func DiffZeroRoot(depth int) Root   { return zeroRoots[depth] }
func DiffChunkCount(n, per uint64) uint64 {
	return chunkCount(n, per)
}
func DiffTreeDepth(chunks uint64) int      { return treeDepth(chunks) }
func DiffMixIn(root Root, n uint64) Root   { return mixIn(root, n) }
func DiffBasic(kind uint8, x uint64) Value { return basic(Kind(kind), x) }
func DiffUint128(words [4]uint64, isNil bool) Value {
	if isNil {
		return Uint128(nil)
	}
	x := uint256.NewInt(0)
	for i := range words {
		x[i] = words[i]
	}
	return Uint128(x)
}
func DiffUint256(words [4]uint64, isNil bool) Value {
	if isNil {
		return Uint256(nil)
	}
	x := uint256.NewInt(0)
	for i := range words {
		x[i] = words[i]
	}
	return Uint256(x)
}

func DiffTotalLen(limit uint64, lengths []int) (uint64, error) {
	parts := make([][]byte, len(lengths))
	for i, length := range lengths {
		parts[i] = make([]byte, length)
	}
	return totalLen(limit, parts)
}

func DiffCheckBits(length uint64, bits []byte) error { return checkBits(length, bits) }

func diffTreeState(size int, progressive bool, depth int, count uint64, nodes int, stack []Root) string {
	live := make([]string, nodes)
	for i := range live {
		live[i] = DiffHex(stack[i])
	}
	return fmt.Sprintf("%d|%t|%d|%d|%d|%s", size, progressive, depth, count, nodes, strings.Join(live, ","))
}

type DiffTree struct {
	size         int
	progressive  bool
	binary       tree[binaryStack]
	progressive9 tree[progressiveStack]
}

func DiffNewTree(size int, progressive bool) *DiffTree {
	t := &DiffTree{size: size, progressive: progressive}
	if size == 64 {
		t.binary.progressive = progressive
	} else if size == 96 {
		t.progressive9.progressive = progressive
	} else {
		panic("unsupported stack size")
	}
	return t
}

func (t *DiffTree) Add(node Root, depth int) {
	if t.size == 64 {
		t.binary.add(&node, depth)
	} else {
		t.progressive9.add(&node, depth)
	}
}

func (t *DiffTree) Root(depth int) Root {
	if t.size == 64 {
		return t.binary.root(depth)
	}
	return t.progressive9.root(depth)
}

func (t *DiffTree) State() string {
	if t.size == 64 {
		return diffTreeState(64, t.binary.progressive, t.binary.depth, t.binary.count, t.binary.nodes,
			t.binary.stack[:])
	}
	return diffTreeState(96, t.progressive9.progressive, t.progressive9.depth, t.progressive9.count,
		t.progressive9.nodes, t.progressive9.stack[:])
}

type DiffReader struct{ reader reader }

func DiffNewReader(parts [][]byte, index, offset int) *DiffReader {
	return &DiffReader{reader: reader{parts: parts, index: index, offset: offset}}
}
func (r *DiffReader) Next(chunk Root) Root {
	r.reader.next(&chunk)
	return chunk
}
func (r *DiffReader) BlockRoot(n, depth int) Root { return r.reader.blockRoot(n, depth) }
func (r *DiffReader) BinaryRoot(n uint64, depth int) Root {
	return r.reader.binaryRoot(n, depth)
}
func (r *DiffReader) ProgressiveRoot(n uint64, depth int) Root {
	return r.reader.progressiveRoot(n, depth)
}
func (r *DiffReader) State(root Root) string {
	return strconv.Itoa(r.reader.index) + ":" + strconv.Itoa(r.reader.offset) + ":" + DiffHex(root)
}

func DiffNodes(nodes []Root) string {
	out := make([]string, len(nodes))
	for i := range nodes {
		out[i] = DiffHex(nodes[i])
	}
	return strings.Join(out, ",")
}

func DiffProgressive(c ProgressiveContainer) string {
	return fmt.Sprintf("%s:%d:%d", DiffHex(c.active), c.length, c.fields)
}

func DiffUnion(u Union) string {
	return fmt.Sprintf("%d:%d:%t", u.options[0], u.options[1], u.none)
}
func DiffUnionHas(u *Union, selector uint64) bool { return u.has(selector) }

type DiffSequence struct {
	mode        string
	vector      Vector
	list        List
	progressive ProgressiveList
}

func DiffNewSequence(mode string, kind uint8, max uint64) *DiffSequence {
	s := &DiffSequence{mode: mode}
	switch mode {
	case "vector":
		s.vector = NewVector(Kind(kind), max)
	case "list":
		s.list = NewList(Kind(kind), max)
	case "progressive":
		s.progressive = NewProgressiveList(Kind(kind))
	default:
		panic("unknown sequence mode")
	}
	return s
}

func (s *DiffSequence) Append(value Value) {
	switch s.mode {
	case "vector":
		s.vector.Append(value)
	case "list":
		s.list.Append(value)
	case "progressive":
		s.progressive.Append(value)
	}
}

func (s *DiffSequence) Value() Value {
	switch s.mode {
	case "vector":
		return s.vector.Value()
	case "list":
		return s.list.Value()
	case "progressive":
		return s.progressive.Value()
	default:
		panic("unknown sequence mode")
	}
}

func diffSequenceState(kind Kind, vector bool, max, count uint64, err error, chunk Root, used int,
	treeState string) string {
	return fmt.Sprintf("%d|%t|%d|%d|%s|%s|%d|%s", kind, vector, max, count, DiffError(err), DiffHex(chunk), used,
		treeState)
}

func (s *DiffSequence) State() string {
	switch s.mode {
	case "vector":
		q := &s.vector.sequence
		return diffSequenceState(q.kind, q.vector, q.max, q.count, q.err, q.chunk, q.used,
			diffTreeState(64, q.tree.progressive, q.tree.depth, q.tree.count, q.tree.nodes, q.tree.stack[:]))
	case "list":
		q := &s.list.sequence
		return diffSequenceState(q.kind, q.vector, q.max, q.count, q.err, q.chunk, q.used,
			diffTreeState(64, q.tree.progressive, q.tree.depth, q.tree.count, q.tree.nodes, q.tree.stack[:]))
	case "progressive":
		q := &s.progressive.sequence
		return diffSequenceState(q.kind, q.vector, q.max, q.count, q.err, q.chunk, q.used,
			diffTreeState(96, q.tree.progressive, q.tree.depth, q.tree.count, q.tree.nodes, q.tree.stack[:]))
	default:
		panic("unknown sequence mode")
	}
}

func DiffDomain(text string) Domain {
	root := DiffRoot(text)
	return Domain(root)
}
func DiffDomainType(text string) DomainType {
	data, err := hex.DecodeString(strings.TrimPrefix(text, "0x"))
	if err != nil || len(data) != 4 {
		panic("invalid domain type")
	}
	return DomainType(data)
}
