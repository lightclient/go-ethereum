package ssz2

import (
	"bufio"
	"encoding/binary"
	"encoding/hex"
	"fmt"
	"math"
	"math/bits"
	"os"
	"strconv"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/crypto/keccak"
	"github.com/holiman/uint256"
)

// ---- a stream of numbers that the Lean harness reproduces

type rng struct{ s uint64 }

func (r *rng) u64() uint64 {
	r.s += 0x9e3779b97f4a7c15
	z := r.s
	z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9
	z = (z ^ (z >> 27)) * 0x94d049bb133111eb
	return z ^ (z >> 31)
}
func (r *rng) n(k int) int         { return int(r.u64() % uint64(k)) }
func (r *rng) p(num, den int) bool { return r.n(den) < num }

// edge returns numbers that are likely to find an off-by-one or a wrap-around.
func (r *rng) edge() uint64 {
	switch r.n(9) {
	case 0:
		return uint64(r.n(10))
	case 1:
		return 1 << r.n(64)
	case 2:
		return 1<<r.n(64) - 1
	case 3:
		return 1<<r.n(64) + 1
	case 4:
		return -uint64(r.n(10))
	case 5:
		return r.u64() & r.u64() & r.u64()
	case 6:
		return r.u64() | r.u64() | r.u64()
	case 7:
		return r.u64() >> r.n(64)
	}
	return r.u64()
}

// rootCode: "r<k>" is a pseudo-random root, "z<k>" is zeroRoots[k].
func rootCode(code string) (out Root) {
	k, err := strconv.ParseUint(code[1:], 10, 64)
	if err != nil {
		panic(err)
	}
	if code[0] == 'z' {
		return zeroRoots[k]
	}
	g := rng{k}
	for i := range 5 {
		binary.LittleEndian.PutUint64(out[8*i:], g.u64())
	}
	return out
}

// part is "len:prefix:seed:mask": prefix random bytes, then zeros, the last byte masked.
type part struct {
	len, prefix int
	seed        uint64
	mask        byte
}

func (p part) String() string { return fmt.Sprintf("%d:%d:%d:%d", p.len, p.prefix, p.seed, p.mask) }
func (p part) bytes() []byte {
	b := make([]byte, p.len)
	g := rng{p.seed}
	for i := range min(p.prefix, p.len) {
		b[i] = byte(g.u64())
	}
	if p.len > 0 {
		b[p.len-1] &= p.mask
	}
	return b
}

func partsStr(ps []part) string {
	if len(ps) == 0 {
		return "#"
	}
	s := make([]string, len(ps))
	for i, p := range ps {
		s[i] = p.String()
	}
	return strings.Join(s, ",")
}
func partsBytes(ps []part) [][]byte {
	if len(ps) == 0 {
		return nil
	}
	out := make([][]byte, len(ps))
	for i, p := range ps {
		out[i] = p.bytes()
	}
	return out
}

func fnv(h uint64, b []byte) uint64 {
	for _, x := range b {
		h = (h ^ uint64(x)) * 0x100000001b3
	}
	return h
}

const fnvInit = 0xcbf29ce484222325

func errStr(err error) string {
	switch err {
	case nil:
		return "0"
	case ErrRange:
		return "1"
	case ErrLength:
		return "2"
	case ErrLimit:
		return "3"
	case ErrElementType:
		return "4"
	case ErrSelector:
		return "5"
	case ErrIllegalType:
		return "6"
	case ErrNoValue:
		return "7"
	}
	return "?"
}

var errs = []error{nil, ErrRange, ErrLength, ErrLimit, ErrElementType, ErrSelector, ErrIllegalType, ErrNoValue}

func valStr(v Value) string {
	return fmt.Sprintf("%d:%s:%x", v.kind, errStr(v.err), v.root[:])
}

// valCode is "kind:err:rootcode".
type valCode struct {
	kind Kind
	err  int
	root string
}

func (c valCode) String() string { return fmt.Sprintf("%d:%d:%s", c.kind, c.err, c.root) }
func (c valCode) value() Value   { return Value{root: rootCode(c.root), kind: c.kind, err: errs[c.err]} }
func valsStr(vs []valCode) string {
	if len(vs) == 0 {
		return "#"
	}
	s := make([]string, len(vs))
	for i, v := range vs {
		s[i] = v.String()
	}
	return strings.Join(s, ",")
}
func valsOf(vs []valCode) []Value {
	out := make([]Value, len(vs))
	for i, v := range vs {
		out[i] = v.value()
	}
	return out
}

// ---- trees in any state

type treeCode struct {
	progressive bool
	depth       int
	count       uint64
	nodes       int
	stack       []string
}

func (c treeCode) String() string {
	return fmt.Sprintf("%d/%d/%d/%d/%s", b2i(c.progressive), c.depth, c.count, c.nodes, strings.Join(c.stack, ","))
}
func b2i(b bool) int {
	if b {
		return 1
	}
	return 0
}

func mk64(c treeCode) *tree[binaryStack] {
	t := &tree[binaryStack]{progressive: c.progressive, depth: c.depth, count: c.count, nodes: c.nodes}
	for i := range t.stack {
		t.stack[i] = rootCode(c.stack[i])
	}
	return t
}
func mk96(c treeCode) *tree[progressiveStack] {
	t := &tree[progressiveStack]{progressive: c.progressive, depth: c.depth, count: c.count, nodes: c.nodes}
	for i := range t.stack {
		t.stack[i] = rootCode(c.stack[i])
	}
	return t
}
func digest[S nodeStack](t *tree[S]) string {
	h := uint64(fnvInit)
	for i := range len(t.stack) {
		h = fnv(h, t.stack[i][:])
	}
	return fmt.Sprintf("%d/%d/%d/%d/%d/%x", b2i(t.progressive), t.depth, t.count, t.nodes, len(t.stack), h)
}

func (r *rng) rootCode() string {
	if r.p(1, 4) {
		return "z" + strconv.Itoa(r.n(65))
	}
	return "r" + strconv.Itoa(1+r.n(1000000))
}

// tree returns a tree in a state that is consistent (nodes match the bits of count) most of
// the time, with zeroed subtrees at the end, and in any other state otherwise.
func (r *rng) tree(size int) treeCode {
	c := treeCode{progressive: r.p(1, 2), count: r.edge(), stack: make([]string, size)}
	if c.progressive {
		c.depth = 2 * r.n(33)
		if r.p(1, 10) {
			c.depth = r.n(80)
		}
		if c.depth < 64 && r.p(3, 4) {
			c.count &= 1<<c.depth - 1
		}
		if c.depth < 64 && r.p(1, 8) {
			c.count = 1<<c.depth - 1
		}
	} else if r.p(1, 10) {
		c.depth = r.n(80)
	}
	for i := range c.stack {
		c.stack[i] = r.rootCode()
	}
	c.nodes = bits.OnesCount64(c.count)
	if c.progressive {
		c.nodes += c.depth / 2
	}
	// Zeroed subtrees at the end.
	zeros, top := r.n(8), c.nodes-1
	if r.p(1, 6) {
		zeros = 64
	}
	for rest := c.count; rest != 0 && zeros > 0 && top >= 0; zeros-- {
		if top < size {
			c.stack[top] = "z" + strconv.Itoa(bits.TrailingZeros64(rest))
		}
		rest &= rest - 1
		top--
	}
	if r.p(1, 8) { // any state at all
		c.nodes = r.n(size + 3)
	}
	return c
}

// ---- the trace

type tracer struct {
	w *bufio.Writer
	n map[string]int
}

func (t *tracer) emit(fn, args string, f func() string) {
	res := func() (res string) {
		defer func() {
			if recover() != nil {
				res = "panic"
			}
		}()
		return f()
	}()
	fmt.Fprintf(t.w, "%s %s = %s\n", fn, args, res)
	t.n[fn]++
}

func u64s(xs ...uint64) string {
	s := make([]string, len(xs))
	for i, x := range xs {
		s[i] = strconv.FormatUint(x, 10)
	}
	return strings.Join(s, ",")
}
func hexs(b []byte) string {
	if len(b) == 0 {
		return "-"
	}
	return hex.EncodeToString(b)
}

func (r *rng) part(lens []int) part {
	l := lens[r.n(len(lens))]
	p := part{len: l, prefix: l, seed: r.u64() >> 1, mask: 0xff}
	switch r.n(6) {
	case 0:
		p.prefix = 0
	case 1:
		p.prefix = r.n(l + 1)
	}
	return p
}

var smallLens = []int{0, 0, 1, 2, 7, 8, 38, 39, 40, 41, 42, 79, 80, 81, 119, 120, 121, 160, 200}
var bigLens = []int{0, 1, 39, 40, 41, 80, 100, 399, 400, 401, 1279, 1280, 1281, 2519, 2520, 2521, 2559, 2560, 2561, 2600,
	2601, 5119, 5120, 5121, 7680, 7681, 10239, 10240, 10241, 13000, 20480}

func (r *rng) parts(lens []int, maxParts int) []part {
	ps := make([]part, r.n(maxParts+1))
	for i := range ps {
		ps[i] = r.part(lens)
	}
	return ps
}

func (r *rng) valCode(kind Kind) valCode {
	c := valCode{kind: kind, root: r.rootCode()}
	switch r.n(40) {
	case 0:
		c = valCode{kind: 0, err: 1 + r.n(7), root: "z0"} // fail(err)
	case 1:
		c = valCode{kind: 0, err: 0, root: "z0"} // the zero Value
	case 2:
		c.kind = Kind(r.n(10))
	case 3:
		c.err = r.n(8) // not constructible: a kind and an error
	}
	return c
}

func seqState[S nodeStack](s *sequence[S]) string {
	return fmt.Sprintf("%d;%d;%d;%d;%s;%x;%d;%s", s.kind, b2i(s.vector), s.max, s.count, errStr(s.err), s.chunk[:], s.used, digest(&s.tree))
}

func seqRun[S nodeStack](s *sequence[S], vs []Value) string {
	h := uint64(fnvInit)
	var out string
	step := func() {
		v := s.Value()
		out = seqState(s) + ";" + valStr(v)
		h = fnv(h, []byte(out))
	}
	step()
	for _, v := range vs {
		s.Append(v)
		step()
	}
	return fmt.Sprintf("%x;%s", h, out)
}

func TestTrace(t *testing.T) {
	path := os.Getenv("SSZ2_TRACE")
	if path == "" {
		t.Skip("SSZ2_TRACE is not set")
	}
	scale := 1
	if s := os.Getenv("SSZ2_SCALE"); s != "" {
		scale, _ = strconv.Atoi(s)
	}
	seed := uint64(1)
	if s := os.Getenv("SSZ2_SEED"); s != "" {
		seed, _ = strconv.ParseUint(s, 10, 64)
	}
	f, err := os.Create(path)
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	tr := &tracer{w: bufio.NewWriterSize(f, 1<<20), n: map[string]int{}}
	defer tr.w.Flush()
	r := &rng{seed}

	// math/bits, shifts, encoding/binary
	for i := range 3000 * scale {
		x := r.edge()
		if i == 0 {
			x = 0
		}
		n := r.n(132)
		tr.emit("tz", u64s(x), func() string { return strconv.Itoa(bits.TrailingZeros64(x)) })
		tr.emit("len", u64s(x), func() string { return strconv.Itoa(bits.Len64(x)) })
		tr.emit("shl", u64s(x)+" "+strconv.Itoa(n), func() string { return u64s(x << n) })
		tr.emit("shr", u64s(x)+" "+strconv.Itoa(n), func() string { return u64s(x >> n) })
		var b [8]byte
		binary.LittleEndian.PutUint64(b[:], x)
		tr.emit("put", u64s(x), func() string { return hexs(b[:]) })
		tr.emit("le", hexs(b[:]), func() string { return u64s(binary.LittleEndian.Uint64(b[:])) })
	}

	// value.go: Kind, Err, basic values
	for k := range 256 {
		tr.emit("size", strconv.Itoa(k), func() string { return strconv.Itoa(Kind(k).size()) })
		for range 6 {
			x := r.edge()
			tr.emit("basic", fmt.Sprintf("%d %d", k, x), func() string { return valStr(basic(Kind(k), x)) })
		}
		tr.emit("basic", fmt.Sprintf("%d 0", k), func() string { return valStr(basic(Kind(k), 0)) })
		for e := range 8 {
			c := valCode{Kind(k), e, r.rootCode()}
			tr.emit("verr", c.String(), func() string { return errStr(c.value().Err()) })
			tr.emit("vroot", c.String(), func() string {
				root, err := c.value().Root()
				return fmt.Sprintf("%x %s", root[:], errStr(err))
			})
		}
	}
	for range 400 * scale {
		vs := make([]valCode, r.n(12))
		for i := range vs {
			vs[i] = r.valCode(Kind(1 + r.n(8)))
		}
		tr.emit("ferr", valsStr(vs), func() string { return errStr(firstError(valsOf(vs))) })
	}
	tr.emit("bool", "0", func() string { return valStr(Bool(false)) })
	tr.emit("bool", "1", func() string { return valStr(Bool(true)) })
	uints := []uint64{0, 1, 127, 128, 255, 256, 257, 65535, 65536, 65537, 1<<32 - 1, 1 << 32, 1<<32 + 1, 1 << 63, math.MaxUint64}
	for range 200 * scale {
		uints = append(uints, r.edge())
	}
	for _, x := range uints {
		tr.emit("uint8", u64s(x), func() string { return valStr(Uint8(x)) })
		tr.emit("uint16", u64s(x), func() string { return valStr(Uint16(x)) })
		tr.emit("uint32", u64s(x), func() string { return valStr(Uint32(x)) })
		tr.emit("uint64", u64s(x), func() string { return valStr(Uint64(x)) })
	}
	tr.emit("uint128", "nil", func() string { return valStr(Uint128(nil)) })
	tr.emit("uint256", "nil", func() string { return valStr(Uint256(nil)) })
	for range 600 * scale {
		x := uint256.Int{r.edge(), r.edge(), r.edge(), r.edge()}
		if r.p(1, 2) {
			x[2], x[3] = 0, 0
		} else if r.p(1, 2) {
			x[2+r.n(2)] = 0
		}
		tr.emit("uint128", u64s(x[:]...), func() string { return valStr(Uint128(&x)) })
		tr.emit("uint256", u64s(x[:]...), func() string { return valStr(Uint256(&x)) })
	}
	for range 50 {
		c := r.rootCode()
		tr.emit("fromroot", c, func() string { return valStr(FromRoot(rootCode(c))) })
	}

	// hash.go
	for i := range 65 {
		tr.emit("zroot", strconv.Itoa(i), func() string { return hexs(zeroRoots[i][:]) })
	}
	for range 1500 * scale {
		a, b := r.rootCode(), r.rootCode()
		tr.emit("hash", a+" "+b, func() string {
			x, y := rootCode(a), rootCode(b)
			var d Root
			hash(&d, &x, &y)
			// Every aliasing that the package uses, and hash(&y, &x, &y).
			x1, y1 := x, y
			hash(&x1, &x1, &y1)
			x2, y2 := x, y
			hash(&y2, &x2, &y2)
			if x1 != d || y1 != y || y2 != d || x2 != x {
				return "aliasing"
			}
			return hexs(d[:])
		})
		tr.emit("hash", a+" "+a, func() string {
			x := rootCode(a)
			hash(&x, &x, &x)
			return hexs(x[:])
		})
		n := r.edge()
		tr.emit("mix", fmt.Sprintf("%s %d", a, n), func() string {
			root := mixIn(rootCode(a), n)
			return hexs(root[:])
		})
	}
	for _, a := range []string{"z0", "z1", "r5"} {
		for n := range 3 {
			tr.emit("mix", fmt.Sprintf("%s %d", a, n), func() string {
				root := mixIn(rootCode(a), uint64(n))
				return hexs(root[:])
			})
		}
	}
	for range 1500 * scale {
		s := r.u64() >> 1
		tr.emit("f1600", u64s(s), func() string {
			var a [25]uint64
			g := rng{s}
			for i := range a {
				a[i] = g.u64()
			}
			keccak.F1600(&a)
			return u64s(a[:]...)
		})
	}
	for l := range 300 {
		for _, prefix := range []int{l, 0} {
			p := part{l, prefix, r.u64() >> 1, 0xff}
			tr.emit("shake", p.String(), func() string {
				root := shake256(p.bytes())
				return hexs(root[:])
			})
		}
	}

	// hashPairs
	for avx := range 2 {
		restore := setAVX2(avx == 1)
		for size := range 70 {
			for n := range 40 {
				s := r.u64() >> 1
				tr.emit("pairs", fmt.Sprintf("%d %d %d %d", avx, size, n, s), func() string {
					nodes := make([]Root, size)
					g := rng{s}
					for i := range nodes {
						for j := range 5 {
							binary.LittleEndian.PutUint64(nodes[i][8*j:], g.u64())
						}
					}
					hashPairs(nodes[:n], nodes[:2*n])
					h := uint64(fnvInit)
					for i := range nodes {
						h = fnv(h, nodes[i][:])
					}
					return fmt.Sprintf("%x", h)
				})
			}
		}
		restore()
	}
	for i := range 3000 * scale {
		s, own := r.u64()>>1, i%4 == 0
		traceX4(tr, s, own)
	}

	// tree.go: tree
	for range 12000 * scale {
		c := r.tree(64)
		node, depth := r.rootCode(), r.n(66)
		if r.p(2, 3) {
			depth = 0
		} else if r.p(1, 2) {
			depth = min(bits.TrailingZeros64(c.count), 63)
		}
		args := c.String() + " " + node + " " + strconv.Itoa(depth)
		if r.p(1, 2) {
			tr.emit("tadd", args, func() string {
				t, x := mk64(c), rootCode(node)
				t.add(&x, depth)
				return digest(t)
			})
			rd := r.n(70)
			tr.emit("troot", c.String()+" "+strconv.Itoa(rd), func() string {
				t := mk64(c)
				before := digest(t)
				root := t.root(rd)
				if digest(t) != before {
					return "root changed the tree"
				}
				return hexs(root[:])
			})
			tr.emit("tbroot", c.String()+" "+strconv.Itoa(rd), func() string {
				root := mk64(c).binaryRoot(rd)
				return hexs(root[:])
			})
		} else {
			c = r.tree(96)
			args = c.String() + " " + node + " " + strconv.Itoa(depth)
			tr.emit("tadd", args, func() string {
				t, x := mk96(c), rootCode(node)
				t.add(&x, depth)
				return digest(t)
			})
			rd := r.n(70)
			tr.emit("troot", c.String()+" "+strconv.Itoa(rd), func() string {
				root := mk96(c).root(rd)
				return hexs(root[:])
			})
			tr.emit("tbroot", c.String()+" "+strconv.Itoa(rd), func() string {
				root := mk96(c).binaryRoot(rd)
				return hexs(root[:])
			})
		}
	}
	// add with every bit of count set, so that its loop runs as often as it can.
	for nodes := range 97 {
		for _, count := range []uint64{math.MaxUint64, math.MaxUint64 >> 1, math.MaxUint64 - 1} {
			c := r.tree(96)
			c.count, c.nodes, c.depth, c.progressive = count, nodes, 0, nodes%2 == 0
			tr.emit("tadd", c.String()+" r7 0", func() string {
				t, x := mk96(c), rootCode("r7")
				t.add(&x, 0)
				return digest(t)
			})
			// All nodes are zeroed subtrees.
			for i, rest := c.nodes-1, count; i >= 0 && rest != 0; i-- {
				if i < 96 {
					c.stack[i] = "z" + strconv.Itoa(bits.TrailingZeros64(rest))
				}
				rest &= rest - 1
			}
			tr.emit("tbroot", c.String()+" 64", func() string {
				root := mk96(c).binaryRoot(64)
				return hexs(root[:])
			})
		}
	}

	// Trees at the largest depths, where the count can wrap around, with nodes around the sizes of the stacks.
	for _, depth := range []int{0, 1, 2, 3, 60, 61, 62, 63, 64, 65, 66, 70} {
		for _, count := range []uint64{math.MaxUint64, 0, 1, 3, 1 << 63, 1 << 62, 1<<62 - 1, 1<<63 - 1, 1<<60 - 1, 1<<62 + 1} {
			for _, nodes := range []int{0, 1, 30, 31, 32, 33, 62, 63, 64, 65, 92, 93, 94, 95, 96, 97} {
				for _, d := range []int{0, 2, 62, 64} {
					c := r.tree(96)
					c.count, c.nodes, c.depth, c.progressive = count, nodes, depth, d != 2 || nodes%2 == 0
					tr.emit("tadd", c.String()+" r9 "+strconv.Itoa(d), func() string {
						t, x := mk96(c), rootCode("r9")
						t.add(&x, d)
						return digest(t)
					})
					if d == 0 {
						tr.emit("troot", c.String()+" "+strconv.Itoa(depth), func() string {
							root := mk96(c).root(depth)
							return hexs(root[:])
						})
						c.stack = c.stack[:64]
						tr.emit("tadd", c.String()+" r9 0", func() string {
							t, x := mk64(c), rootCode("r9")
							t.add(&x, 0)
							return digest(t)
						})
					}
				}
			}
		}
	}

	// tree.go: helpers
	for range 4000 * scale {
		n, per := r.edge(), r.edge()
		if r.p(1, 2) {
			per = []uint64{0, 1, 2, 5, 8, 10, 20, 40, 320}[r.n(9)]
		}
		tr.emit("cc", u64s(n, per), func() string { return u64s(chunkCount(n, per)) })
		tr.emit("td", u64s(n), func() string { return strconv.Itoa(treeDepth(n)) })
	}

	// tree.go: reader
	for avx := range 2 {
		restore := setAVX2(avx == 1)
		for range 6000 * scale {
			ps := r.parts(smallLens, 6)
			index, offset := 0, 0
			if r.p(1, 2) {
				index = r.n(len(ps) + 2)
				if index < len(ps) {
					offset = r.n(ps[index].len + 1)
					if r.p(1, 20) {
						offset = ps[index].len + r.n(3)
					}
				} else {
					offset = r.n(3)
				}
			}
			state := fmt.Sprintf("%s %d %d", partsStr(ps), index, offset)
			if avx == 0 {
				chunk := r.rootCode()
				if r.p(1, 2) {
					chunk = "z0"
				}
				tr.emit("next", state+" "+chunk, func() string {
					rd := reader{partsBytes(ps), index, offset}
					c := rootCode(chunk)
					rd.next(&c)
					return fmt.Sprintf("%d %d %x", rd.index, rd.offset, c[:])
				})
			}
			n, depth := r.n(68), r.n(9)
			if r.p(1, 2) {
				n = r.n(1<<depth + 1)
			}
			if r.p(1, 30) {
				depth = r.n(70)
			}
			tr.emit("block", fmt.Sprintf("%d %s %d %d", avx, state, n, depth), func() string {
				rd := reader{partsBytes(ps), index, offset}
				root := rd.blockRoot(n, depth)
				return fmt.Sprintf("%d %d %x", rd.index, rd.offset, root[:])
			})
			un := uint64(r.n(300))
			depth = r.n(12)
			if r.p(1, 5) {
				depth = r.n(70)
			}
			if r.p(1, 20) && depth >= 1 && depth <= 6 {
				un = r.edge() // int(n) can be negative
				if un > 1<<20 && un < 1<<63 {
					un |= 1 << 63 // a loop of 2**62 iterations is of no use: nodes[64] panics
				}
			}
			tr.emit("rbin", fmt.Sprintf("%d %s %d %d", avx, state, un, depth), func() string {
				rd := reader{partsBytes(ps), index, offset}
				root := rd.binaryRoot(un, depth)
				return fmt.Sprintf("%d %d %x", rd.index, rd.offset, root[:])
			})
			un = uint64(r.n(500))
			depth = r.n(9)
			if r.p(1, 5) {
				depth = r.n(70)
			}
			tr.emit("rprog", fmt.Sprintf("%d %s %d %d", avx, state, un, depth), func() string {
				rd := reader{partsBytes(ps), index, offset}
				root := rd.progressiveRoot(un, depth)
				return fmt.Sprintf("%d %d %x", rd.index, rd.offset, root[:])
			})
		}
		// int(n) for n >= 2**63.
		for _, n := range []uint64{1 << 63, 1<<63 + 1, math.MaxUint64, math.MaxUint64 - 1, math.MaxUint64 - 63, 1<<63 + 64, 65, 66, 128} {
			for depth := 1; depth <= 6; depth++ {
				tr.emit("rbin", fmt.Sprintf("%d # 0 0 %d %d", avx, n, depth), func() string {
					rd := reader{}
					root := rd.binaryRoot(n, depth)
					return fmt.Sprintf("%d %d %x", rd.index, rd.offset, root[:])
				})
			}
		}
		restore()
	}

	// value.go: bytes and bits
	for range 3000 * scale {
		ps := r.parts(smallLens, 6)
		var total uint64
		for _, p := range ps {
			total += uint64(p.len)
		}
		limit := total + uint64(r.n(5)) - 2
		if r.p(1, 3) {
			limit = r.edge()
		}
		tr.emit("tlen", fmt.Sprintf("%d %s", limit, partsStr(ps)), func() string {
			n, err := totalLen(limit, partsBytes(ps))
			return fmt.Sprintf("%d %s", n, errStr(err))
		})
		length := uint64(r.n(200))
		p := r.part([]int{int(length+7) / 8})
		if r.p(1, 4) {
			p.len = r.n(27)
		}
		if r.p(1, 2) && length%8 != 0 {
			p.mask = 1<<(length%8) - 1
		}
		if r.p(1, 12) {
			length = r.edge()
		}
		tr.emit("cbits", fmt.Sprintf("%d %s", length, p), func() string { return errStr(checkBits(length, p.bytes())) })
	}
	for avx := range 2 {
		restore := setAVX2(avx == 1)
		for range 1200 * scale {
			lens := smallLens
			if r.p(1, 3) {
				lens = bigLens
			}
			p := r.part(lens)
			length := uint64(p.len)
			if r.p(1, 6) {
				length = uint64(p.len + r.n(3) - 1)
			}
			if r.p(1, 20) {
				length = r.edge()
			}
			tr.emit("bytevector", fmt.Sprintf("%d %d %s", avx, length, p), func() string { return valStr(ByteVector(length, p.bytes())) })

			ps := r.parts(lens, 5)
			var total uint64
			for _, p := range ps {
				total += uint64(p.len)
			}
			limit := total + uint64(r.n(200))
			if r.p(1, 6) {
				limit = total + uint64(r.n(3)) - 1
			}
			if r.p(1, 4) {
				limit = r.edge()
			}
			tr.emit("bytelist", fmt.Sprintf("%d %d %s", avx, limit, partsStr(ps)), func() string { return valStr(ByteList(limit, partsBytes(ps)...)) })
			tr.emit("pbytelist", fmt.Sprintf("%d %s", avx, partsStr(ps)), func() string { return valStr(ProgressiveByteList(partsBytes(ps)...)) })

			p = r.part(lens)
			length = uint64(p.len * 8)
			if p.len > 0 {
				length -= uint64(r.n(8))
			}
			if length%8 != 0 && r.p(9, 10) {
				p.mask = 1<<(length%8) - 1
			}
			if r.p(1, 12) {
				length = uint64(int(length) + r.n(17) - 8)
			}
			if r.p(1, 30) {
				length = r.edge()
			}
			tr.emit("bitvector", fmt.Sprintf("%d %d %s", avx, length, p), func() string { return valStr(Bitvector(length, p.bytes())) })
			limit = length + uint64(r.n(700))
			if r.p(1, 6) {
				limit = length - uint64(r.n(3))
			}
			if r.p(1, 4) {
				limit = r.edge()
			}
			tr.emit("bitlist", fmt.Sprintf("%d %d %d %s", avx, limit, length, p), func() string { return valStr(Bitlist(limit, length, p.bytes())) })
			tr.emit("pbitlist", fmt.Sprintf("%d %d %s", avx, length, p), func() string { return valStr(ProgressiveBitlist(length, p.bytes())) })
		}
		restore()
	}

	// value.go: containers
	for i := range 500 * scale {
		vs := make([]valCode, r.n(20))
		if i%10 == 0 {
			vs = make([]valCode, r.n(300))
		}
		clean := r.p(4, 5)
		for i := range vs {
			vs[i] = r.valCode(Kind(1 + r.n(8)))
			if clean {
				vs[i] = valCode{Kind(1 + r.n(8)), 0, r.rootCode()}
			}
		}
		tr.emit("container", valsStr(vs), func() string { return valStr(Container(valsOf(vs)...)) })
	}
	for i := range 2500 * scale {
		var s []byte
		switch {
		case i < 700:
			s = make([]byte, i/2)
		default:
			s = make([]byte, r.n(330))
		}
		for j := range s {
			s[j] = '0' + byte(r.n(2))
			if r.p(1, 3000) {
				s[j] = byte(r.n(256))
			}
		}
		if len(s) > 0 && r.p(9, 10) {
			s[len(s)-1] = '1'
		}
		tr.emit("newpc", hexs(s), func() string {
			c := NewProgressiveContainer(string(s))
			return fmt.Sprintf("%x %d %d", c.active[:], c.length, c.fields)
		})
	}
	for i := range 700 * scale {
		// A type of NewProgressiveContainer, or any struct at all.
		s := make([]byte, 1+r.n(40))
		if i%7 == 0 {
			s = make([]byte, 1+r.n(320))
		}
		if i%100 == 0 {
			s = make([]byte, 320)
		}
		ones := 1 + r.n(8)
		for j := range s {
			s[j] = '0'
			if r.n(8) < ones {
				s[j] = '1'
			}
		}
		s[len(s)-1] = '1'
		c := NewProgressiveContainer(string(s))
		n := c.fields
		if r.p(1, 6) {
			n = r.n(c.fields + 3)
		}
		if r.p(1, 6) { // not constructible
			c.length = r.n(330)
			c.fields = r.n(c.fields + 3)
			n = c.fields
		}
		vs := make([]valCode, n)
		clean := r.p(9, 10)
		for i := range vs {
			vs[i] = r.valCode(Kind(1 + r.n(8)))
			if clean {
				vs[i] = valCode{Kind(1 + r.n(8)), 0, r.rootCode()}
			}
		}
		tr.emit("pcval", fmt.Sprintf("%x %d %d %s", c.active[:], c.length, c.fields, valsStr(vs)), func() string {
			return valStr(c.Value(valsOf(vs)...))
		})
	}

	// value.go: unions
	unionStr := func(u Union) string { return fmt.Sprintf("%d %d %d", u.options[0], u.options[1], b2i(u.none)) }
	for options := -5; options < 140; options++ {
		for none := range 2 {
			tr.emit("newunion", fmt.Sprintf("%d %d", options, none), func() string { return unionStr(NewUnion(options, none == 1)) })
		}
	}
	for _, options := range []int{math.MinInt32, math.MaxInt32} {
		tr.emit("newunion", fmt.Sprintf("%d 1", options), func() string { return unionStr(NewUnion(options, true)) })
	}
	for i := range 256 {
		tr.emit("newcu", strconv.Itoa(i), func() string { return unionStr(NewCompatibleUnion(uint8(i))) })
	}
	tr.emit("newcu", "#", func() string { return unionStr(NewCompatibleUnion()) })
	for range 1500 * scale {
		sel := make([]uint8, r.n(12))
		s := make([]string, len(sel))
		for i := range sel {
			sel[i] = uint8(1 + r.n(127))
			if r.p(1, 60) {
				sel[i] = uint8(r.n(256))
			}
			s[i] = strconv.Itoa(int(sel[i]))
		}
		args := strings.Join(s, ",")
		if len(sel) == 0 {
			args = "#"
		}
		tr.emit("newcu", args, func() string { return unionStr(NewCompatibleUnion(sel...)) })
	}
	for range 3000 * scale {
		u := Union{options: [2]uint64{r.edge(), r.edge()}, none: r.p(1, 2)}
		sel := uint64(r.n(140))
		if r.p(1, 5) {
			sel = r.edge()
		}
		tr.emit("has", fmt.Sprintf("%s %d", unionStr(u), sel), func() string { return strconv.Itoa(b2i(u.has(sel))) })
		v := r.valCode(Kind(1 + r.n(8)))
		tr.emit("uval", fmt.Sprintf("%s %d %s", unionStr(u), sel, v), func() string { return valStr(u.Value(sel, v.value())) })
		tr.emit("unone", unionStr(u), func() string { return valStr(u.None()) })
	}

	// list.go
	kinds := []Kind{0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 200}
	for i := range 1500 * scale {
		kind := kinds[r.n(len(kinds))]
		if r.p(3, 4) {
			kind = Kind(1 + r.n(8))
		}
		n := r.n(60)
		if i%25 == 0 {
			n = r.n(700)
		}
		limit := uint64(n)
		switch r.n(6) {
		case 0:
			limit = uint64(max(0, n-1))
		case 1:
			limit = uint64(n + 1 + r.n(100))
		case 2:
			limit = r.edge()
		case 3:
			limit = uint64(r.n(4))
		}
		vs := make([]valCode, n)
		clean, zeros := r.p(4, 5), r.p(1, 4)
		for i := range vs {
			vs[i] = r.valCode(kind)
			if clean {
				vs[i] = valCode{kind, 0, r.rootCode()}
			}
			if zeros && r.p(9, 10) {
				vs[i].root = "z0"
			}
		}
		args := fmt.Sprintf("%d %d %s", kind, limit, valsStr(vs))
		tr.emit("seqvector", args, func() string {
			s := NewVector(kind, limit)
			return seqRun(&s.sequence, valsOf(vs))
		})
		tr.emit("seqlist", args, func() string {
			s := NewList(kind, limit)
			return seqRun(&s.sequence, valsOf(vs))
		})
		tr.emit("seqprog", args, func() string {
			s := NewProgressiveList(kind)
			return seqRun(&s.sequence, valsOf(vs))
		})
	}
	// append and Value in any state: large counts, a chunk that is used too far, a stack that is full.
	for range 6000 * scale {
		kind := Kind(1 + r.n(8))
		if r.p(1, 12) {
			kind = kinds[r.n(len(kinds))]
		}
		size := 64
		if r.p(1, 2) {
			size = 96
		}
		c := r.tree(size)
		maxLen, count, vector := r.edge(), r.edge(), r.p(1, 2)
		if r.p(1, 3) {
			count = maxLen
		} else if r.p(1, 3) {
			count = maxLen - 1
		}
		used := r.n(41)
		if sz := kind.size(); sz > 0 && r.p(3, 4) {
			used = r.n(40/sz+1) * sz
		}
		if r.p(1, 30) {
			used = r.n(50)
		}
		e, chunk, v := 0, r.rootCode(), r.valCode(kind)
		if r.p(1, 15) {
			e = r.n(8)
		}
		args := fmt.Sprintf("%d %d %d %d %d %s %d %s %s", kind, b2i(vector), maxLen, count, e, chunk, used, c, v)
		run := func(state, app func() string) {
			tr.emit("sappend", args, app)
			tr.emit("svalue", args, state)
		}
		if size == 64 {
			mk := func() *sequence[binaryStack] {
				return &sequence[binaryStack]{kind: kind, vector: vector, max: maxLen, count: count, err: errs[e], chunk: rootCode(chunk), used: used, tree: *mk64(c)}
			}
			run(func() string { return valStr(mk().Value()) }, func() string {
				s := mk()
				x := v.value()
				err := s.append(&x)
				s2 := mk()
				s2.Append(v.value())
				return errStr(err) + " " + seqState(s) + " " + seqState(s2)
			})
		} else {
			mk := func() *sequence[progressiveStack] {
				return &sequence[progressiveStack]{kind: kind, vector: vector, max: maxLen, count: count, err: errs[e], chunk: rootCode(chunk), used: used, tree: *mk96(c)}
			}
			run(func() string { return valStr(mk().Value()) }, func() string {
				s := mk()
				x := v.value()
				err := s.append(&x)
				s2 := mk()
				s2.Append(v.value())
				return errStr(err) + " " + seqState(s) + " " + seqState(s2)
			})
		}
	}

	// The zero values of the exported types.
	for i := range 40 {
		vs := make([]valCode, i%5)
		for j := range vs {
			vs[j] = r.valCode(Kind(r.n(10)))
			if i < 20 {
				vs[j] = valCode{Kind(1 + r.n(8)), 0, r.rootCode()}
			}
		}
		args := valsStr(vs)
		tr.emit("zerolist", args, func() string { var s List; return seqRun(&s.sequence, valsOf(vs)) })
		tr.emit("zerovector", args, func() string { var s Vector; return seqRun(&s.sequence, valsOf(vs)) })
		tr.emit("zeroprog", args, func() string { var s ProgressiveList; return seqRun(&s.sequence, valsOf(vs)) })
		tr.emit("pcval", fmt.Sprintf("%x 0 0 %s", make([]byte, 40), args), func() string {
			return valStr(ProgressiveContainer{}.Value(valsOf(vs)...))
		})
		sel := uint64(r.n(130))
		v := r.valCode(Kind(1 + r.n(8)))
		tr.emit("uval", fmt.Sprintf("0 0 0 %d %s", sel, v), func() string { return valStr(Union{}.Value(sel, v.value())) })
		tr.emit("unone", "0 0 0", func() string { return valStr(Union{}.None()) })
	}

	// Lists of many elements, of which only the value counts. Element i is zero for i%period >= random.
	for i := range 40 * scale {
		kind := Kind(1 + i%8)
		n := r.n(6000)
		if i%8 == 7 || r.p(1, 4) {
			n = r.n(25000)
		}
		period := 1 + r.n(300)
		random := r.n(period + 1)
		seed := r.u64() >> 1
		limit := uint64(n + r.n(3)*r.n(1000))
		if r.p(1, 4) {
			limit = max(uint64(n), r.edge())
		}
		elem := func(i int) Value {
			var root Root
			if i%period < random {
				g := rng{seed + uint64(i)}
				for j := range 5 {
					binary.LittleEndian.PutUint64(root[8*j:], g.u64())
				}
			}
			clear(root[kind.size():])
			return Value{root: root, kind: kind}
		}
		args := fmt.Sprintf("%d %d %d %d %d %d", kind, limit, n, period, random, seed)
		tr.emit("longlist", args, func() string {
			s := NewList(kind, limit)
			for i := range n {
				s.Append(elem(i))
			}
			return seqState(&s.sequence) + ";" + valStr(s.Value())
		})
		tr.emit("longvector", args, func() string {
			s := NewVector(kind, uint64(n))
			for i := range n {
				s.Append(elem(i))
			}
			return seqState(&s.sequence) + ";" + valStr(s.Value())
		})
		tr.emit("longprog", args, func() string {
			s := NewProgressiveList(kind)
			for i := range n {
				s.Append(elem(i))
			}
			return seqState(&s.sequence) + ";" + valStr(s.Value())
		})
	}
	// Many bytes, in parts.
	for range 12 * scale {
		ps := make([]part, 1+r.n(4))
		total := 0
		for i := range ps {
			n := r.n(150000)
			ps[i] = part{n, r.n(n + 1), r.u64() >> 1, 0xff}
			total += n
		}
		big := uint64(total + r.n(2)*r.n(100000))
		tr.emit("bytelist", fmt.Sprintf("0 %d %s", big, partsStr(ps)), func() string { return valStr(ByteList(big, partsBytes(ps)...)) })
		tr.emit("pbytelist", fmt.Sprintf("0 %s", partsStr(ps)), func() string { return valStr(ProgressiveByteList(partsBytes(ps)...)) })
		tr.emit("bytevector", fmt.Sprintf("0 %d %s", ps[0].len, ps[0]), func() string { return valStr(ByteVector(uint64(ps[0].len), ps[0].bytes())) })
		tr.emit("pbitlist", fmt.Sprintf("0 %d %s", 8*ps[0].len, ps[0]), func() string { return valStr(ProgressiveBitlist(uint64(8*ps[0].len), ps[0].bytes())) })
		tr.emit("bitvector", fmt.Sprintf("0 %d %s", 8*ps[0].len, ps[0]), func() string { return valStr(Bitvector(uint64(8*ps[0].len), ps[0].bytes())) })
	}
	// totalLen of slices that have as many elements as Go allows, which take no memory.
	for range 3000 * scale {
		lens := make([]int, r.n(7))
		ps := make([][]struct{}, len(lens))
		s := make([]string, len(lens))
		var sum uint64
		for i := range lens {
			lens[i] = int(r.edge() >> 1)
			if r.p(1, 4) {
				lens[i] = int(-sum >> 1) // the sum gets close to 2**64
			}
			sum += uint64(lens[i])
			ps[i] = make([]struct{}, lens[i])
			s[i] = strconv.Itoa(lens[i])
		}
		limit := r.edge()
		if r.p(1, 2) {
			limit = math.MaxUint64
		} else if r.p(1, 2) {
			limit = sum - uint64(r.n(2))
		}
		args := strings.Join(s, ",")
		if len(s) == 0 {
			args = "#"
		}
		tr.emit("tlenhuge", fmt.Sprintf("%d %s", limit, args), func() string {
			n, err := totalLen(limit, ps)
			return fmt.Sprintf("%d %s", n, errStr(err))
		})
	}

	// signing.go
	for range 400 * scale {
		v, d := r.valCode(Kind(1+r.n(8))), r.rootCode()
		tr.emit("signing", v.String()+" "+d, func() string {
			root, err := SigningHash(v.value(), Domain(rootCode(d)))
			return fmt.Sprintf("%x %s", root[:], errStr(err))
		})
		tr.emit("sighash", v.String()+" "+d, func() string {
			dom := rootCode(d)
			root, err := SigHash(v.value(), DomainType(dom[:4]))
			return fmt.Sprintf("%x %s", root[:], errStr(err))
		})
	}

	// Fixed lines, after everything that takes numbers from the stream, so that the lines before
	// them stay the same. Each is a panic that no caller reaches and that the stream above has
	// seldom or never: docs/MUTATION.md found two models without them that the lines above passed.
	//
	// A reader without chunks returns zeroRoots[depth], which panics past the table.
	for _, depth := range []int{0, 1, 6, 7, 63, 64, 65, 66, 100} {
		for _, n := range []uint64{0, 1} {
			tr.emit("rbin", fmt.Sprintf("0 # 0 0 %d %d", n, depth), func() string {
				rd := reader{}
				root := rd.binaryRoot(n, depth)
				return fmt.Sprintf("%d %d %x", rd.index, rd.offset, root[:])
			})
			tr.emit("rprog", fmt.Sprintf("0 # 0 0 %d %d", n, depth), func() string {
				rd := reader{}
				root := rd.progressiveRoot(n, depth)
				return fmt.Sprintf("%d %d %x", rd.index, rd.offset, root[:])
			})
		}
	}
	// root of a progressive tree that is deeper than its stack reads t.stack[depth/2-1].
	for _, depth := range []int{124, 126, 128, 130, 132, 188, 190, 192, 194, 196, 300} {
		for _, count := range []uint64{0, 1} {
			for _, size := range []int{64, 96} {
				c := treeCode{progressive: true, depth: depth, count: count, nodes: int(count), stack: make([]string, size)}
				for i := range c.stack {
					c.stack[i] = "r" + strconv.Itoa(i+1)
				}
				tr.emit("troot", c.String()+" 0", func() string {
					if size == 64 {
						root := mk64(c).root(0)
						return hexs(root[:])
					}
					root := mk96(c).root(0)
					return hexs(root[:])
				})
			}
		}
	}

	total := 0
	for _, n := range tr.n {
		total += n
	}
	t.Logf("%d lines, %d functions", total, len(tr.n))
}
