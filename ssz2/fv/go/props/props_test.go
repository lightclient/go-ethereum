// Properties of package ssz2 that the Lean models cannot express (docs/MODELS.md, "What a model
// cannot say"). scripts/go-props.sh runs them on the pinned source.
package ssz2_test

import (
	"bytes"
	"errors"
	"math/rand/v2"
	"slices"
	"testing"
	"unsafe"

	"github.com/ethereum/go-ethereum/ssz2"
	"github.com/holiman/uint256"
)

// The seven errors are told apart by errors.Is, and the kinds are the numbers 1 to 8.
func TestPropsErrorsAndKinds(t *testing.T) {
	errs := []error{ssz2.ErrRange, ssz2.ErrLength, ssz2.ErrLimit, ssz2.ErrElementType,
		ssz2.ErrSelector, ssz2.ErrIllegalType, ssz2.ErrNoValue}
	for i, a := range errs {
		for j, b := range errs {
			if errors.Is(a, b) != (i == j) {
				t.Errorf("errors %d and %d: Is = %v", i, j, errors.Is(a, b))
			}
		}
	}
	kinds := []ssz2.Kind{ssz2.KindBool, ssz2.KindUint8, ssz2.KindUint16, ssz2.KindUint32,
		ssz2.KindUint64, ssz2.KindUint128, ssz2.KindUint256, ssz2.KindComposite}
	for i, kind := range kinds {
		if int(kind) != i+1 {
			t.Errorf("kind %d is %d", i+1, kind)
		}
	}
	for k := range 256 {
		v, l, p := ssz2.NewVector(ssz2.Kind(k), 1), ssz2.NewList(ssz2.Kind(k), 1), ssz2.NewProgressiveList(ssz2.Kind(k))
		known := k >= 1 && k <= 8
		for _, err := range []error{v.Value().Err(), l.Value().Err(), p.Value().Err()} {
			if (err == ssz2.ErrIllegalType) == known {
				t.Errorf("kind %d: %v", k, err)
			}
		}
	}
}

// Arguments and the variables of the package are left as they are, and a second call returns
// what the first one did.
func TestPropsArguments(t *testing.T) {
	src := rand.NewChaCha8([32]byte{9})
	empty, _ := ssz2.ProgressiveByteList().Root()
	pc := ssz2.NewProgressiveContainer("1011")
	union := ssz2.NewUnion(3, true)
	for n := range 700 {
		buf := make([]byte, n)
		src.Read(buf)
		parts := [][]byte{buf[:n/3], nil, buf[n/3:]}
		fields := []ssz2.Value{ssz2.ByteList(1000, buf), ssz2.Uint64(uint64(n)), ssz2.FromRoot(ssz2.Root{byte(n)})}
		x := uint256.NewInt(uint64(n))
		buf0, fields0, x0 := slices.Clone(buf), slices.Clone(fields), *x
		a := ssz2.Container(fields...)
		b := pc.Value(fields...)
		c := union.Value(1, fields[0])
		ssz2.ByteVector(uint64(n), buf)
		ssz2.ByteList(1000, parts...)
		ssz2.ProgressiveByteList(parts...)
		ssz2.Bitvector(uint64(8*n), buf)
		ssz2.Bitlist(uint64(8*n), uint64(8*n), buf)
		ssz2.ProgressiveBitlist(uint64(8*n), buf)
		ssz2.Uint128(x)
		ssz2.Uint256(x)
		ssz2.SigHash(a, ssz2.DomainType{1, 2, 3, 4})
		if !bytes.Equal(buf, buf0) || !slices.Equal(fields, fields0) || *x != x0 ||
			len(parts) != 3 || len(parts[0]) != n/3 || parts[1] != nil || len(parts[2]) != n-n/3 {
			t.Fatalf("n=%d: an argument changed", n)
		}
		if ssz2.Container(fields...) != a || pc.Value(fields...) != b || union.Value(1, fields[0]) != c {
			t.Fatalf("n=%d: a second call differs", n)
		}
	}
	if again, _ := ssz2.ProgressiveByteList().Root(); again != empty {
		t.Fatal("a variable of the package changed")
	}
}

func snapshot[T any](p *T) []byte {
	return slices.Clone(unsafe.Slice((*byte)(unsafe.Pointer(p)), unsafe.Sizeof(*p)))
}

type sequence[T any] interface {
	*T
	Append(ssz2.Value)
	Value() ssz2.Value
}

// Value() leaves its receiver as it is: "More elements can follow."
func checkValueReads[T any, P sequence[T]](t *testing.T, name string, fresh func() T, elems []ssz2.Value) {
	a := fresh()
	for i, elem := range elems {
		P(&a).Append(elem)
		before := snapshot(&a)
		got := P(&a).Value()
		if !bytes.Equal(before, snapshot(&a)) {
			t.Fatalf("%s: Value() after %d elements changed the receiver", name, i+1)
		}
		b := fresh()
		for _, elem := range elems[:i+1] {
			P(&b).Append(elem)
		}
		if want := P(&b).Value(); got != want {
			t.Fatalf("%s: Value() after %d elements with earlier calls of Value(): %v, without: %v", name, i+1, got, want)
		}
	}
}

func TestPropsValueReads(t *testing.T) {
	const n = 130
	wide := func(i int) *uint256.Int { return uint256.NewInt(uint64(i) + 1) }
	makers := []struct {
		kind ssz2.Kind
		elem func(i int) ssz2.Value
	}{
		{ssz2.KindBool, func(i int) ssz2.Value { return ssz2.Bool(i%3 == 0) }},
		{ssz2.KindUint8, func(i int) ssz2.Value { return ssz2.Uint8(uint64(i % 251)) }},
		{ssz2.KindUint16, func(i int) ssz2.Value { return ssz2.Uint16(uint64(i) + 1) }},
		{ssz2.KindUint32, func(i int) ssz2.Value { return ssz2.Uint32(uint64(i) + 1) }},
		{ssz2.KindUint64, func(i int) ssz2.Value { return ssz2.Uint64(uint64(i) + 1) }},
		{ssz2.KindUint128, func(i int) ssz2.Value { return ssz2.Uint128(wide(i)) }},
		{ssz2.KindUint256, func(i int) ssz2.Value { return ssz2.Uint256(wide(i)) }},
		{ssz2.KindComposite, func(i int) ssz2.Value { return ssz2.FromRoot(ssz2.Root{byte(i), 1}) }},
	}
	for _, m := range makers {
		elems := make([]ssz2.Value, n)
		for i := range elems {
			elems[i] = m.elem(i)
		}
		// One element too many, and a value of another kind at the end: errors are kept too.
		elems = append(elems, m.elem(n), ssz2.Value{})
		checkValueReads(t, "List", func() ssz2.List { return ssz2.NewList(m.kind, n) }, elems)
		checkValueReads(t, "Vector", func() ssz2.Vector { return ssz2.NewVector(m.kind, n) }, elems)
		checkValueReads(t, "ProgressiveList", func() ssz2.ProgressiveList { return ssz2.NewProgressiveList(m.kind) }, elems)
	}
}

// The zero value of every type has an error, and never panics.
func TestPropsZeroValues(t *testing.T) {
	if _, err := (ssz2.Value{}).Root(); err != ssz2.ErrNoValue {
		t.Errorf("Value{}: %v", err)
	}
	var (
		l ssz2.List
		v ssz2.Vector
		p ssz2.ProgressiveList
	)
	for range 3 {
		for _, err := range []error{l.Value().Err(), v.Value().Err(), p.Value().Err()} {
			if err != ssz2.ErrIllegalType {
				t.Errorf("zero list or vector: %v", err)
			}
		}
		l.Append(ssz2.Uint8(7))
		v.Append(ssz2.Uint8(7))
		p.Append(ssz2.Uint8(7))
	}
	if err := (ssz2.Union{}).None().Err(); err != ssz2.ErrSelector {
		t.Errorf("Union{}.None(): %v", err)
	}
	for selector := range uint64(300) {
		if err := (ssz2.Union{}).Value(selector, ssz2.Uint8(7)).Err(); err != ssz2.ErrSelector {
			t.Errorf("Union{}.Value(%d): %v", selector, err)
		}
	}
	if err := (ssz2.ProgressiveContainer{}).Value(ssz2.Uint8(7)).Err(); err != ssz2.ErrIllegalType {
		t.Errorf("ProgressiveContainer{}: %v", err)
	}
	if err := ssz2.Container().Err(); err != ssz2.ErrIllegalType {
		t.Errorf("Container(): %v", err)
	}
}
