package ssz2

import (
	"fmt"
	"testing"

	"github.com/holiman/uint256"
)

// show prints the start of the root and the error of a value, or the panic.
func show(name string, f func() Value) {
	defer func() {
		if r := recover(); r != nil {
			fmt.Printf("SEEN %-33s panic: %v\n", name, r)
		}
	}()
	root, err := f().Root()
	fmt.Printf("SEEN %-33s %x, %v\n", name, root[:4], err)
}

// list returns the function that makes a list with these elements.
func list(kind Kind, elems ...Value) func() Value {
	return func() Value {
		l := NewList(kind, 4)
		for _, v := range elems {
			l.Append(v)
		}
		return l.Value()
	}
}

// TestSeen prints what a caller gets for inputs that show the faults of run.sh.
func TestSeen(t *testing.T) {
	bytes := make([]byte, 400)
	for i := range bytes {
		bytes[i] = byte(i + 1)
	}
	show("Container(Uint64(1), Value{})", func() Value { return Container(Uint64(1), Value{}) })
	show("ByteList(1, []byte{1, 2})", func() Value { return ByteList(1, []byte{1, 2}) })
	show("Value{}", func() Value { return Value{} })
	show("Container(Uint8(256), Value{})", func() Value { return Container(Uint8(256), Value{}) })
	show("Uint8(256)", func() Value { return Uint8(256) })
	show("FromRoot(Root{1})", func() Value { return FromRoot(Root{1}) })
	show("NewList(KindUint8) of Bool", list(KindUint8, Bool(true)))
	show("NewList(Kind(9))", list(Kind(9)))
	show("NewList(Kind(6)) of Uint256", list(Kind(6), Uint256(uint256.NewInt(1))))
	show("Union{}.Value(1, Uint8(1))", func() Value { return Union{}.Value(1, Uint8(1)) })
	show("Union{}.None()", func() Value { return Union{}.None() })
	show("NewUnion(2).Value(127, Uint8(1))", func() Value { return NewUnion(2, false).Value(127, Uint8(1)) })
	show("NewUnion(2).Value(128, Uint8(1))", func() Value { return NewUnion(2, false).Value(128, Uint8(1)) })
	for _, n := range []int{40, 80, 81, 160, 320} {
		show(fmt.Sprintf("ByteVector(%d)", n), func() Value { return ByteVector(uint64(n), bytes[:n]) })
	}
	show("shake256([]byte{1, 2, 3})", func() Value { return composite(shake256(bytes[:3])) })
}
