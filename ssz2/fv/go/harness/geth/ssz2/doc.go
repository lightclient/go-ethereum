// Copyright 2026 The go-ethereum Authors
// This file is part of the go-ethereum library.
//
// The go-ethereum library is free software: you can redistribute it and/or modify
// it under the terms of the GNU Lesser General Public License as published by
// the Free Software Foundation, either version 3 of the License, or
// (at your option) any later version.
//
// The go-ethereum library is distributed in the hope that it will be useful,
// but WITHOUT ANY WARRANTY; without even the implied warranty of
// MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
// GNU Lesser General Public License for more details.
//
// You should have received a copy of the GNU Lesser General Public License
// along with the go-ethereum library. If not, see <http://www.gnu.org/licenses/>.

/*
Package ssz2 implements the SSZ Merkleization with SHAKE256/320 of EIP-8526.

It computes the hash_tree_root of a value under Hasher.shake256_320, where chunks and
nodes have 40 bytes, and the signing hashes of EIP-6493. It neither serializes values
nor computes the 32-byte roots of SHA-256.

# Hashing

A [Value] is a value of an SSZ type, of which only the root is kept. There is a function
for every type, which takes the parameters of the type and the value itself. Those of
composite types take the values that they are made of, so that code that hashes an object
reads like the definition of its type.

	uint8, uint16, uint32, uint64    Uint8(x), Uint16(x), Uint32(x), Uint64(x)
	uint128, uint256                 Uint128(x), Uint256(x)
	boolean                          Bool(b)

	ByteVector[N], BytesN            ByteVector(N, b)
	ByteList[N]                      ByteList(N, b)
	ProgressiveByteList              ProgressiveByteList(b)
	Bitvector[N]                     Bitvector(N, bits)
	Bitlist[N]                       Bitlist(N, length, bits)
	ProgressiveBitlist               ProgressiveBitlist(length, bits)

	Vector[uint64, N]                NewVector(KindUint64, N)
	List[uint64, N]                  NewList(KindUint64, N)
	ProgressiveList[uint64]          NewProgressiveList(KindUint64)
	List[T, N], T not a basic type   NewList(KindComposite, N)

	Container                        Container(fields...)
	ProgressiveContainer(
	    active_fields=[1, 0, 1])     NewProgressiveContainer("101")
	CompatibleUnion({1: T, 5: U})    NewCompatibleUnion(1, 5)
	Union[None, T, U]                NewUnion(3, true)

	compute_signing_hash(v, domain)  SigningHash(v, domain)
	compute_ssz_sig_hash(v, type)    SigHash(v, type)

The functions whose names start with New declare a type. Containers and unions are meant
to be declared as package variables, and have a method Value for the values of the type.
Lists and vectors are declared for one value. They get their elements one at a time, with
the method Append.

Limits and lengths are of type uint64. Progressive lists accept up to 2**64-1 elements
(bytes for [ProgressiveByteList], bits for [ProgressiveBitlist]). A larger constant
does not compile, instead of being truncated.

# Errors

A value that does not fit its type, such as a list that is longer than its limit, has an
error instead of a root, and so does everything that it is a part of. [Value.Root] and
the signing hashes return zero on error, never a root together with an error. No value
supplied to a constructed type causes a panic, so an object can be hashed before it is
validated.

The package sees only the root of what a value is made of. It cannot tell whether a field,
an option of a union or an element of KindComposite has the type that it should have.

Hashing takes time that is linear in the size of the value, and does not stop at an error
in another part of the object. [Value.Err] tells early whether there is one.

The errors can be tested with [errors.Is]. Calling a method on a nil pointer or passing
an illegal type definition to [NewProgressiveContainer], [NewCompatibleUnion] or
[NewUnion] is a programming error and panics.

# Concurrency and memory

The package has no state that changes, and values, containers and unions are immutable.
All of them can be used concurrently, except for a list or vector while elements are
added. Do not copy a list or vector. Pass a pointer to it, so that Append adds elements
to the original.

Hashing needs no heap allocation, whatever the size of a value or the limit of its type.
A streamed progressive list has 96 node slots: 32 for complete progressive subtrees,
up to 63 for pending nodes in the last subtree, and one scratch slot for an addition.
This holds every length through 2**64-1. With 64 slots, adding chunk
10,262,108,525,909 would be the first to exceed the frontier.

Lists and vectors take about 2.7 kB each on the stack of the caller, progressive lists
about 4 kB.
*/
package ssz2
