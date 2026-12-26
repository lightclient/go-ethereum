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

package ssz2

// The errors of a [Value] that has no root. They are constants, so that no other
// package can replace them, and work with [errors.Is].
const (
	// ErrRange is the error of an integer that overflows its type, and of a bitfield
	// with a bit set past its length.
	ErrRange valueError = "ssz2: value out of the range of its type"

	// ErrLength is the error of a vector or progressive container that does not have
	// the number of elements, bytes or fields of its type, and of a bitfield that is
	// not packed into the number of bytes for its length.
	ErrLength valueError = "ssz2: length differs from that of the type"

	// ErrLimit is the error of a list that is longer than the limit of its type.
	ErrLimit valueError = "ssz2: length exceeds the limit of the type"

	// ErrElementType is the error of a vector or list with an element of the wrong
	// [Kind]. All composite types have the same kind.
	ErrElementType valueError = "ssz2: element is not of the element type"

	// ErrSelector is the error of a union that does not have the selected option.
	ErrSelector valueError = "ssz2: selector is not one of the union type"

	// ErrIllegalType is the error of a vector of length zero, a vector or list of
	// unknown element kind, a container without fields or the zero ProgressiveContainer.
	// The zero Union has no options and gives [ErrSelector] instead.
	ErrIllegalType valueError = "ssz2: illegal type"

	// ErrNoValue is the error of the zero Value.
	ErrNoValue valueError = "ssz2: no value"
)

// valueError is the type of the errors of this package.
type valueError string

// Error returns the message of the error.
func (e valueError) Error() string { return string(e) }
