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

// signingPrefix is SHAKE256_320_SSZ_SIGNING_PREFIX. It tells signed SSZ objects
// from transactions, messages and the nodes of a Merkle tree.
const signingPrefix = 0x81

// Domain separates the signatures over SSZ objects of different protocols.
type Domain [40]byte

// DomainType is the start of a [Domain] that holds nothing else.
type DomainType [4]byte

// SigningHash returns compute_signing_hash(v, domain) of EIP-6493, or the first
// error in v.
func SigningHash(v Value, domain Domain) (Root, error) {
	root, err := v.Root()
	if err != nil {
		return Root{}, err
	}
	var preimage [1 + len(root) + len(domain)]byte
	preimage[0] = signingPrefix
	copy(preimage[1:], root[:])
	copy(preimage[1+len(root):], domain[:])
	return shake256(preimage[:]), nil
}

// SigHash returns compute_ssz_sig_hash(v, domainType) of EIP-6493, or the first
// error in v.
func SigHash(v Value, domainType DomainType) (Root, error) {
	var domain Domain
	copy(domain[:], domainType[:])
	return SigningHash(v, domain)
}
