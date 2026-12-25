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

package ssz2_test

import (
	"bytes"
	"encoding/binary"
	"encoding/json"
	"errors"
	"math"
	"os"
	"path/filepath"
	"slices"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/common/hexutil"
	"github.com/ethereum/go-ethereum/rlp"
	"github.com/ethereum/go-ethereum/ssz2"
	"github.com/holiman/uint256"
)

// This file hashes the frame transactions of EIP-8141 and their receipts. The
// structs are those of package core/types in all that matters here.

const (
	frameTxType = 0x06
	modeProof   = 3
)

var domainFrameTx = ssz2.DomainType{0x06, 0x00, 0x00, 0x08}

// The types of EIP-8141 that have to be declared.
var (
	frameGasAmountsSSZ = ssz2.NewProgressiveContainer("11")
	basicFrameSSZ      = ssz2.NewProgressiveContainer("111111")
	frameTxFeesSSZ     = ssz2.NewProgressiveContainer("11")
	basicPayloadSSZ    = ssz2.NewProgressiveContainer("1111111")
	basicReceiptSSZ    = ssz2.NewProgressiveContainer("111")
	frameTxReceiptSSZ  = ssz2.NewProgressiveContainer("111")

	// Frame, FrameTransactionPayload, FrameReceipt and Receipt
	variantSSZ = ssz2.NewCompatibleUnion(1)
)

type frameTx struct {
	ChainID             *uint256.Int
	NonceKeys           []*uint256.Int
	Nonce               uint64
	Sender              common.Address
	Frames              []frame
	Fees                frameTxFees
	BlobVersionedHashes []common.Hash
}

type frame struct {
	Mode   uint64
	Flags  uint64
	Target common.Address
	Limits frameGasAmounts
	Value  *uint256.Int
	Data   []byte
}

type frameGasAmounts struct {
	Execution uint64
	State     uint64
}

type frameTxFees struct {
	MaxFee               *uint256.Int
	MaxPriorityFeePerGas *uint256.Int
}

type frameTxReceipt struct {
	CumulativeGasUsed uint64
	Payer             common.Address
	FrameReceipts     []frameReceipt
}

type frameReceipt struct {
	Status  uint64
	GasUsed frameGasAmounts
	Logs    []*frameLog
}

type frameLog struct {
	Address common.Address
	Topics  []common.Hash
	Data    []byte
}

// transaction returns the Transaction of EIP-8141, ssz_transaction(tx).
func (tx *frameTx) transaction() ssz2.Value {
	return ssz2.Container(tx.payload(), tx.proofs())
}

// payload returns ssz_transaction(tx).payload.
func (tx *frameTx) payload() ssz2.Value {
	var (
		nonceKeys           = ssz2.NewProgressiveList(ssz2.KindUint256)
		frames              = ssz2.NewProgressiveList(ssz2.KindComposite)
		blobVersionedHashes = ssz2.NewProgressiveList(ssz2.KindComposite)
	)
	for _, key := range tx.NonceKeys {
		nonceKeys.Append(ssz2.Uint256(key))
	}
	for i := range tx.Frames {
		frames.Append(tx.Frames[i].value())
	}
	for i := range tx.BlobVersionedHashes {
		blobVersionedHashes.Append(ssz2.ByteVector(32, tx.BlobVersionedHashes[i][:]))
	}
	return variantSSZ.Value(1, basicPayloadSSZ.Value(
		ssz2.Uint256(tx.ChainID),
		nonceKeys.Value(),
		ssz2.Uint64(tx.Nonce),
		ssz2.ByteVector(20, tx.Sender[:]),
		frames.Value(),
		frameTxFeesSSZ.Value(
			ssz2.Uint128(tx.Fees.MaxFee),
			ssz2.Uint128(tx.Fees.MaxPriorityFeePerGas),
		),
		blobVersionedHashes.Value(),
	))
}

// proofs returns ssz_transaction(tx).proofs.
func (tx *frameTx) proofs() ssz2.Value {
	proofs := ssz2.NewProgressiveList(ssz2.KindComposite)
	for i := range tx.Frames {
		if f := &tx.Frames[i]; f.Mode == modeProof {
			_, proof, err := splitClaim(f.Data)
			if err != nil {
				return ssz2.Value{}
			}
			proofs.Append(ssz2.ProgressiveByteList(proof))
		}
	}
	return proofs.Value()
}

// value returns ssz_frame(frame, data). The data of a proof frame commits to the
// length of the proof instead of the proof.
func (f *frame) value() ssz2.Value {
	var data ssz2.Value
	if f.Mode != modeProof {
		data = ssz2.ProgressiveByteList(f.Data)
	} else {
		claim, proof, err := splitClaim(f.Data)
		if err != nil {
			return ssz2.Value{}
		}
		var proofLen [4]byte
		binary.BigEndian.PutUint32(proofLen[:], uint32(len(proof)))
		data = ssz2.ProgressiveByteList(claim, proofLen[:])
	}
	return variantSSZ.Value(1, basicFrameSSZ.Value(
		ssz2.Uint8(f.Mode),
		ssz2.Uint8(f.Flags),
		ssz2.ByteVector(20, f.Target[:]),
		f.Limits.value(),
		ssz2.Uint256(f.Value),
		data,
	))
}

func (g *frameGasAmounts) value() ssz2.Value {
	return frameGasAmountsSSZ.Value(ssz2.Uint64(g.Execution), ssz2.Uint64(g.State))
}

// splitClaim splits the data of a proof frame at claim_length(data).
func splitClaim(data []byte) (claim, proof []byte, err error) {
	if len(data) < 2 {
		return nil, nil, errors.New("proof frame without a claim")
	}
	k, m := int(data[0]), int(data[1])
	if k < 32 || k > 64 || m < 32 || m > 64 || len(data) < 2+k+m || !slices.ContainsFunc(data[2:2+k], func(b byte) bool { return b != 0 }) {
		return nil, nil, errors.New("proof frame with an invalid claim")
	}
	if uint64(len(data)-2-k-m) > math.MaxUint32 {
		return nil, nil, errors.New("proof is too long for the commitment to its length")
	}
	return data[:2+k+m], data[2+k+m:], nil
}

// value returns the Receipt of EIP-8141, ssz_receipt(cumulative_gas_used, payer,
// frame_receipts).
func (r *frameTxReceipt) value() ssz2.Value {
	frameReceipts := ssz2.NewProgressiveList(ssz2.KindComposite)
	for i := range r.FrameReceipts {
		frameReceipts.Append(r.FrameReceipts[i].value())
	}
	return variantSSZ.Value(1, frameTxReceiptSSZ.Value(
		ssz2.Uint64(r.CumulativeGasUsed),
		ssz2.ByteVector(20, r.Payer[:]),
		frameReceipts.Value(),
	))
}

func (r *frameReceipt) value() ssz2.Value {
	logs := ssz2.NewProgressiveList(ssz2.KindComposite)
	for _, log := range r.Logs {
		logs.Append(log.value())
	}
	return variantSSZ.Value(1, basicReceiptSSZ.Value(
		ssz2.Uint8(r.Status),
		r.GasUsed.value(),
		logs.Value(),
	))
}

func (l *frameLog) value() ssz2.Value {
	if l == nil {
		return ssz2.Value{}
	}
	topics := ssz2.NewList(ssz2.KindComposite, 4)
	for i := range l.Topics {
		topics.Append(ssz2.ByteVector(32, l.Topics[i][:]))
	}
	return ssz2.Container(
		ssz2.ByteVector(20, l.Address[:]),
		topics.Value(),
		ssz2.ProgressiveByteList(l.Data),
	)
}

type frameTxVector struct {
	Name            string          `json:"name"`
	RawTransaction  hexutil.Bytes   `json:"rawTransaction"`
	SigningPreimage hexutil.Bytes   `json:"signingPreimage"`
	SigHash         hexutil.Bytes   `json:"sigHash"`
	WideSigHash     hexutil.Bytes   `json:"wideSigHash"`
	TxHash          hexutil.Bytes   `json:"txHash"`
	PayloadHash     hexutil.Bytes   `json:"payloadHash"`
	ProofRoots      []hexutil.Bytes `json:"proofRoots"`
	ProofsRoot      hexutil.Bytes   `json:"proofsRoot"`
	TxRoot          hexutil.Bytes   `json:"txRoot"`
}

func (v *frameTxVector) decode(t testing.TB) *frameTx {
	t.Helper()
	if len(v.RawTransaction) == 0 || v.RawTransaction[0] != frameTxType {
		t.Fatalf("%s: not a frame transaction", v.Name)
	}
	tx := new(frameTx)
	if err := rlp.DecodeBytes(v.RawTransaction[1:], tx); err != nil {
		t.Fatalf("%s: %v", v.Name, err)
	}
	return tx
}

func readVectors(t testing.TB, vectors any, path ...string) {
	t.Helper()
	data, err := os.ReadFile(filepath.Join("testdata", filepath.Join(path...)))
	if err != nil {
		t.Fatal(err)
	}
	if err := json.Unmarshal(data, vectors); err != nil {
		t.Fatal(err)
	}
}

func mustRoot(t testing.TB, value ssz2.Value) []byte {
	t.Helper()
	root, err := value.Root()
	if err != nil {
		t.Fatal(err)
	}
	return root[:]
}

func TestFrameTxVectors(t *testing.T) {
	var eip8141, eip8250 []frameTxVector
	readVectors(t, &eip8141, "eip-8141", "transaction-hash-vectors.json")
	readVectors(t, &eip8250, "eip-8250", "transaction-hash-vectors.json")

	var mixed frameTxVector
	readVectors(t, &mixed, "eip-8141", "mixed-signatures.json")

	if len(eip8141) != 11 || len(eip8250) != 7 {
		t.Fatalf("%d and %d vectors, want 11 and 7", len(eip8141), len(eip8250))
	}
	for _, v := range eip8141 {
		t.Run("eip-8141/"+v.Name, func(t *testing.T) { testFrameTxVector(t, &v, true) })
	}
	for _, v := range eip8250 {
		t.Run("eip-8250/"+v.Name, func(t *testing.T) { testFrameTxVector(t, &v, true) })
	}
	// This one has no roots.
	t.Run("eip-8141/"+mixed.Name, func(t *testing.T) { testFrameTxVector(t, &mixed, false) })
}

func testFrameTxVector(t *testing.T, v *frameTxVector, hasRoots bool) {
	check := func(name string, got, want []byte) {
		t.Helper()
		if len(want) == 0 {
			t.Errorf("vector has no %s", name)
		} else if !bytes.Equal(got, want) {
			t.Errorf("%s is %x, want %x", name, got, want)
		}
	}
	tx := v.decode(t)

	// The signature hash, whose first 32 bytes are the transaction hash too.
	sigHash, err := ssz2.SigHash(tx.payload(), domainFrameTx)
	if err != nil {
		t.Fatal(err)
	}
	preimage := cat([]byte{0x81}, mustRoot(t, tx.payload()), domainFrameTx[:], make([]byte, 36))
	check("signingPreimage", preimage, v.SigningPreimage)
	check("wideSigHash", sigHash[:], v.WideSigHash)
	check("sigHash", sigHash[:32], v.SigHash)
	check("txHash", sigHash[:32], v.TxHash)

	// The root of the transaction, whose first 32 bytes are the payload hash.
	txRoot := mustRoot(t, tx.transaction())
	check("payloadHash", txRoot[:32], v.PayloadHash)

	if !hasRoots {
		return
	}
	var proofRoots [][]byte
	for _, f := range tx.Frames {
		if f.Mode == modeProof {
			_, proof, _ := splitClaim(f.Data)
			proofRoots = append(proofRoots, mustRoot(t, ssz2.ProgressiveByteList(proof)))
		}
	}
	if v.ProofRoots == nil || len(proofRoots) != len(v.ProofRoots) {
		t.Fatalf("%d proofRoots, want %d", len(proofRoots), len(v.ProofRoots))
	}
	for i := range proofRoots {
		check("proofRoots", proofRoots[i], v.ProofRoots[i])
	}
	check("proofsRoot", mustRoot(t, tx.proofs()), v.ProofsRoot)
	check("txRoot", txRoot, v.TxRoot)
}

type receiptVector struct {
	Name              string         `json:"name"`
	CumulativeGasUsed hexutil.Uint64 `json:"cumulativeGasUsed"`
	Payer             common.Address `json:"payer"`
	FrameReceipts     []struct {
		Status  hexutil.Uint64 `json:"status"`
		GasUsed struct {
			Execution hexutil.Uint64 `json:"execution"`
			State     hexutil.Uint64 `json:"state"`
		} `json:"gasUsed"`
		Logs []struct {
			Address common.Address `json:"address"`
			Topics  []common.Hash  `json:"topics"`
			Data    hexutil.Bytes  `json:"data"`
		} `json:"logs"`
	} `json:"frameReceipts"`
	ReceiptRoot hexutil.Bytes `json:"receiptRoot"`
}

func (v *receiptVector) receipt() *frameTxReceipt {
	r := &frameTxReceipt{CumulativeGasUsed: uint64(v.CumulativeGasUsed), Payer: v.Payer}
	for _, f := range v.FrameReceipts {
		dec := frameReceipt{
			Status:  uint64(f.Status),
			GasUsed: frameGasAmounts{uint64(f.GasUsed.Execution), uint64(f.GasUsed.State)},
		}
		for _, l := range f.Logs {
			dec.Logs = append(dec.Logs, &frameLog{l.Address, l.Topics, l.Data})
		}
		r.FrameReceipts = append(r.FrameReceipts, dec)
	}
	return r
}

func TestReceiptVectors(t *testing.T) {
	var vectors []receiptVector
	readVectors(t, &vectors, "eip-8141", "receipt-vectors.json")
	if len(vectors) != 1 {
		t.Fatalf("%d vectors, want 1", len(vectors))
	}
	for _, v := range vectors {
		if root := mustRoot(t, v.receipt().value()); !bytes.Equal(root, v.ReceiptRoot) {
			t.Errorf("%s: root is %x, want %x", v.Name, root, []byte(v.ReceiptRoot))
		}
	}
}

// The types of EIP-8141, for the naive implementation.
var (
	uint8Type   = &sszType{Kind: "uint", Bits: 8}
	uint64Type  = &sszType{Kind: "uint", Bits: 64}
	uint128Type = &sszType{Kind: "uint", Bits: 128}
	uint256Type = &sszType{Kind: "uint", Bits: 256}

	addressType  = &sszType{Kind: "vector", Elem: uint8Type, Length: 20}
	bytes32Type  = &sszType{Kind: "vector", Elem: uint8Type, Length: 32}
	byteListType = progressiveListType(uint8Type)

	gasAmountsType = progressiveType(uint64Type, uint64Type)
	frameType      = optionType(progressiveType(uint8Type, uint8Type, addressType, gasAmountsType, uint256Type, byteListType))
	feesType       = progressiveType(uint128Type, uint128Type)
	payloadType    = optionType(progressiveType(uint256Type, progressiveListType(uint256Type), uint64Type, addressType,
		progressiveListType(frameType), feesType, progressiveListType(bytes32Type)))
	transactionType = containerType(payloadType, progressiveListType(byteListType))

	logType          = containerType(addressType, &sszType{Kind: "list", Elem: bytes32Type, Limit: 4}, byteListType)
	frameReceiptType = optionType(progressiveType(uint8Type, gasAmountsType, progressiveListType(logType)))
	receiptType      = optionType(progressiveType(uint64Type, addressType, progressiveListType(frameReceiptType)))
)

func progressiveListType(elem *sszType) *sszType {
	return &sszType{Kind: "progressive_list", Elem: elem}
}

func containerType(fields ...*sszType) *sszType {
	typ := &sszType{Kind: "container"}
	for _, field := range fields {
		typ.Fields = append(typ.Fields, sszField{Type: field})
	}
	return typ
}

func progressiveType(fields ...*sszType) *sszType { // active_fields=[1] * len(fields)
	typ := containerType(fields...)
	typ.Kind = "progressive_container"
	typ.ActiveFields = slices.Repeat([]int{1}, len(fields))
	return typ
}

func optionType(typ *sszType) *sszType { // CompatibleUnion({0x01: typ})
	return &sszType{Kind: "compatible_union", Options: sszOptions{1: typ}}
}

// reference returns ssz_transaction(tx) as a value of transactionType.
func (tx *frameTx) reference() (any, error) {
	var nonceKeys, frames, proofs, hashes []any
	for _, key := range tx.NonceKeys {
		nonceKeys = append(nonceKeys, key)
	}
	for _, f := range tx.Frames {
		data := f.Data
		if f.Mode == modeProof {
			claim, proof, err := splitClaim(data)
			if err != nil {
				return nil, err
			}
			proofs = append(proofs, proof)
			data = binary.BigEndian.AppendUint32(slices.Clone(claim), uint32(len(proof)))
		}
		frames = append(frames, unionValue{1, []any{
			uint256.NewInt(f.Mode), uint256.NewInt(f.Flags), f.Target[:], f.Limits.reference(), f.Value, data,
		}})
	}
	for _, hash := range tx.BlobVersionedHashes {
		hashes = append(hashes, hash[:])
	}
	return []any{
		unionValue{1, []any{
			tx.ChainID, nonceKeys, uint256.NewInt(tx.Nonce), tx.Sender[:], frames,
			[]any{tx.Fees.MaxFee, tx.Fees.MaxPriorityFeePerGas}, hashes,
		}},
		proofs,
	}, nil
}

func (g *frameGasAmounts) reference() any {
	return []any{uint256.NewInt(g.Execution), uint256.NewInt(g.State)}
}

// reference returns ssz_receipt(...) as a value of receiptType.
func (r *frameTxReceipt) reference() any {
	var frameReceipts []any
	for _, f := range r.FrameReceipts {
		var logs []any
		for _, l := range f.Logs {
			var topics []any
			for _, topic := range l.Topics {
				topics = append(topics, topic[:])
			}
			logs = append(logs, []any{l.Address[:], topics, l.Data})
		}
		frameReceipts = append(frameReceipts, unionValue{1, []any{uint256.NewInt(f.Status), f.GasUsed.reference(), logs}})
	}
	return unionValue{1, []any{uint256.NewInt(r.CumulativeGasUsed), r.Payer[:], frameReceipts}}
}

func compareRoots(t *testing.T, value ssz2.Value, want []byte, refErr error) {
	t.Helper()
	root, err := value.Root()
	if (err != nil) != (refErr != nil) {
		t.Fatalf("error is %v, want %v", err, refErr)
	}
	if err != nil && root != (ssz2.Root{}) {
		t.Fatalf("root %x with error %v", root, err)
	}
	if err == nil && !bytes.Equal(root[:], want) {
		t.Fatalf("root is %x, want %x", root, want)
	}
}

func checkFrameTx(t *testing.T, tx *frameTx) {
	t.Helper()
	value, refErr := tx.reference()
	var want, wantPayload []byte
	if refErr == nil {
		want, refErr = refRoot(transactionType, value)
	}
	compareRoots(t, tx.transaction(), want, refErr)
	if refErr == nil {
		wantPayload, refErr = refRoot(payloadType, value.([]any)[0])
	}
	payload := tx.payload()
	compareRoots(t, payload, wantPayload, refErr)

	var wantHash ssz2.Root
	if refErr == nil {
		wantHash = ssz2.Root(refShake(cat([]byte{0x81}, wantPayload, domainFrameTx[:], make([]byte, 36))))
	}
	if hash, err := ssz2.SigHash(payload, domainFrameTx); (err != nil) != (refErr != nil) || hash != wantHash {
		t.Fatalf("signature hash %x, %v, want %x, %v", hash, err, wantHash, refErr)
	}
}

// FuzzFrameTx compares the hashing code above with the naive implementation, for any
// transaction that can be decoded.
func FuzzFrameTx(f *testing.F) {
	for _, eip := range []string{"eip-8141", "eip-8250"} {
		var vectors []frameTxVector
		readVectors(f, &vectors, eip, "transaction-hash-vectors.json")
		for _, v := range vectors {
			f.Add([]byte(v.RawTransaction[1:]))
		}
	}
	f.Fuzz(func(t *testing.T, payload []byte) {
		var tx frameTx
		if rlp.DecodeBytes(payload, &tx) != nil {
			return
		}
		checkFrameTx(t, &tx)
	})
}

// FuzzReceipt compares the hashing code above with the naive implementation, for any
// receipt that can be decoded.
func FuzzReceipt(f *testing.F) {
	var vectors []receiptVector
	readVectors(f, &vectors, "eip-8141", "receipt-vectors.json")
	for _, topics := range []int{0, 1, 4, 5} {
		receipt := vectors[0].receipt()
		receipt.FrameReceipts[1].Logs[0].Topics = make([]common.Hash, topics)
		enc, err := rlp.EncodeToBytes(receipt)
		if err != nil {
			f.Fatal(err)
		}
		f.Add(enc)
	}
	f.Fuzz(func(t *testing.T, enc []byte) {
		var receipt frameTxReceipt
		if rlp.DecodeBytes(enc, &receipt) != nil {
			return
		}
		want, refErr := refRoot(receiptType, receipt.reference())
		compareRoots(t, receipt.value(), want, refErr)
	})
}

// The field fuzzers start on either side of chunk, block and progressive tree
// boundaries, and at the proof size of the mixed-signatures vector.
var frameDataSizes = []int{0, 39, 40, 41, 80, 81, 200, 201, 2560, 2561, 3400, 3401, 6772}

// roundTripFrame rebuilds the enclosing RLP lengths after a field changes.
func roundTripFrame[T any](t *testing.T, value *T) *T {
	t.Helper()
	enc, err := rlp.EncodeToBytes(value)
	if err != nil {
		t.Fatal(err)
	}
	var decoded T
	if err := rlp.DecodeBytes(enc, &decoded); err != nil {
		t.Fatal(err)
	}
	return &decoded
}

// FuzzFrameTxFields varies one of two proofs, its claim and the data of a
// non-proof frame without relying on a mutation to preserve the wire format.
func FuzzFrameTxFields(f *testing.F) {
	var vectors []frameTxVector
	readVectors(f, &vectors, "eip-8141", "transaction-hash-vectors.json")
	for _, size := range frameDataSizes {
		f.Add(seq(size), uint8(8), uint8(8), uint8(0))
	}
	f.Add([]byte{1}, uint8(0), uint8(32), uint8(1))
	f.Fuzz(func(t *testing.T, data []byte, key, msg, change uint8) {
		if len(data) > 1<<14 {
			t.Skip("too slow")
		}
		tx := vectors[2].decode(t) // mixed
		k, m := 32+key%33, 32+msg%33
		claim := make([]byte, 2+int(k)+int(m), 2+int(k)+int(m)+len(data))
		claim[0], claim[1] = k, m
		copy(claim[2:], data)
		claim[2] |= 1
		tx.Frames[0].Data = append(claim, data...)
		for i := range tx.Frames {
			if tx.Frames[i].Mode != modeProof {
				tx.Frames[i].Data = data
				break
			}
		}
		switch change % 16 {
		case 1:
			claim[0] = 31
		case 2:
			clear(claim[2 : 2+k])
		case 3:
			tx.Frames[0].Flags = 256
		}
		checkFrameTx(t, roundTripFrame(t, tx))
	})
}

// FuzzReceiptFields varies the status, topic count and log data of a receipt.
func FuzzReceiptFields(f *testing.F) {
	var vectors []receiptVector
	readVectors(f, &vectors, "eip-8141", "receipt-vectors.json")
	for _, size := range frameDataSizes {
		f.Add(seq(size), uint8(4), uint16(1))
	}
	f.Add([]byte{1}, uint8(5), uint16(1))
	f.Fuzz(func(t *testing.T, data []byte, topics uint8, status uint16) {
		if len(data) > 1<<14 {
			t.Skip("too slow")
		}
		receipt := vectors[0].receipt()
		frame := &receipt.FrameReceipts[1]
		frame.Status = uint64(status % 257)
		log := frame.Logs[0]
		log.Data = data
		log.Topics = make([]common.Hash, topics%6)
		for i := range log.Topics {
			log.Topics[i][0] = byte(i + 1)
		}
		receipt = roundTripFrame(t, receipt)
		want, refErr := refRoot(receiptType, receipt.reference())
		compareRoots(t, receipt.value(), want, refErr)
	})
}

// TestFrameTxMisfits checks that a transaction or receipt with a value that does not
// fit the types of EIP-8141 has no root. All of these can be decoded, so they can
// arrive from the network.
func TestFrameTxMisfits(t *testing.T) {
	var vectors []frameTxVector
	readVectors(t, &vectors, "eip-8141", "transaction-hash-vectors.json")
	mixed := vectors[2]

	large := new(uint256.Int).Lsh(uint256.NewInt(1), 128)
	for _, test := range []struct {
		name    string
		corrupt func(*frameTx)
		want    error
	}{
		{"mode", func(tx *frameTx) { tx.Frames[2].Mode = 256 }, ssz2.ErrRange},
		{"flags", func(tx *frameTx) { tx.Frames[2].Flags = 256 }, ssz2.ErrRange},
		{"max fee", func(tx *frameTx) { tx.Fees.MaxFee = large }, ssz2.ErrRange},
		{"max priority fee", func(tx *frameTx) { tx.Fees.MaxPriorityFeePerGas = large }, ssz2.ErrRange},
		{"no claim", func(tx *frameTx) { tx.Frames[0].Data = nil }, ssz2.ErrNoValue},
		{"short claim", func(tx *frameTx) { tx.Frames[0].Data = tx.Frames[0].Data[:65] }, ssz2.ErrNoValue},
	} {
		tx := mixed.decode(t)
		test.corrupt(tx)
		if root, err := tx.transaction().Root(); !errors.Is(err, test.want) || root != (ssz2.Root{}) {
			t.Errorf("%s: transaction has root %x, %v, want error %v", test.name, root, err, test.want)
		}
		if hash, err := ssz2.SigHash(tx.payload(), domainFrameTx); !errors.Is(err, test.want) || hash != (ssz2.Root{}) {
			t.Errorf("%s: transaction has signature hash %x, %v, want error %v", test.name, hash, err, test.want)
		}
	}

	var receipts []receiptVector
	readVectors(t, &receipts, "eip-8141", "receipt-vectors.json")
	for _, test := range []struct {
		name    string
		corrupt func(*frameTxReceipt)
		want    error
	}{
		{"status", func(r *frameTxReceipt) { r.FrameReceipts[3].Status = 256 }, ssz2.ErrRange},
		{"topics", func(r *frameTxReceipt) { r.FrameReceipts[1].Logs[0].Topics = make([]common.Hash, 5) }, ssz2.ErrLimit},
		{"nil log", func(r *frameTxReceipt) { r.FrameReceipts[1].Logs[0] = nil }, ssz2.ErrNoValue},
	} {
		r := receipts[0].receipt()
		test.corrupt(r)
		if root, err := r.value().Root(); !errors.Is(err, test.want) || root != (ssz2.Root{}) {
			t.Errorf("%s: receipt has root %x, %v, want error %v", test.name, root, err, test.want)
		}
	}
}
