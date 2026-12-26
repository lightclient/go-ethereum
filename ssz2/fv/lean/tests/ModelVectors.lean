import FvSsz2.Model.Value

/-!
The test cases of EIP-8526, section "Test Cases", evaluated on the models of the Go functions, used
the way a caller of package `ssz2` uses them. Tests of the transcription, not theorems.
-/

open FvSsz2.Model

namespace FvSsz2.Tests.Model

def hex (b : List UInt8) : String :=
  String.join (b.map fun x =>
    let d := Nat.toDigits 16 x.toNat
    String.ofList (if d.length = 1 then '0' :: d else d))

def render (v : Option Value) : String :=
  match v with
  | none => "panic"
  | some v => match v.Root with
    | (root, none) => hex root.toList
    | (_, some err) => s!"error {repr err}"

def appendAll (s : Sequence) (vs : List Value) : Option Sequence :=
  vs.foldlM (fun s v => s.Append v) s

def seqValue (s : Sequence) (vs : List Value) : Option Value :=
  (appendAll s vs).bind Sequence.Value

def u256 (n : Nat) : Value :=
  Uint256 (some #v[UInt64.ofNat n, UInt64.ofNat (n / 2 ^ 64), UInt64.ofNat (n / 2 ^ 128), UInt64.ofNat (n / 2 ^ 192)])
def u128 (n : Nat) : Value :=
  Uint128 (some #v[UInt64.ofNat n, UInt64.ofNat (n / 2 ^ 64), 0, 0])

def bitBytes (set : List Nat) (n : Nat) : List UInt8 :=
  (List.range ((n + 7) / 8)).map fun i =>
    UInt8.ofNat ((List.range 8).foldl (fun acc j => if set.contains (8 * i + j) then acc + 2 ^ j else acc) 0)

def ascii (s : String) : List UInt8 := s.toList.map fun c => UInt8.ofNat c.toNat

def square : Option Value :=
  (NewProgressiveContainer (ascii "101")).bind fun c => c.Value [Uint16 1, Uint8 2]

-- A = Vector[uint64, 6], B = Vector[uint128, 5], F = List[uint64, 9], G = Vector[uint256, 3]
#guard render (seqValue (NewVector kindUint64 6) ([1, 2, 3, 4, 5, 6].map Uint64)) = "e0ba061b2cfabf115e5dc6385ef6cb07a720bc9fd7392b7f27788183dacbd49b9ea9457368fe3adf"
#guard render (seqValue (NewVector kindUint128 5) ([1, 2, 3, 4, 5].map u128)) = "4b8d49e8c364fec34f884a018c1886fe97eaac0fb68f4c50df9c88c82d17dfb12c08c90ec5841ebd"
#guard render (seqValue (NewList kindUint64 9) ([1, 2, 3, 4, 5, 6].map Uint64)) = "3d39c44e3a67974c80711572ac457d9f7d532265ab549436105113033d541d9bf76a1c3f66360930"
#guard render (seqValue (NewVector kindUint256 3) ([1, 2, 3].map u256)) = "b9de43be23ea0b4056026192fd00b00f2399193bcbf9c72c2aec006b80cbf7a266015fbb2c74182f"
-- C = Bitvector[577], H = Bitlist[577], J = ProgressiveBitlist
#guard render (Bitvector hashPairs 577 (bitBytes [0, 256, 320] 577)) = "1c5d47c0c5c84cad68e87016f81762da0cac30c9ef32c2f968a4a80ec5719f880596214245d5c919"
#guard render (Bitlist hashPairs 577 577 (bitBytes [0, 256, 320] 577)) = "840c79dc9ee4c2a963c24fe0df9959599487d60d8a4f8c6534d5bef8cf0401650438609c60d67460"
#guard render (Bitlist hashPairs 577 0 []) = "95f95044f85bd866b2acad61852750b5bfe39fc298cc9367189df221e54a13b72ee52b412c4003c3"
#guard render (ProgressiveBitlist hashPairs 0 []) = "e23705e003f45d695b63c3e87ab8fdc8226b493e61c42df923cc0f03b553aaafeb3e73f6eebbc399"
#guard render (ProgressiveBitlist hashPairs 321 (bitBytes [0, 256, 320] 321)) = "108b35c628beb68e3fc0f712c86a03cf654800bec2087ac7fcbd747fc79df2e110886cf01ae91cca"
-- D = List[ByteVector[80], 4]
#guard render ((ByteVector hashPairs 80 ((List.range 80).map UInt8.ofNat)).bind fun e => seqValue (NewList kindComposite 4) [e]) = "e469c66c2c0dcc9cc80c6b9a93db9e4c2282ff2fb3d6a34b9a33a2c96ca2173bff0fbfadeb8b788f"
#guard render (seqValue (NewList kindComposite 4) []) = "5aa47a6cc1181945fb9ccec08782030cbd1d85469edb636cd2bbe12228769246ad827dd3bf024749"
-- E = Container(x: uint64)
#guard render (Container [Uint64 1]) = "01000000000000000000000000000000000000000000000000000000000000000000000000000000"
-- I = ProgressiveList[uint256]
#guard render (seqValue (NewProgressiveList kindUint256) []) = "e23705e003f45d695b63c3e87ab8fdc8226b493e61c42df923cc0f03b553aaafeb3e73f6eebbc399"
#guard render (seqValue (NewProgressiveList kindUint256) ([1, 2, 3, 4, 5, 6].map u256)) = "5059cc77c3f7eeb15ee0a4233082ebafdfda9cf3415f135e7ed6007c21afe21367ca7dc7219fd112"
-- Square, K = Union[None, uint64], L = CompatibleUnion({1: Square, 2: Circle})
#guard render square = "cdc2e51953ba909eea00328a4d870707b5c3407ed33dd0a58759d0a406661e5379b4738d67c44ed4"
#guard render ((NewUnion 2 true).map fun u => u.None) = "e23705e003f45d695b63c3e87ab8fdc8226b493e61c42df923cc0f03b553aaafeb3e73f6eebbc399"
#guard render ((NewUnion 2 true).map fun u => u.Value 1 (Uint64 1)) = "b516c8f362fc2f816a36b40a83184f675ae33b261f60199c5a04fac7a85b858be6f45d22bfbb4b69"
#guard render (square.bind fun sq => (NewCompatibleUnion [1, 2]).map fun u => u.Value 1 sq) = "3fd5b3d00199ccfb8dfbc4ab62cbf3e02dc57259676372adec3b43e2c007d1cce903d5ab95bb688c"
-- Errors.
#guard render (seqValue (NewList kindUint64 2) ([1, 2, 3].map Uint64)) = "error FvSsz2.Model.Err.limit"
#guard render (seqValue (NewVector kindUint64 2) [Uint64 1]) = "error FvSsz2.Model.Err.length"
#guard render (some (Uint8 256)) = "error FvSsz2.Model.Err.range"
-- A byte list of several parts, longer than a block of 64 chunks.
#guard render (ByteList hashPairs 100000 [(List.range 3000).map UInt8.ofNat, [], (List.range 77).map UInt8.ofNat]) =
  render (ByteList hashPairs 100000 [((List.range 3000) ++ (List.range 77)).map UInt8.ofNat])

end FvSsz2.Tests.Model
