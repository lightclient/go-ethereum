import FvSsz2.Spec.Ssz

/-!
The test cases of EIP-8526, section "Test Cases", evaluated on the specification.

They are checked by the compiled evaluator (`#guard`), not by the kernel: they are tests of the
transcription, not theorems.
-/

open FvSsz2.Spec

namespace FvSsz2.Tests

def hex (b : Bytes) : String :=
  String.join (b.map fun x =>
    let d := Nat.toDigits 16 x.toNat
    String.ofList (if d.length = 1 then '0' :: d else d))

def root (t : SszType) (v : SszValue) : String :=
  match hashTreeRoot t v with
  | some r => hex r
  | none => "error"

def u (size : Nat) : SszType := .basic (match size with | 1 => .uint8 | 2 => .uint16 | 4 => .uint32 | 8 => .uint64 | 16 => .uint128 | _ => .uint256)
def nums (ns : List Nat) : SszValue := .sequence (ns.map .uint)
def bitsAt (set : List Nat) (n : Nat) : SszValue := .bits ((List.range n).map fun k => set.contains k)

def A := SszType.vector (u 8) 6
def B := SszType.vector (u 16) 5
def C := SszType.bitvector 577
def D := SszType.list (.vector (u 1) 80) 4
def E := SszType.container [u 8]
def F := SszType.list (u 8) 9
def G := SszType.vector (u 32) 3
def H := SszType.bitlist 577
def I := SszType.progressiveList (u 32)
def J := SszType.progressiveBitlist
def Square := SszType.progressiveContainer [true, false, true] [u 2, u 1]
def Circle := SszType.progressiveContainer [false, true, true] [u 2, u 1]
def K := SszType.union [none, some (u 8)]
def L := SszType.compatibleUnion [(1, Square), (2, Circle)]

def square : SszValue := .container [.uint 1, .uint 2]

#guard root B (nums [1, 2, 3, 4, 5]) = "4b8d49e8c364fec34f884a018c1886fe97eaac0fb68f4c50df9c88c82d17dfb12c08c90ec5841ebd"
#guard root D (.sequence [nums (List.range 80)]) = "e469c66c2c0dcc9cc80c6b9a93db9e4c2282ff2fb3d6a34b9a33a2c96ca2173bff0fbfadeb8b788f"
#guard root E (.container [.uint 1]) = "01000000000000000000000000000000000000000000000000000000000000000000000000000000"
#guard root F (nums [1, 2, 3, 4, 5, 6]) = "3d39c44e3a67974c80711572ac457d9f7d532265ab549436105113033d541d9bf76a1c3f66360930"
#guard root H (bitsAt [0, 256, 320] 577) = "840c79dc9ee4c2a963c24fe0df9959599487d60d8a4f8c6534d5bef8cf0401650438609c60d67460"
#guard root I (nums []) = "e23705e003f45d695b63c3e87ab8fdc8226b493e61c42df923cc0f03b553aaafeb3e73f6eebbc399"
#guard root Square square = "cdc2e51953ba909eea00328a4d870707b5c3407ed33dd0a58759d0a406661e5379b4738d67c44ed4"
#guard root K (.union 0 none) = "e23705e003f45d695b63c3e87ab8fdc8226b493e61c42df923cc0f03b553aaafeb3e73f6eebbc399"
#guard root K (.union 1 (some (.uint 1))) = "b516c8f362fc2f816a36b40a83184f675ae33b261f60199c5a04fac7a85b858be6f45d22bfbb4b69"
#guard root (u 8) (.uint 1) = "01000000000000000000000000000000000000000000000000000000000000000000000000000000"

-- "The roots of further values"
#guard root A (nums [1, 2, 3, 4, 5, 6]) = "e0ba061b2cfabf115e5dc6385ef6cb07a720bc9fd7392b7f27788183dacbd49b9ea9457368fe3adf"
#guard root C (bitsAt [0, 256, 320] 577) = "1c5d47c0c5c84cad68e87016f81762da0cac30c9ef32c2f968a4a80ec5719f880596214245d5c919"
#guard root D (.sequence []) = "5aa47a6cc1181945fb9ccec08782030cbd1d85469edb636cd2bbe12228769246ad827dd3bf024749"
#guard root G (nums [1, 2, 3]) = "b9de43be23ea0b4056026192fd00b00f2399193bcbf9c72c2aec006b80cbf7a266015fbb2c74182f"
#guard root H (.bits []) = "95f95044f85bd866b2acad61852750b5bfe39fc298cc9367189df221e54a13b72ee52b412c4003c3"
#guard root I (nums [1, 2, 3, 4, 5, 6]) = "5059cc77c3f7eeb15ee0a4233082ebafdfda9cf3415f135e7ed6007c21afe21367ca7dc7219fd112"
#guard root J (.bits []) = "e23705e003f45d695b63c3e87ab8fdc8226b493e61c42df923cc0f03b553aaafeb3e73f6eebbc399"
#guard root J (bitsAt [0, 256, 320] 321) = "108b35c628beb68e3fc0f712c86a03cf654800bec2087ac7fcbd747fc79df2e110886cf01ae91cca"
#guard root L (.union 1 (some square)) = "3fd5b3d00199ccfb8dfbc4ab62cbf3e02dc57259676372adec3b43e2c007d1cce903d5ab95bb688c"

-- Intermediate nodes of the tables.
#guard hex (shake256_320 (List.replicate 80 0)) = "e23705e003f45d695b63c3e87ab8fdc8226b493e61c42df923cc0f03b553aaafeb3e73f6eebbc399"
#guard hex (shake256_320 ((List.range 80).map UInt8.ofNat)) = "c2a11a26513bc86d6251bb14da1e7dd654e1072daa0bc8f06eadc4e6bf0d5a50ca54790545b0f2f9"

end FvSsz2.Tests
