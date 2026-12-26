import FvSsz2.Spec.Ssz

/-!
The expected values of the "Test Cases" of EIP-8526 that `tests/Eip8526Vectors.lean` does not have:
the chunks and inner nodes of its tables, from the functions of the specification. Then the two test
cases of EIP-6493, and a check that a wrong expectation is noticed.
-/

open FvSsz2.Spec
open EthLib.Serialization.Ssz (subtreeRoot padded)

def hexOf (b : Bytes) : String :=
  String.join (b.map fun x =>
    let d := Nat.toDigits 16 x.toNat
    String.ofList (if d.length = 1 then '0' :: d else d))

def showOpt (b : Option Bytes) : String := (b.map hexOf).getD "error"

/-- The node at depth `d` and index `i` of the binary tree over the chunks. -/
def nodeAt (chunks : List Bytes) (levels i : Nat) : String :=
  hexOf (subtreeRoot hash levels fun j => padded zeroChunk chunks.toArray (i * 2 ^ levels + j))

-- b = B([1, 2, 3, 4, 5]): 4, 5, 6, 2, 3
def b := pack 16 [1, 2, 3, 4, 5]
#guard b.map hexOf = [
  "01000000000000000000000000000000020000000000000000000000000000000000000000000000",
  "03000000000000000000000000000000040000000000000000000000000000000000000000000000",
  "05000000000000000000000000000000000000000000000000000000000000000000000000000000"]
#guard nodeAt b 1 0 = "60db0ac6a32324a255268ade9b31709f6bcd38d7503e7309c88c50b34cbdeab67a1a3c838161c018"
#guard nodeAt b 1 1 = "a58d71c48309f90ac937faf3d1092a2b9d9ce3f010bddd10d65d3df5156fc7baa2f4fc36f00e707b"

-- d_one = D([bytes(range(80))]): 8, 4, 5, 2
def bytes80 := SszValue.sequence ((List.range 80).map .uint)
def dElem := hashTreeRoot (.vector (.basic .uint8) 80) bytes80
#guard showOpt dElem = "c2a11a26513bc86d6251bb14da1e7dd654e1072daa0bc8f06eadc4e6bf0d5a50ca54790545b0f2f9"
#guard nodeAt dElem.toList 1 0 = "f652ab994c9707224ffec7020c9e36c0045e0df76907bbafe60a1602759044128fa916a05fbbed0b"
#guard nodeAt dElem.toList 1 1 = "e23705e003f45d695b63c3e87ab8fdc8226b493e61c42df923cc0f03b553aaafeb3e73f6eebbc399"
#guard showOpt (merkleize dElem.toList (some 4)) = "eed27b52faed7a274e6499f63a0f641376832ebfdf7e85edde0c591fc28336d9b553aae9f2be4022"

-- f = F([1, 2, 3, 4, 5, 6]): 4, 5, 2
#guard (pack 8 [1, 2, 3, 4, 5, 6]).map hexOf = [
  "01000000000000000200000000000000030000000000000004000000000000000500000000000000",
  "06000000000000000000000000000000000000000000000000000000000000000000000000000000"]
#guard showOpt (merkleize (pack 8 [1, 2, 3, 4, 5, 6]) (some (chunkCountBasic 8 9))) =
  "e0ba061b2cfabf115e5dc6385ef6cb07a720bc9fd7392b7f27788183dacbd49b9ea9457368fe3adf"

-- h_bits: 4, 5, 2
def hBits := packBits ((List.range 577).map fun k => [0, 256, 320].contains k)
#guard hBits.map hexOf = [
  "01000000000000000000000000000000000000000000000000000000000000000100000000000000",
  "01000000000000000000000000000000000000000000000000000000000000000000000000000000"]
#guard showOpt (merkleize hBits (some (chunkCountBits 577))) =
  "1c5d47c0c5c84cad68e87016f81762da0cac30c9ef32c2f968a4a80ec5719f880596214245d5c919"

-- i_empty: 2
#guard hexOf (merkleizeProgressive (pack 32 [])) =
  "00000000000000000000000000000000000000000000000000000000000000000000000000000000"

-- square = Square(side=1, color=2): 4, 40, 41, 20, 10, 5, 2
def sq := placeFields [true, false, true] (pack 2 [1] ++ pack 1 [2])
#guard sq.map hexOf = [
  "01000000000000000000000000000000000000000000000000000000000000000000000000000000",
  "00000000000000000000000000000000000000000000000000000000000000000000000000000000",
  "02000000000000000000000000000000000000000000000000000000000000000000000000000000"]
#guard nodeAt (sq.drop 1) 1 0 = "681238541dea88254c6b92669f79924b8358ad7e19d3dc39ee78459609a93dd3e93debaa312bd51f"
#guard showOpt (merkleize (sq.drop 1) (some 4)) = "0521d489cd5df3fb34d6b41d26fe1b721b56b35785b1b6c3f09c03e5bb44e5d38dd6e83b51b93f03"
#guard ((merkleize (sq.drop 1) (some 4)).map fun s => hexOf (hash s zeroChunk)) =
  some "6ceb9ce653e9eaba3d3fc7a54975afcf9e45766d264c732346d65a3351d38be797489ce985d1fe34"
#guard hexOf (merkleizeProgressive sq) = "bc5cbde216cf7a2148b0e3d9833cfe51c25c262438898c3190a98f2482460673f18c13c7f93a062a"

-- k_some: 2 is the root of uint64(1), which the test file has.

-- EIP-6493, "Test Cases": ssz_object = Root('0x' + '11' * 40)
def object := hashTreeRoot (.vector (.basic .uint8) 40) (.sequence (List.replicate 40 (.uint 0x11)))
#guard object = some (List.replicate 40 0x11)
#guard hexOf (computeSigningHash (object.getD []) ([0x22, 0x33, 0x44, 0x55] ++ List.replicate 36 0x66)) =
  "540f60754e9ca8011d7e9a23beeac1be9f038f0563ed6d397152f56b95d86584f226a633970078b8"
#guard hexOf (computeSszSigHash (object.getD []) [0x22, 0x33, 0x44, 0x55]) =
  "179e83318fdbda5c9b724f81414a1b9fc9ebeba9ac1730f59872fe2c36ae1f2e0e87a57bcd958fc7"

/-- error: Expression
  decide (hexOf zeroChunk = "01")
did not evaluate to `true` -/
#guard_msgs in
#guard hexOf zeroChunk = "01"
