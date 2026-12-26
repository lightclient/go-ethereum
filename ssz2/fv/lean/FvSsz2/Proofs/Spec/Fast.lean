import FvSsz2.Spec.Ssz
import EthLib.Serialization.Proofs.Ssz.Flat.Walk

/-!
`hashTreeRoot` with virtual padding, proved equal to `Spec.hashTreeRoot`, so that types with large
limits can be evaluated: `subtreeRoot` computes all `2 ^ depth` leaves.
-/

open FvSsz2.Spec EthLib.Serialization.Ssz

namespace FvSsz2.Proofs.SpecFast

def fastMerkleize (chunks : List Bytes) (limit : Option Nat) : Option Bytes :=
  let capacity := limit.getD chunks.length
  if capacity < chunks.length then none
  else some (merkleizeFlat hash zeroChunk (depthFor capacity) chunks)

theorem fastMerkleize_eq : fastMerkleize = @merkleize := by
  funext chunks limit
  have : paddedList zeroChunk chunks = padded zeroChunk chunks.toArray := by
    funext i; simp [paddedList, padded]
  simp only [fastMerkleize, merkleize, merkleizeFlat_eq, this]

mutual

/-- `Spec.merkleRoot`, line by line, over any function in the place of `merkleize`. -/
def genRoot (mk : List Bytes → Option Nat → Option Bytes) : SszType → SszValue → Option Bytes
  | .basic b, value => (basicValue b value).bind fun n => mk (pack b.size [n]) none
  | .vector (.basic b) length, .sequence elements =>
    if elements.length ≠ length then none
    else (basicValues b elements).bind fun ns => mk (pack b.size ns) none
  | .vector elem length, .sequence elements =>
    if elements.length ≠ length then none
    else (genElements mk elem elements).bind fun roots => mk roots none
  | .list (.basic b) limit, .sequence elements =>
    if limit < elements.length then none
    else (basicValues b elements).bind fun ns =>
      (mk (pack b.size ns) (some (chunkCountBasic b.size limit))).map
        fun root => mixInLength root elements.length
  | .list elem limit, .sequence elements =>
    if limit < elements.length then none
    else (genElements mk elem elements).bind fun roots =>
      (mk roots (some limit)).map fun root => mixInLength root elements.length
  | .progressiveList (.basic b), .sequence elements =>
    (basicValues b elements).map fun ns =>
      mixInLength (merkleizeProgressive (pack b.size ns)) elements.length
  | .progressiveList elem, .sequence elements =>
    (genElements mk elem elements).map fun roots =>
      mixInLength (merkleizeProgressive roots) elements.length
  | .bitvector length, .bits bits =>
    if bits.length ≠ length then none
    else mk (packBits bits) (some (chunkCountBits length))
  | .bitlist limit, .bits bits =>
    if limit < bits.length then none
    else (mk (packBits bits) (some (chunkCountBits limit))).map
      fun root => mixInLength root bits.length
  | .progressiveBitlist, .bits bits =>
    some (mixInLength (merkleizeProgressive (packBits bits)) bits.length)
  | .container types, .container fields =>
    (genFields mk types fields).bind fun roots => mk roots none
  | .progressiveContainer activeFields types, .container fields =>
    (genFields mk types fields).bind fun roots =>
      mixInActiveFields (merkleizeProgressive (placeFields activeFields roots)) activeFields
  | .union options, .union selector none =>
    match options.head? with
    | some none => if selector = 0 then some (mixInSelector zeroChunk 0) else none
    | _ => none
  | .union options, .union selector (some value) =>
    match options[selector]? with
    | some (some option) => (genRoot mk option value).map fun root => mixInSelector root selector
    | _ => none
  | .compatibleUnion options, .union selector (some data) =>
    match options.lookup selector with
    | some option => (genRoot mk option data).map fun root => mixInSelector root selector
    | none => none
  | _, _ => none

def genElements (mk : List Bytes → Option Nat → Option Bytes) (elem : SszType) :
    List SszValue → Option (List Bytes)
  | [] => some []
  | value :: values =>
    (genRoot mk elem value).bind fun root =>
      (genElements mk elem values).map fun roots => root :: roots

def genFields (mk : List Bytes → Option Nat → Option Bytes) :
    List SszType → List SszValue → Option (List Bytes)
  | [], [] => some []
  | type :: types, value :: values =>
    (genRoot mk type value).bind fun root =>
      (genFields mk types values).map fun roots => root :: roots
  | _, _ => none

end

/-- With `merkleize` of the specification, it is `merkleRoot`. -/
theorem genRoot_eq (t : SszType) (v : SszValue) : genRoot @merkleize t v = merkleRoot t v := by
  apply merkleRoot.induct
    (motive_1 := fun t v => genRoot @merkleize t v = merkleRoot t v)
    (motive_2 := fun ts vs => genFields @merkleize ts vs = fieldRoots ts vs)
    (motive_3 := fun e vs => genElements @merkleize e vs = elementRoots e vs)
  all_goals intros
  all_goals first
    | simp_all [genRoot, genElements, genFields, merkleRoot, elementRoots, fieldRoots]; done
    | simp only [genRoot, merkleRoot, *]

/-- `hash_tree_root` of the specification, evaluated without computing the padding. -/
def fastHashTreeRoot (t : SszType) (v : SszValue) : Option Bytes :=
  if t.legal then genRoot fastMerkleize t v else none

theorem fastHashTreeRoot_eq (t : SszType) (v : SszValue) :
    fastHashTreeRoot t v = hashTreeRoot t v := by
  rw [fastHashTreeRoot, hashTreeRoot, fastMerkleize_eq, genRoot_eq]

end FvSsz2.Proofs.SpecFast
