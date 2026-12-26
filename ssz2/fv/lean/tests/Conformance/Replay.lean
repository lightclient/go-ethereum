import tests.Conformance.Model

namespace FvSsz2.Conformance.Replay

open Lean
open FvSsz2.Model
open FvSsz2.Conformance.Model

def checkString (json : Json) (actual : String) : Result (Option String) := do
  let expected ← (← expectedField json).getStr?
  pure (difference expected actual)

def checkNat (json : Json) (actual : Nat) : Result (Option String) := do
  let expected ← (← expectedField json).getNat?
  pure (if expected = actual then none else some s!"expected {expected}, got {actual}")

def checkBool (json : Json) (actual : Bool) : Result (Option String) := do
  let expected ← (← expectedField json).getBool?
  pure (if expected = actual then none else some s!"expected {expected}, got {actual}")

def checkOptionStrings (json : Json) (actual : Option (List String)) : Result (Option String) := do
  let expected ← expectedField json
  match expected, actual with
  | .str "panic", none => pure none
  | .str "panic", some actual => pure (some s!"expected panic, got {String.intercalate " | " actual}")
  | .arr expected, some actual =>
    let expected ← expected.toList.mapM Json.getStr?
    pure (differenceMany expected actual)
  | .arr _, none => pure (some "expected successful states, got panic")
  | _, _ => throw "invalid expected state list"

partial def runTreeActions (tree : Tree Root) (actions : List Json) (states : List String) :
    Result (Option (List String)) := do
  match actions with
  | [] => pure (some states.reverse)
  | action :: actions =>
    let kind ← stringField action "action"
    let depth ← natField action "depth"
    if kind = "add" then
      let node ← rootField action "node"
      match tree.add rootEnv node depth with
      | none => pure none
      | some tree => runTreeActions tree actions (("add=" ++ renderTree tree) :: states)
    else if kind = "root" then
      match tree.root rootEnv depth with
      | none => pure none
      | some root =>
        runTreeActions tree actions (("root=" ++ hex root.toList ++ ";" ++ renderTree tree) :: states)
    else throw s!"unknown tree action {kind}"

def treeRun (json args : Json) : Result (Option String) := do
  let tree := Tree.new Root.zero (← natField args "size") (← boolField args "progressive")
  let actions ← arrayField args "actions"
  checkOptionStrings json (← runTreeActions tree actions.toList [])

def sequenceRun (json args : Json) : Result (Option String) := do
  let sequence ← newSequence (← stringField args "mode") (UInt8.ofNat (← natField args "kind"))
    (← uint64Field args "max")
  checkOptionStrings json (runSequence sequence (← valuesField args))

def selectedReaderHP (args : Json) : Result HashPairs := do
  let variant ← stringField args "variant"
  let enabled ← boolField args "avx2"
  if variant = "generic" then pure hashPairs
  else if variant = "avx2" then pure (hashPairsAvx2 enabled)
  else throw s!"unknown trace variant {variant}"

def makeUnion (args : Json) : Result (Option UnionType) := do
  let kind ← stringField args "kind"
  match kind with
  | "regular" => pure (NewUnion (← intField args "options") (← boolField args "has_none"))
  | "compatible" => pure (NewCompatibleUnion (← uint8sField args "selectors"))
  | "zero" => pure (some UnionType.zero)
  | _ => throw s!"unknown union descriptor {kind}"

def requireUnion (args : Json) : Result UnionType := do
  match ← makeUnion args with
  | some union => pure union
  | none => throw "union descriptor panicked during construction"

def rootArray (nodes : Option (Array Root)) : String :=
  match nodes with
  | none => "panic"
  | some nodes => renderNodes nodes

def replay (json : Json) : Result (Option String) := do
  let op ← stringField json "op"
  let args ← field json "args"
  match op with
  | "hash" =>
    checkString json (hex (Model.hash (← rootField args "left") (← rootField args "right")).toList)
  | "shake256" => checkString json (renderOptionRoot (Model.shake256 (← bytesField args "data")))
  | "zero_root" => checkString json (renderOptionRoot Model.zeroRoots[(← natField args "depth")]?)
  | "chunk_count" =>
    let actual := Model.chunkCount (← uint64Field args "n") (← uint64Field args "per")
    checkString json (renderOptionUInt64 actual)
  | "tree_depth" => checkNat json (Model.treeDepth (← uint64Field args "chunks"))
  | "mix_in" =>
    checkString json (hex (Model.mixIn (← rootField args "root") (← uint64Field args "n")).toList)
  | "hash_pairs_generic" =>
    checkString json (rootArray (Model.hashPairs (← nodesField args) (← natField args "n")))
  | "hash_pairs_avx2" =>
    checkString json (rootArray (Model.hashPairsAvx2 (← boolField args "avx2") (← nodesField args)
      (← natField args "n")))
  | "keccak_f1600x4" =>
    checkString json (renderLanes4 (Model.keccakF1600x4 (← parseLanes4 args) Model.roundConstants))
  | "tree_run" => treeRun json args
  | "reader_next" =>
    let reader ← readerField args
    let actual := reader.next (← rootField args "chunk")
    checkString json (match actual with
      | none => "panic"
      | some (reader, root) => renderReader reader root)
  | "reader_block_root" =>
    let reader ← readerField args
    let hp ← selectedReaderHP args
    let actual := reader.blockRoot hp (← natField args "n") (← natField args "depth")
    checkString json (match actual with
      | none => "panic"
      | some (reader, root) => renderReader reader root)
  | "reader_binary_root" =>
    let reader ← readerField args
    let hp ← selectedReaderHP args
    let actual := reader.binaryRoot hp (← uint64Field args "n") (← natField args "depth")
    checkString json (match actual with
      | none => "panic"
      | some (reader, root) => renderReader reader root)
  | "reader_progressive_root" =>
    let reader ← readerField args
    let hp ← selectedReaderHP args
    let actual := reader.progressiveRoot hp (← uint64Field args "n") (← natField args "depth")
    checkString json (match actual with
      | none => "panic"
      | some (reader, root) => renderReader reader root)
  | "basic" =>
    checkString json (renderValue (Model.basic (UInt8.ofNat (← natField args "kind")) (← uint64Field args "x")))
  | "uint128" =>
    let words ← parseWords args
    let input := if ← boolField args "nil" then none else some words
    checkString json (renderValue (Model.Uint128 input))
  | "uint256" =>
    let words ← parseWords args
    let input := if ← boolField args "nil" then none else some words
    checkString json (renderValue (Model.Uint256 input))
  | "total_len" =>
    let lengths ← natsField args "lengths"
    let parts := lengths.map fun length => List.replicate length (0 : UInt8)
    checkString json (renderTotal (Model.totalLen (← uint64Field args "limit") parts))
  | "check_bits" =>
    checkString json (renderCheckBits (Model.checkBits (← uint64Field args "length") (← bytesField args "bits")))
  | "byte_vector" =>
    checkString json (renderOptionValue (Model.ByteVector (hashPairsAvx2 (← boolField args "avx2"))
      (← uint64Field args "length") (← bytesField args "bits")))
  | "byte_list" =>
    checkString json (renderOptionValue (Model.ByteList (hashPairsAvx2 (← boolField args "avx2"))
      (← uint64Field args "limit") (← bytesListsField args "parts")))
  | "progressive_byte_list" =>
    checkString json (renderOptionValue (Model.ProgressiveByteList
      (hashPairsAvx2 (← boolField args "avx2")) (← bytesListsField args "parts")))
  | "bitvector" =>
    checkString json (renderOptionValue (Model.Bitvector (hashPairsAvx2 (← boolField args "avx2"))
      (← uint64Field args "length") (← bytesField args "bits")))
  | "bitlist" =>
    checkString json (renderOptionValue (Model.Bitlist (hashPairsAvx2 (← boolField args "avx2"))
      (← uint64Field args "limit") (← uint64Field args "length") (← bytesField args "bits")))
  | "progressive_bitlist" =>
    checkString json (renderOptionValue (Model.ProgressiveBitlist
      (hashPairsAvx2 (← boolField args "avx2")) (← uint64Field args "length") (← bytesField args "bits")))
  | "container" => checkString json (renderOptionValue (Model.Container (← valuesField args)))
  | "new_progressive" =>
    checkString json (renderOptionProgressive (Model.NewProgressiveContainer (← bytesField args "active")))
  | "progressive_value" =>
    let fields ← valuesField args
    let container ← if ← boolField args "zero" then pure (some ⟨Root.zero, 0, 0⟩)
      else pure (Model.NewProgressiveContainer (← bytesField args "active"))
    checkString json (renderOptionValue (container.bind fun container => container.Value fields))
  | "new_union" =>
    checkString json (renderOptionUnion (Model.NewUnion (← intField args "options") (← boolField args "has_none")))
  | "new_compatible" =>
    checkString json (renderOptionUnion (Model.NewCompatibleUnion (← uint8sField args "selectors")))
  | "union_has" => checkBool json ((← requireUnion args).has (← uint64Field args "selector"))
  | "union_value" =>
    checkString json (renderValue ((← requireUnion args).Value (← uint64Field args "selector") (← valueField args)))
  | "union_none" => checkString json (renderValue (← requireUnion args).None)
  | "sequence_run" => sequenceRun json args
  | "signing_hash" =>
    checkString json (renderRootError (Model.SigningHash (← valueField args) (← rootField args "domain")))
  | "sig_hash" =>
    checkString json (renderRootError (Model.SigHash (← valueField args) (← domainTypeField args)))
  | _ => throw s!"unknown trace operation {op}"

end FvSsz2.Conformance.Replay
