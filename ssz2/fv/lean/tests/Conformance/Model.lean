import FvSsz2.Model.Value
import tests.Conformance.Json

namespace FvSsz2.Conformance.Model

open Lean
open FvSsz2.Model

def errName : Option Err → String
  | none => "nil"
  | some .range => "range"
  | some .length => "length"
  | some .limit => "limit"
  | some .elementType => "elementType"
  | some .selector => "selector"
  | some .illegalType => "illegalType"
  | some .noValue => "noValue"

def parseErr : String → Result (Option Err)
  | "nil" => pure none
  | "range" => pure (some .range)
  | "length" => pure (some .length)
  | "limit" => pure (some .limit)
  | "elementType" => pure (some .elementType)
  | "selector" => pure (some .selector)
  | "illegalType" => pure (some .illegalType)
  | "noValue" => pure (some .noValue)
  | text => throw s!"unknown error {text}"

def renderValue (value : Value) : String :=
  s!"{value.kind.toNat}:{hex value.root.toList}:{errName value.err}"

def parseValueText (text : String) : Result Value := do
  match text.splitOn ":" with
  | [kind, root, err] =>
    let kind ← require "invalid value kind" kind.toNat?
    return ⟨← rootOfBytes (← unhex root), UInt8.ofNat kind, ← parseErr err⟩
  | _ => throw "invalid encoded value"

def valuesField (json : Json) (name : String := "values") : Result (List Value) := do
  let values ← stringsField json name
  values.mapM parseValueText

def valueField (json : Json) (name : String := "value") : Result Value :=
  parseValueText =<< stringField json name

def renderOptionValue : Option Value → String
  | none => "panic"
  | some value => renderValue value

def renderOptionRoot : Option Root → String
  | none => "panic"
  | some root => hex root.toList

def renderOptionUInt64 : Option UInt64 → String
  | none => "panic"
  | some value => toString value.toNat

def renderTree (tree : Tree Root) : String :=
  let live := (List.range tree.nodes).map fun i => hex (tree.stack.getD i Root.zero).toList
  String.intercalate "|" [toString tree.stack.size, boolString tree.progressive, toString tree.depth,
    toString tree.count.toNat, toString tree.nodes, comma live]

def renderReader (reader : Reader) (root : Root) : String :=
  s!"{reader.index}:{reader.offset}:{hex root.toList}"

def readerField (json : Json) : Result Reader := do
  return ⟨← bytesListsField json "parts", ← natField json "index", ← natField json "offset"⟩

def renderProgressive (container : ProgressiveContainer) : String :=
  s!"{hex container.active.toList}:{container.length}:{container.fields}"

def renderUnion (union : UnionType) : String :=
  s!"{union.options[0].toNat}:{union.options[1].toNat}:{boolString union.hasNone}"

def renderSequence (sequence : Sequence) : String :=
  String.intercalate "|" [toString sequence.kind.toNat, boolString sequence.vector,
    toString sequence.max.toNat, toString sequence.count.toNat, errName sequence.err,
    hex sequence.chunk.toList, toString sequence.used, renderTree sequence.tree]

def newSequence (mode : String) (kind : Kind) (max : UInt64) : Result Sequence :=
  match mode with
  | "vector" => pure (NewVector kind max)
  | "list" => pure (NewList kind max)
  | "progressive" => pure (NewProgressiveList kind)
  | _ => throw s!"unknown sequence mode {mode}"

partial def sequenceStates (sequence : Sequence) : List Value → List String →
    Option (Sequence × List String)
  | [], states => some (sequence, states.reverse)
  | value :: values, states =>
    match sequence.Append value with
    | none => none
    | some sequence => sequenceStates sequence values (renderSequence sequence :: states)

def runSequence (sequence : Sequence) (values : List Value) : Option (List String) := do
  let (sequence, states) ← sequenceStates sequence values []
  let value ← sequence.Value
  pure (states ++ ["value=" ++ renderValue value])

def nodesField (json : Json) (name : String := "nodes") : Result (Array Root) := do
  let nodes ← arrayField json name
  return (← nodes.toList.mapM fun node => rootOfBytes =<< unhex =<< node.getStr?).toArray

def renderNodes (nodes : Array Root) : String :=
  comma (nodes.toList.map fun node => hex node.toList)

def parseWords (json : Json) : Result (Vector UInt64 4) := do
  let words ← uint64sField json "words"
  if words.length = 4 then pure (Vector.ofFn fun i => words.getD i.val 0)
  else throw "uint256 input must contain four words"

def parseLanes4 (json : Json) : Result Lanes4 := do
  let lanes ← natsField json "lanes"
  if lanes.length = 100 then
    pure (Vector.ofFn fun i => Vector.ofFn fun j => UInt64.ofNat (lanes.getD (4 * i.val + j.val) 0))
  else throw "keccakF1600x4 input must contain 100 lanes"

def renderLanes4 (lanes : Lanes4) : String :=
  comma (lanes.toList.flatMap fun lane => lane.toList.map fun word => toString word.toNat)

def domainTypeField (json : Json) : Result DomainType := do
  let bytes ← bytesField json "domain_type"
  if bytes.length = 4 then pure (Vector.ofFn fun i => bytes.getD i.val 0)
  else throw "a domain type must contain four bytes"

def renderRootError : Option (Root × Option Err) → String
  | none => "panic"
  | some (root, err) => s!"{hex root.toList}:{errName err}"

def renderTotal (result : UInt64 × Option Err) : String :=
  s!"{result.1.toNat}:{errName result.2}"

def renderCheckBits : Option (Option Err) → String
  | none => "panic"
  | some err => errName err

def renderOptionProgressive : Option ProgressiveContainer → String
  | none => "panic"
  | some container => renderProgressive container

def renderOptionUnion : Option UnionType → String
  | none => "panic"
  | some union => renderUnion union

end FvSsz2.Conformance.Model
