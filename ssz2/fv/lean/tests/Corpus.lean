import FvSsz2.Driver
import FvSsz2.Proofs.Spec.Fast
import tests.Conformance.Json

namespace FvSsz2.Conformance.Corpus

open Lean
open Spec
open EthLib.Serialization.Ssz (depthFor)

partial def parseType (json : Json) : Result SszType := do
  let kind ← stringField json "kind"
  match kind with
  | "uint" =>
    let bits ← natField json "bits"
    let basic ← match bits with
      | 8 => pure BasicType.uint8
      | 16 => pure BasicType.uint16
      | 32 => pure BasicType.uint32
      | 64 => pure BasicType.uint64
      | 128 => pure BasicType.uint128
      | 256 => pure BasicType.uint256
      | _ => throw s!"unknown uint width {bits}"
    return .basic basic
  | "boolean" => pure (.basic .boolean)
  | "vector" => return .vector (← parseType (← field json "elem")) (← natField json "length")
  | "list" => return .list (← parseType (← field json "elem")) (← natField json "limit")
  | "progressive_list" => return .progressiveList (← parseType (← field json "elem"))
  | "bitvector" => return .bitvector (← natField json "length")
  | "bitlist" => return .bitlist (← natField json "limit")
  | "progressive_bitlist" => pure .progressiveBitlist
  | "container" =>
    let fields ← arrayField json "fields"
    return .container (← fields.toList.mapM fun entry => parseType =<< field entry "type")
  | "progressive_container" =>
    let active ← natsField json "active_fields"
    let fields ← arrayField json "fields"
    return .progressiveContainer (active.map (· != 0))
      (← fields.toList.mapM fun entry => parseType =<< field entry "type")
  | "union" =>
    let options ← arrayField json "options"
    return .union (← options.toList.mapM fun option =>
      if option.isNull then pure none else some <$> parseType option)
  | "compatible_union" =>
    let options ← (← field json "options").getObj?
    let entries := options.foldl (init := []) fun entries selector option =>
      (selector, option) :: entries
    return .compatibleUnion (← entries.mapM fun (selector, option) => do
      let selector ← require "invalid compatible-union selector" selector.toNat?
      return (selector, ← parseType option))
  | _ => throw s!"unknown type kind {kind}"

partial def parseValue (descriptor : Json) (type : SszType) (json : Json) :
    Result SszValue := do
  match type with
  | .basic .boolean => return .boolean (← json.getBool?)
  | .basic _ =>
    let number ← json.getStr?
    return .uint (← require "invalid unsigned integer" number.toNat?)
  | .vector (.basic .uint8) _ | .list (.basic .uint8) _ |
    .progressiveList (.basic .uint8) =>
    let bytes ← unhex =<< json.getStr?
    return .sequence (bytes.map fun byte => .uint byte.toNat)
  | .vector elem _ | .list elem _ | .progressiveList elem =>
    let elementDescriptor ← field descriptor "elem"
    let elements ← json.getArr?
    return .sequence (← elements.toList.mapM (parseValue elementDescriptor elem))
  | .bitvector _ | .bitlist _ | .progressiveBitlist =>
    let bits ← json.getStr?
    return .bits (← bits.toList.mapM fun bit =>
      match bit with
      | '0' => pure false
      | '1' => pure true
      | _ => throw "a bitfield contains a character other than 0 or 1")
  | .container types | .progressiveContainer _ types =>
    let descriptors ← arrayField descriptor "fields"
    if descriptors.size ≠ types.length then throw "container descriptor has the wrong field count"
    let fields ← (types.zip descriptors.toList).mapM fun (fieldType, fieldDescriptor) => do
      let name ← stringField fieldDescriptor "name"
      parseValue (← field fieldDescriptor "type") fieldType (← field json name)
    return .container fields
  | .union options =>
    let selector ← natField json "selector"
    let contents ← field json "value"
    if contents.isNull then return .union selector none
    let option ← require "union selector is out of range" options[selector]?
    let optionType ← require "a union None option cannot hold a value" option
    let descriptors ← arrayField descriptor "options"
    let optionDescriptor ← require "union descriptor selector is out of range" descriptors[selector]?
    return .union selector (some (← parseValue optionDescriptor optionType contents))
  | .compatibleUnion options =>
    let selector ← natField json "selector"
    let contents ← field json "value"
    let optionType ← require "compatible-union selector is not present" (options.lookup selector)
    let descriptors ← field descriptor "options"
    let optionDescriptor ← field descriptors (toString selector)
    return .union selector (some (← parseValue optionDescriptor optionType contents))

/-- The fixed tree capacity whose full evaluation the specification performs for this value. -/
def declaredCapacity (type : SszType) : Nat :=
  match type with
  | .basic _ => 1
  | .vector (.basic basic) length => chunkCountBasic basic.size length
  | .vector _ length => length
  | .list (.basic basic) limit => chunkCountBasic basic.size limit
  | .list _ limit => limit
  | .bitvector length => chunkCountBits length
  | .bitlist limit => chunkCountBits limit
  | .container fields => fields.length
  | .progressiveContainer activeFields _ => activeFields.length
  | _ => 0

mutual

/-- The deepest non-progressive perfect tree that `Spec.hashTreeRoot` evaluates for a value. -/
partial def specDepth (type : SszType) (value : SszValue) : Nat :=
  let own := depthFor (declaredCapacity type)
  let below :=
    match type, value with
    | .vector elem _, .sequence values | .list elem _, .sequence values |
      .progressiveList elem, .sequence values => specDepthValues elem values
    | .container types, .container fields | .progressiveContainer _ types, .container fields =>
      specDepthFields types fields
    | .union options, .union selector (some contents) =>
      match options[selector]? with
      | some (some option) => specDepth option contents
      | _ => 0
    | .compatibleUnion options, .union selector (some contents) =>
      match options.lookup selector with
      | some option => specDepth option contents
      | none => 0
    | _, _ => 0
  max own below

partial def specDepthValues (elem : SszType) : List SszValue → Nat
  | [] => 0
  | value :: values => max (specDepth elem value) (specDepthValues elem values)

partial def specDepthFields : List SszType → List SszValue → Nat
  | [], _ => 0
  | _, [] => 0
  | type :: types, value :: values => max (specDepth type value) (specDepthFields types values)

end

def expectedRoot (json : Json) : Result (List UInt8) := do
  let root ← unhex =<< stringField json "root"
  if root.length = 40 then pure root else throw "an expected root must contain 40 bytes"

def modelFailure (label : String) (hp : Model.HashPairs) (type : SszType) (value : SszValue)
    (expected : List UInt8) : Option String :=
  match build hp type value with
  | none => some s!"{label}: model panicked"
  | some result =>
    if result.Err ≠ none then some s!"{label}: model returned {repr result.Err}"
    else if result.root.toList ≠ expected then
      some s!"{label}: expected {hex expected}, got {hex result.root.toList}"
    else none

def checkCase (json : Json) : Result (List String × Option String) := do
  let typeJson ← field json "type"
  let type ← parseType typeJson
  let value ← parseValue typeJson type (← field json "value")
  let expected ← expectedRoot json
  let depth := specDepth type value
  -- `Spec.hashTreeRoot` computes every leaf of a tree, padding included. Above depth 10 the
  -- specification is evaluated through `fastHashTreeRoot` only, which is proved equal to it
  -- (`Proofs.SpecFast.fastHashTreeRoot_eq`).
  let skipped := if depth > 10 then
      some s!"depth {depth}: Spec.hashTreeRoot through fastHashTreeRoot only"
    else none
  let specFailure :=
    if skipped.isSome then none else
      match Spec.hashTreeRoot type value with
      | none => some "Spec.hashTreeRoot returned none"
      | some actual =>
        if actual = expected then none
        else some s!"Spec.hashTreeRoot: expected {hex expected}, got {hex actual}"
  let fastFailure :=
    match Proofs.SpecFast.fastHashTreeRoot type value with
    | none => some "fastHashTreeRoot returned none"
    | some actual =>
      if actual = expected then none
      else some s!"fastHashTreeRoot: expected {hex expected}, got {hex actual}"
  let failures := [specFailure, fastFailure,
    modelFailure "hashPairs" Model.hashPairs type value expected,
    modelFailure "hashPairsAvx2(true)" (Model.hashPairsAvx2 true) type value expected].filterMap id
  return (failures, skipped)

def runFile (path : String) : IO (Nat × Nat × Nat) := do
  let parsed := Json.parse (← IO.FS.readFile path)
  match parsed with
  | .error message =>
    IO.eprintln s!"{path}: JSON parse error: {message}"
    return (0, 1, 0)
  | .ok json =>
    match (field json "cases").bind Json.getArr? with
    | .error message =>
      IO.eprintln s!"{path}: {message}"
      return (0, 1, 0)
    | .ok cases =>
      let mut failures := 0
      let mut skipped := 0
      let mut first : List String := []
      for entry in cases do
        let name := (stringField entry "name").toOption.getD "<unnamed>"
        match checkCase entry with
        | .error message =>
          failures := failures + 1
          if first.length < 5 then first := first ++ [s!"{name}: parse error: {message}"]
        | .ok (messages, skip) =>
          if skip.isSome then skipped := skipped + 1
          if !messages.isEmpty then
            failures := failures + 1
            if first.length < 5 then
              first := first ++ [s!"{name}: {String.intercalate "; " messages}"]
      IO.println s!"{path}: {cases.size} cases, {failures} failures, {skipped} with the specification through fastHashTreeRoot only"
      for message in first do IO.println s!"  {message}"
      (← IO.getStdout).flush
      return (cases.size, failures, skipped)

end FvSsz2.Conformance.Corpus

open FvSsz2.Conformance.Corpus

def main (args : List String) : IO Unit := do
  if args.isEmpty then
    IO.eprintln "usage: corpus CORPUS.json..."
    IO.Process.exit 2
  let mut cases := 0
  let mut failures := 0
  let mut skipped := 0
  for path in args do
    let (fileCases, fileFailures, fileSkipped) ← runFile path
    cases := cases + fileCases
    failures := failures + fileFailures
    skipped := skipped + fileSkipped
  IO.println s!"corpus total: {cases} cases, {failures} failures, {skipped} with the specification through fastHashTreeRoot only; both driver checks ran for every case"
  (← IO.getStdout).flush
  if failures ≠ 0 then IO.Process.exit 1
