import Lean
import FvSsz2.Model.Avx2

namespace FvSsz2.Conformance

open Lean

abbrev Result := Except String

def require {α : Type} (message : String) : Option α → Result α
  | some value => pure value
  | none => throw message

def field (json : Json) (name : String) : Result Json := json.getObjVal? name
def stringField (json : Json) (name : String) : Result String := (field json name).bind Json.getStr?
def natField (json : Json) (name : String) : Result Nat := (field json name).bind Json.getNat?
def intField (json : Json) (name : String) : Result Int := (field json name).bind Json.getInt?
def boolField (json : Json) (name : String) : Result Bool := (field json name).bind Json.getBool?
def arrayField (json : Json) (name : String) : Result (Array Json) := (field json name).bind Json.getArr?
def expectedField (json : Json) : Result Json := field json "expected"

def uint64Field (json : Json) (name : String) : Result UInt64 :=
  UInt64.ofNat <$> natField json name

def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

def hexNibble (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + n - 10)

def hex (bytes : List UInt8) : String :=
  String.ofList <| bytes.flatMap fun byte =>
    [hexNibble (byte.toNat / 16), hexNibble (byte.toNat % 16)]

def unhex (text : String) : Result (List UInt8) := do
  let chars := text.toList
  let chars := if chars.take 2 = ['0', 'x'] then chars.drop 2 else chars
  if chars.length % 2 ≠ 0 then throw "odd hexadecimal string"
  (List.range (chars.length / 2)).mapM fun i => do
    let high ← require "invalid hexadecimal digit" (hexDigit? (chars.getD (2 * i) '0'))
    let low ← require "invalid hexadecimal digit" (hexDigit? (chars.getD (2 * i + 1) '0'))
    pure (UInt8.ofNat (16 * high + low))

def bytesField (json : Json) (name : String) : Result (List UInt8) :=
  unhex =<< stringField json name

def byteArrayField (json : Json) (name : String) : Result ByteArray :=
  (fun bytes => ⟨bytes.toArray⟩) <$> bytesField json name

def rootOfBytes (bytes : List UInt8) : Result Model.Root :=
  if bytes.length = 40 then pure (Model.Root.ofList bytes) else throw "a root must contain 40 bytes"

def rootField (json : Json) (name : String) : Result Model.Root :=
  rootOfBytes =<< bytesField json name

def stringsField (json : Json) (name : String) : Result (List String) := do
  let values ← arrayField json name
  values.toList.mapM Json.getStr?

def bytesListsField (json : Json) (name : String) : Result (List (List UInt8)) := do
  let values ← arrayField json name
  let parsed ← values.mapM (fun value => value.getStr? >>= unhex)
  pure parsed.toList

def natsField (json : Json) (name : String) : Result (List Nat) := do
  let values ← arrayField json name
  values.toList.mapM Json.getNat?

def uint64sField (json : Json) (name : String) : Result (List UInt64) := do
  let values ← natsField json name
  pure (values.map UInt64.ofNat)

def uint8sField (json : Json) (name : String) : Result (List UInt8) := do
  let values ← natsField json name
  pure (values.map UInt8.ofNat)

def boolString (value : Bool) : String := if value then "true" else "false"

def comma (parts : List String) : String := String.intercalate "," parts

def difference (expected actual : String) : Option String :=
  if expected = actual then none else some s!"expected {expected}, got {actual}"

def differenceMany (expected actual : List String) : Option String :=
  if expected = actual then none
  else some s!"expected {String.intercalate " | " expected}, got {String.intercalate " | " actual}"

end FvSsz2.Conformance
