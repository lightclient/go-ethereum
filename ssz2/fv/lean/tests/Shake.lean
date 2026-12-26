import FvSsz2.Spec.Hash
import tests.Conformance.Json

namespace FvSsz2.Conformance.Shake

open Lean

def checkVector (json : Json) : Result (Option String) := do
  let message ← bytesField json "msg"
  let expected ← bytesField json "root"
  let outputLength ← natField json "outlen"
  let kind ← stringField json "kind"
  let actual ←
    if kind = "ethlib" then
      pure (EthLib.Cryptography.Hash.Keccak.shake256 ⟨message.toArray⟩ outputLength).data.toList
    else if kind = "spec" then
      if outputLength = 40 then pure (Spec.shake256_320 message)
      else throw "Spec.shake256_320 vector has an output length other than 40"
    else throw s!"unknown SHAKE vector kind {kind}"
  pure (difference (hex expected) (hex actual))

def runFile (path : String) : IO (Nat × Nat) := do
  let lines ← IO.FS.lines path
  let mut cases := 0
  let mut failures := 0
  let mut first : List String := []
  for line in lines do
    if line.isEmpty then continue
    cases := cases + 1
    let outcome := Json.parse line |>.bind checkVector
    let name := match Json.parse line with
      | .ok json => (stringField json "id").toOption.getD "<unnamed>"
      | .error _ => "<invalid JSON>"
    match outcome with
    | .error message =>
      failures := failures + 1
      if first.length < 5 then first := first ++ [s!"{name}: {message}"]
    | .ok none => pure ()
    | .ok (some message) =>
      failures := failures + 1
      if first.length < 5 then first := first ++ [s!"{name}: {message}"]
  IO.println s!"{path}: {cases} cases, {failures} failures"
  for message in first do IO.println s!"  {message}"
  return (cases, failures)

end FvSsz2.Conformance.Shake

def main (args : List String) : IO Unit := do
  if args.isEmpty then
    IO.eprintln "usage: shake VECTORS.jsonl..."
    IO.Process.exit 2
  let mut cases := 0
  let mut failures := 0
  for path in args do
    let (fileCases, fileFailures) ← FvSsz2.Conformance.Shake.runFile path
    cases := cases + fileCases
    failures := failures + fileFailures
  IO.println s!"shake total: {cases} cases, {failures} failures"
  if failures ≠ 0 then IO.Process.exit 1
