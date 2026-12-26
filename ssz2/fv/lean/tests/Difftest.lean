import tests.Conformance.Replay

namespace FvSsz2.Conformance.Difftest

open Lean

def runFile (path : String) : IO (Nat × Nat) := do
  let lines ← IO.FS.lines path
  let mut cases := 0
  let mut failures := 0
  let mut first : List String := []
  for line in lines do
    if line.isEmpty then continue
    cases := cases + 1
    match Json.parse line with
    | .error message =>
      failures := failures + 1
      if first.length < 10 then first := first ++ [s!"line {cases}: JSON parse error: {message}"]
    | .ok json =>
      let name := (stringField json "id").toOption.getD "<unnamed>"
      match Replay.replay json with
      | .error message =>
        failures := failures + 1
        if first.length < 10 then first := first ++ [s!"{name}: {message}"]
      | .ok none => pure ()
      | .ok (some message) =>
        failures := failures + 1
        if first.length < 10 then first := first ++ [s!"{name}: {message}"]
  IO.println s!"{path}: {cases} cases, {failures} failures"
  for message in first do IO.println s!"  {message}"
  return (cases, failures)

end FvSsz2.Conformance.Difftest

def main (args : List String) : IO Unit := do
  if args.isEmpty then
    IO.eprintln "usage: difftest TRACES.jsonl..."
    IO.Process.exit 2
  let mut cases := 0
  let mut failures := 0
  for path in args do
    let (fileCases, fileFailures) ← FvSsz2.Conformance.Difftest.runFile path
    cases := cases + fileCases
    failures := failures + fileFailures
  IO.println s!"difftest total: {cases} cases, {failures} failures"
  if failures ≠ 0 then IO.Process.exit 1
