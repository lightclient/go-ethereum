import FvSsz2.Proofs.Spec.Fast

open FvSsz2.Spec EthLib.Serialization.Ssz

/-!
Evaluates the specification on cases read from standard input, one per line, and prints one line
per case. The first word of a line says what to evaluate. Types and values are in prefix notation.
-/

namespace SpecEval

structure St where
  toks : Array String
  pos : Nat := 0

abbrev Parse := StateT St (Except String)

def next : Parse String := do
  let s ← get
  match s.toks[s.pos]? with
  | some t => set { s with pos := s.pos + 1 }; pure t
  | none => throw "end of line"

def nat : Parse Nat := do
  let t ← next
  match t.toNat? with
  | some n => pure n
  | none => throw s!"not a number: {t}"

def bitsOf (s : String) : List Bool :=
  if s == "-" then [] else s.toList.map (· == '1')

def nibble (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

def unhex (s : String) : Bytes :=
  let rec go : List Char → Bytes
    | a :: b :: r => UInt8.ofNat (16 * nibble a + nibble b) :: go r
    | _ => []
  if s == "-" then [] else go s.toList

def hexDigit (n : Nat) : Char := "0123456789abcdef".toList.getD n '?'

def hex (b : Bytes) : String :=
  if b.isEmpty then "-"
  else String.ofList (b.flatMap fun x => [hexDigit (x.toNat / 16), hexDigit (x.toNat % 16)])

def many {α : Type} (n : Nat) (p : Parse α) : Parse (List α) := do
  let mut out := #[]
  for _ in [0:n] do
    out := out.push (← p)
  pure out.toList

partial def typ : Parse SszType := do
  match ← next with
  | "bool" => pure (.basic .boolean)
  | "u8" => pure (.basic .uint8)
  | "u16" => pure (.basic .uint16)
  | "u32" => pure (.basic .uint32)
  | "u64" => pure (.basic .uint64)
  | "u128" => pure (.basic .uint128)
  | "u256" => pure (.basic .uint256)
  | "vec" => let n ← nat; let e ← typ; pure (.vector e n)
  | "list" => let n ← nat; let e ← typ; pure (.list e n)
  | "plist" => let e ← typ; pure (.progressiveList e)
  | "bv" => let n ← nat; pure (.bitvector n)
  | "bl" => let n ← nat; pure (.bitlist n)
  | "pbl" => pure .progressiveBitlist
  | "con" => let n ← nat; let fs ← many n typ; pure (.container fs)
  | "pcon" =>
    let a ← next
    let n ← nat
    let fs ← many n typ
    pure (.progressiveContainer (bitsOf a) fs)
  | "un" =>
    let n ← nat
    let os ← many n do
      match ← next with
      | "none" => pure none
      | "some" => let t ← typ; pure (some t)
      | w => throw s!"option: {w}"
    pure (.union os)
  | "cu" =>
    let n ← nat
    let os ← many n do
      let s ← nat
      let t ← typ
      pure (s, t)
    pure (.compatibleUnion os)
  | w => throw s!"type: {w}"

partial def val : Parse SszValue := do
  match ← next with
  | "t" => pure (.boolean true)
  | "f" => pure (.boolean false)
  | "n" => let n ← nat; pure (.uint n)
  | "x" => let h ← next; pure (.sequence ((unhex h).map fun b => .uint b.toNat))
  | "s" => let n ← nat; let vs ← many n val; pure (.sequence vs)
  | "b" => let s ← next; pure (.bits (bitsOf s))
  | "c" => let n ← nat; let vs ← many n val; pure (.container vs)
  | "U" =>
    let s ← nat
    match ← next with
    | "none" => pure (.union s none)
    | "some" => let v ← val; pure (.union s (some v))
    | w => throw s!"union value: {w}"
  | w => throw s!"value: {w}"

def showRoot : Option Bytes → String
  | none => "none"
  | some r => hex r

def chunksOf : Parse (List Bytes) := do
  let n ← nat
  many n (do let h ← next; pure (unhex h))

def eval : Parse String := do
  match ← next with
  | "htr" =>
    let t ← typ
    let v ← val
    pure s!"{t.legal} {showRoot (hashTreeRoot t v)} {showRoot (merkleRoot t v)}"
  | "fast" =>
    let t ← typ
    let v ← val
    pure s!"{t.legal} {showRoot (FvSsz2.Proofs.SpecFast.fastHashTreeRoot t v)}"
  | "legal" => let t ← typ; pure s!"{t.legal}"
  | "shake" =>
    let n ← nat
    let h ← next
    pure (hex (EthLib.Cryptography.Hash.Keccak.shake256 ⟨(unhex h).toArray⟩ n).data.toList)
  | "h320" => let h ← next; pure (hex (shake256_320 (unhex h)))
  | "hash" => let a ← next; let b ← next; pure (hex (hash (unhex a) (unhex b)))
  | "mk" =>
    let cs ← chunksOf
    pure (showRoot (merkleize cs))
  | "mkl" =>
    let l ← nat
    let cs ← chunksOf
    pure (showRoot (merkleize cs (some l)))
  | "mp" => let cs ← chunksOf; pure (hex (merkleizeProgressive cs))
  | "pack" =>
    let size ← nat
    let n ← nat
    let vs ← many n nat
    pure (String.intercalate " " ((pack size vs).map hex))
  | "packbits" => let s ← next; pure (String.intercalate " " ((packBits (bitsOf s)).map hex))
  | "ccb" => let size ← nat; let n ← nat; pure s!"{chunkCountBasic size n}"
  | "ccbits" => let n ← nat; pure s!"{chunkCountBits n}"
  | "depth" => let n ← nat; pure s!"{depthFor n}"
  | "mixlen" => let r ← next; let n ← nat; pure (hex (mixInLength (unhex r) n))
  | "mixsel" => let r ← next; let n ← nat; pure (hex (mixInSelector (unhex r) n))
  | "mixaf" => let r ← next; let s ← next; pure (showRoot (mixInActiveFields (unhex r) (bitsOf s)))
  | "sign" => let r ← next; let d ← next; pure (hex (computeSigningHash (unhex r) (unhex d)))
  | "sig" => let r ← next; let d ← next; pure (hex (computeSszSigHash (unhex r) (unhex d)))
  | w => throw s!"command: {w}"

def line (l : String) : String :=
  let toks := ((l.trimAscii.toString.splitOn " ").filter (· ≠ "")).toArray
  match eval.run { toks } with
  | .ok (s, st) => if st.pos = toks.size then s else s!"ERROR trailing input at {st.pos}"
  | .error e => s!"ERROR {e}"

partial def loop (h : IO.FS.Stream) (o : IO.FS.Stream) : IO Unit := do
  let l ← h.getLine
  if l.isEmpty then return
  o.putStrLn (line l)
  loop h o

end SpecEval

def main : IO Unit := do
  SpecEval.loop (← IO.getStdin) (← IO.getStdout)
