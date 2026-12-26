import FvSsz2.Model.Value
import FvSsz2.Model.Avx2
import Std.Data.HashMap

/-! Replays a trace of the Go functions (`go/trace`) on the models: `scripts/trace.sh`. -/

open FvSsz2.Model

namespace Diff

instance : Inhabited Value := ⟨Value.zero⟩
instance : Inhabited (Tree Root) := ⟨Tree.new Root.zero 64⟩

def next (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (z ^^^ (z >>> 31), s)

def stream (seed : UInt64) (n : Nat) : Array UInt64 := Id.run do
  let mut s := seed
  let mut out := Array.mkEmpty n
  for _ in [0:n] do
    let (x, s') := next s
    s := s'
    out := out.push x
  return out

/-- Little-endian bytes, written independently of the model. -/
def bytesLE (x : UInt64) : List UInt8 :=
  (List.range 8).map fun i => UInt8.ofNat (x.toNat / 256 ^ i % 256)

def fnv (h : UInt64) (b : List UInt8) : UInt64 :=
  b.foldl (fun h x => (h ^^^ x.toUInt64) * 0x100000001b3) h
def fnvInit : UInt64 := 0xcbf29ce484222325

def hexDigits : Array Char := "0123456789abcdef".toList.toArray
def hex (b : List UInt8) : String :=
  String.ofList (b.flatMap fun x => [hexDigits[x.toNat / 16]!, hexDigits[x.toNat % 16]!])
def hexs (b : List UInt8) : String := if b.isEmpty then "-" else hex b
def hexNat (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

def digit (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
def unhex (s : String) : List UInt8 :=
  if s = "-" then [] else go s.toList
where
  go : List Char → List UInt8
    | a :: b :: rest => UInt8.ofNat (digit a * 16 + digit b) :: go rest
    | _ => []

def nat! (s : String) : Nat := s.toNat?.getD (panic! s!"nat: {s}")
def u64! (s : String) : UInt64 :=
  let n := nat! s
  if n < 2 ^ 64 then UInt64.ofNat n else panic! s!"u64: {s}"
def bool! (s : String) : Bool := if s = "1" then true else if s = "0" then false else panic! s!"bool: {s}"
def list (s : String) (sep : String := ",") : List String := if s = "#" then [] else s.splitOn sep

def rootOf (code : String) : Root :=
  let k := nat! (code.drop 1).toString
  if code.startsWith "z" then zeroRoots.toArray[k]!
  else Root.ofList ((stream (UInt64.ofNat k) 5).toList.flatMap bytesLE)

def part (s : String) : List UInt8 :=
  match s.splitOn ":" with
  | [len, pre, seed, mask] => Id.run do
    let len := nat! len
    let mut b : Array UInt8 := Array.replicate len 0
    let mut g := u64! seed
    for i in [0:min (nat! pre) len] do
      let (x, g') := next g
      g := g'
      b := b.set! i (UInt8.ofNat (x.toNat % 256))
    if len > 0 then
      b := b.set! (len - 1) (b[len - 1]! &&& UInt8.ofNat (nat! mask))
    return b.toList
  | _ => panic! s!"part: {s}"
def parts (s : String) : List (List UInt8) := (list s).map part

def errOf (s : String) : Option Err :=
  match s with
  | "0" => none | "1" => some .range | "2" => some .length | "3" => some .limit
  | "4" => some .elementType | "5" => some .selector | "6" => some .illegalType
  | "7" => some .noValue | _ => panic! s!"err: {s}"
def errStr : Option Err → String
  | none => "0" | some .range => "1" | some .length => "2" | some .limit => "3"
  | some .elementType => "4" | some .selector => "5" | some .illegalType => "6"
  | some .noValue => "7"

def valOf (s : String) : Value :=
  match s.splitOn ":" with
  | [k, e, r] => { root := rootOf r, kind := UInt8.ofNat (nat! k), err := errOf e }
  | _ => panic! s!"value: {s}"
def valStr (v : Value) : String := s!"{v.kind}:{errStr v.err}:{hex v.root.toList}"

def b01 (b : Bool) : String := if b then "1" else "0"

def treeOf (s : String) : Tree Root :=
  match s.splitOn "/" with
  | [p, d, c, n, st] =>
    { progressive := bool! p, depth := nat! d, count := u64! c, nodes := nat! n,
      stack := ((st.splitOn ",").map rootOf).toArray }
  | _ => panic! s!"tree: {s}"
def treeStr (t : Tree Root) : String :=
  let h := t.stack.foldl (fun h r => fnv h r.toList) fnvInit
  s!"{b01 t.progressive}/{t.depth}/{t.count}/{t.nodes}/{t.stack.size}/{hexNat h.toNat}"

def seqStr (s : Sequence) : String :=
  s!"{s.kind};{b01 s.vector};{s.max};{s.count};{errStr s.err};{hex s.chunk.toList};{s.used};{treeStr s.tree}"

def seqRun (s : Sequence) (vs : List Value) : Option String := do
  let step := fun (s : Sequence) (h : UInt64) => do
    let v ← s.Value
    let out := seqStr s ++ ";" ++ valStr v
    some (fnv h out.toUTF8.toList, out)
  let mut s := s
  let mut (h, out) ← step s fnvInit
  for v in vs do
    s ← s.Append v
    (h, out) ← step s h
  some s!"{hexNat h.toNat};{out}"

def hpOf (s : String) : HashPairs :=
  match s with
  | "0" => hashPairsAvx2 false
  | "1" => hashPairsAvx2 true
  | "g" => hashPairs
  | _ => panic! s!"avx: {s}"

def readerStr (x : Reader × Root) : String := s!"{x.1.index} {x.1.offset} {hex x.2.toList}"
def u64s (xs : List UInt64) : String := ",".intercalate (xs.map toString)
def unionOf (a b n : String) : UnionType := { options := #v[u64! a, u64! b], hasNone := bool! n }
def unionStr (u : UnionType) : String := s!"{u.options[0]} {u.options[1]} {b01 u.hasNone}"
def limbs (s : String) : Option (Vector UInt64 4) :=
  if s = "nil" then none
  else match (s.splitOn ",").map u64! with
    | [a, b, c, d] => some #v[a, b, c, d]
    | _ => panic! s!"limbs: {s}"

/-- `totalLen` on the lengths of the parts only. -/
def lenOnly (limit : UInt64) : List Nat → UInt64 → UInt64 × Option Err
  | [], n => (n, none)
  | l :: ls, n =>
    if l.toUInt64 > limit - n then (0, some .limit) else lenOnly limit ls (n + l.toUInt64)

/-- The model of `totalLen` looks at nothing but the lengths. -/
theorem totalLen_eq_lenOnly {T : Type} (limit : UInt64) (parts : List (List T)) :
    totalLen limit parts = lenOnly limit (parts.map List.length) 0 := by
  suffices h : ∀ n, totalLenFrom limit parts n = lenOnly limit (parts.map List.length) n from h 0
  induction parts with
  | nil => intro n; rfl
  | cons p ps ih => intro n; simp [totalLenFrom, lenOnly, ih]

/-- Element `i` of the long lists: zero for `i % period ≥ random`. -/
def longElem (kind : Kind) (period random : Nat) (seed : UInt64) (i : Nat) : Value :=
  let bytes := if i % period < random then
      (stream (seed + UInt64.ofNat i) 5).toList.flatMap bytesLE else []
  { root := Root.ofList (bytes.take kind.size), kind := kind, err := none }

def longRun (s : Sequence) (kind : Kind) (n period random : Nat) (seed : UInt64) : Option String := do
  let mut s := s
  for i in [0:n] do
    s ← s.Append (longElem kind period random seed i)
  let v ← s.Value
  some s!"{seqStr s};{valStr v}"

/-- The zero values of `List`, `Vector` (64 slots) and `ProgressiveList` (96 slots). -/
def zeroSeq (slots : Nat) : Sequence :=
  { kind := 0, vector := false, max := 0, count := 0, err := none, chunk := Root.zero, used := 0,
    tree := Tree.new Root.zero slots }

/-- The result of the model as the trace writes it. `hp` overrides the path of `hashPairs`. -/
def eval (generic : Bool) (fn : String) (args : List String) : Option String :=
  let hp := fun s => if generic then hashPairs else hpOf s
  match fn, args with
  | "tz", [x] => some (toString (trailingZeros64 (u64! x)))
  | "len", [x] => some (toString (len64 (u64! x)))
  | "shl", [x, n] => some (toString (shl (u64! x) (nat! n)))
  | "shr", [x, n] => some (toString (shr (u64! x) (nat! n)))
  | "put", [x] => some (hexs (le64Bytes (u64! x)))
  | "le", [b] => some (toString (le64At (unhex b) 0))
  | "size", [k] => some (toString (Kind.size (UInt8.ofNat (nat! k))))
  | "basic", [k, x] => some (valStr (basic (UInt8.ofNat (nat! k)) (u64! x)))
  | "verr", [v] => some (errStr (valOf v).Err)
  | "vroot", [v] => let (r, e) := (valOf v).Root; some s!"{hex r.toList} {errStr e}"
  | "ferr", [vs] => some (errStr (firstError ((list vs).map valOf)))
  | "bool", [b] => some (valStr (Bool_ (bool! b)))
  | "uint8", [x] => some (valStr (Uint8 (u64! x)))
  | "uint16", [x] => some (valStr (Uint16 (u64! x)))
  | "uint32", [x] => some (valStr (Uint32 (u64! x)))
  | "uint64", [x] => some (valStr (Uint64 (u64! x)))
  | "uint128", [x] => some (valStr (Uint128 (limbs x)))
  | "uint256", [x] => some (valStr (Uint256 (limbs x)))
  | "fromroot", [c] => some (valStr (FromRoot (rootOf c)))
  | "zroot", [i] => some (hex (zeroRoots.toArray[nat! i]!).toList)
  | "hash", [a, b] => some (hex (hash (rootOf a) (rootOf b)).toList)
  | "mix", [a, n] => some (hex (mixIn (rootOf a) (u64! n)).toList)
  | "f1600", [s] => some (u64s (f1600 ((Vector.ofFn fun i : Fin 25 => (stream (u64! s) 25)[i.val]!))).toList)
  | "shake", [p] => (shake256 (part p)).map fun r => hex r.toList
  | "pairs", [avx, size, n, s] => do
    let size := nat! size
    let n := nat! n
    let g := stream (u64! s) (5 * size)
    let nodes : Array Root := (Array.range size).map fun i =>
      Root.ofList ((List.range 5).flatMap fun j => bytesLE g[5 * i + j]!)
    -- `nodes[:2*n]` panics in the caller.
    if size < 2 * n then none
    let out ← hp avx nodes n
    some (hexNat (out.foldl (fun h r => fnv h r.toList) fnvInit).toNat)
  | "x4", [s, own] =>
    let g := stream (u64! s) 124
    let a : Lanes4 := Vector.ofFn fun i => Vector.ofFn fun j => g[4 * i.val + j.val]!
    let rc : Vector UInt64 24 :=
      if own = "1" then roundConstants else Vector.ofFn fun i => g[100 + i.val]!
    let a := keccakF1600x4 a rc
    let h := a.toList.foldl (fun h row => row.toList.foldl (fun h x => fnv h (bytesLE x)) h) fnvInit
    some s!"{hexNat h.toNat} {u64s [a[0][0], a[7][1], a[13][2], a[24][3]]}"
  | "tadd", [t, node, d] => ((treeOf t).add rootEnv (rootOf node) (nat! d)).map treeStr
  | "troot", [t, d] => ((treeOf t).root rootEnv (nat! d)).map fun r => hex r.toList
  | "tbroot", [t, d] => ((treeOf t).binaryRoot rootEnv (nat! d)).map fun r => hex r.toList
  | "cc", [x] => match x.splitOn "," with
    | [n, p] => (chunkCount (u64! n) (u64! p)).map toString
    | _ => panic! "cc"
  | "td", [x] => some (toString (treeDepth (u64! x)))
  | "next", [ps, i, o, c] =>
    (Reader.next { parts := parts ps, index := nat! i, offset := nat! o } (rootOf c)).map readerStr
  | "block", [avx, ps, i, o, n, d] =>
    (Reader.blockRoot (hp avx) { parts := parts ps, index := nat! i, offset := nat! o } (nat! n) (nat! d)).map readerStr
  | "rbin", [avx, ps, i, o, n, d] =>
    (Reader.binaryRoot (hp avx) { parts := parts ps, index := nat! i, offset := nat! o } (u64! n) (nat! d)).map readerStr
  | "rprog", [avx, ps, i, o, n, d] =>
    (Reader.progressiveRoot (hp avx) { parts := parts ps, index := nat! i, offset := nat! o } (u64! n) (nat! d)).map readerStr
  | "tlen", [l, ps] => let (n, e) := totalLen (u64! l) (parts ps); some s!"{n} {errStr e}"
  | "cbits", [l, p] => (checkBits (u64! l) (part p)).map errStr
  | "bytevector", [avx, l, p] => (ByteVector (hp avx) (u64! l) (part p)).map valStr
  | "bytelist", [avx, l, ps] => (ByteList (hp avx) (u64! l) (parts ps)).map valStr
  | "pbytelist", [avx, ps] => (ProgressiveByteList (hp avx) (parts ps)).map valStr
  | "bitvector", [avx, l, p] => (Bitvector (hp avx) (u64! l) (part p)).map valStr
  | "bitlist", [avx, m, l, p] => (Bitlist (hp avx) (u64! m) (u64! l) (part p)).map valStr
  | "pbitlist", [avx, l, p] => (ProgressiveBitlist (hp avx) (u64! l) (part p)).map valStr
  | "container", [vs] => (Container ((list vs).map valOf)).map valStr
  | "newpc", [s] => (NewProgressiveContainer (unhex s)).map fun c =>
    s!"{hex c.active.toList} {c.length} {c.fields}"
  | "pcval", [a, l, f, vs] =>
    (ProgressiveContainer.Value { active := Root.ofList (unhex a), length := nat! l, fields := nat! f }
      ((list vs).map valOf)).map valStr
  | "newunion", [n, b] => (NewUnion (n.toInt?.getD (panic! n)) (bool! b)).map unionStr
  | "newcu", [s] => (NewCompatibleUnion ((list s).map fun x => UInt8.ofNat (nat! x))).map unionStr
  | "has", [a, b, n, s] => some (b01 ((unionOf a b n).has (u64! s)))
  | "uval", [a, b, n, s, v] => some (valStr ((unionOf a b n).Value (u64! s) (valOf v)))
  | "unone", [a, b, n] => some (valStr (unionOf a b n).None)
  | "seqvector", [k, m, vs] => seqRun (NewVector (UInt8.ofNat (nat! k)) (u64! m)) ((list vs).map valOf)
  | "seqlist", [k, m, vs] => seqRun (NewList (UInt8.ofNat (nat! k)) (u64! m)) ((list vs).map valOf)
  | "seqprog", [k, _, vs] => seqRun (NewProgressiveList (UInt8.ofNat (nat! k))) ((list vs).map valOf)
  | "sappend", [k, vec, m, c, e, ch, u, t, v] => do
    let s := seq k vec m c e ch u t
    let (a, err) ← s.append (valOf v)
    let b ← s.Append (valOf v)
    some s!"{errStr err} {seqStr a} {seqStr b}"
  | "svalue", [k, vec, m, c, e, ch, u, t, _] => (seq k vec m c e ch u t).Value.map valStr
  | "zerolist", [vs] => seqRun (zeroSeq 64) ((list vs).map valOf)
  | "zerovector", [vs] => seqRun (zeroSeq 64) ((list vs).map valOf)
  | "zeroprog", [vs] => seqRun (zeroSeq 96) ((list vs).map valOf)
  | "longlist", [k, l, n, p, r, sd] =>
    let k := UInt8.ofNat (nat! k)
    longRun (NewList k (u64! l)) k (nat! n) (nat! p) (nat! r) (u64! sd)
  | "longvector", [k, _, n, p, r, sd] =>
    let k := UInt8.ofNat (nat! k)
    longRun (NewVector k (u64! n)) k (nat! n) (nat! p) (nat! r) (u64! sd)
  | "longprog", [k, _, n, p, r, sd] =>
    let k := UInt8.ofNat (nat! k)
    longRun (NewProgressiveList k) k (nat! n) (nat! p) (nat! r) (u64! sd)
  | "tlenhuge", [l, ls] => let (n, e) := lenOnly (u64! l) ((list ls).map nat!) 0; some s!"{n} {errStr e}"
  | "signing", [v, d] => (SigningHash (valOf v) (rootOf d)).map fun (r, e) => s!"{hex r.toList} {errStr e}"
  | "sighash", [v, d] =>
    (SigHash (valOf v) (Vector.ofFn fun i : Fin 4 => (rootOf d)[i.val])).map fun (r, e) =>
      s!"{hex r.toList} {errStr e}"
  | _, _ => some s!"unknown function {fn} with {args.length} arguments"
where
  seq (k vec m c e ch u t : String) : Sequence :=
    { kind := UInt8.ofNat (nat! k), vector := bool! vec, max := u64! m, count := u64! c,
      err := errOf e, chunk := rootOf ch, used := nat! u, tree := treeOf t }

partial def loop (generic : Bool) (h : IO.FS.Handle) (counts : Std.HashMap String (Nat × Nat)) (bad : Nat) :
    IO (Std.HashMap String (Nat × Nat) × Nat) := do
  let line ← h.getLine
  if line.isEmpty then return (counts, bad)
  let line := (line.dropEnd 1).toString
  let (call, want) := match line.splitOn " = " with
    | [a, b] => (a, b)
    | _ => (line, "?")
  match call.splitOn " " with
  | fn :: args =>
    let got := (eval generic fn args).getD "panic"
    let (n, m) := counts.getD fn (0, 0)
    if got = want then loop generic h (counts.insert fn (n + 1, m)) bad
    else
      if m < 5 then
        IO.println s!"DIFF {(call.take 600).toString}\n  go    {(want.take 400).toString}\n  model {(got.take 400).toString}"
      loop generic h (counts.insert fn (n + 1, m + 1)) (bad + 1)
  | [] => loop generic h counts bad

end Diff

def main (args : List String) : IO UInt32 := do
  match args with
  | path :: rest =>
    let h ← IO.FS.Handle.mk path .read
    let (counts, bad) ← Diff.loop (rest = ["generic"]) h {} 0
    let rows := counts.toList.toArray.qsort fun a b => a.1 < b.1
    let total := rows.foldl (fun t r => t + r.2.1) 0
    for (fn, n, m) in rows do
      IO.println s!"{fn} {n} lines, {m} differ"
    IO.println s!"TOTAL {total} lines, {rows.size} functions, {bad} differ"
    return if bad = 0 then 0 else 1
  | [] => IO.println "usage: diff trace [generic]"; return 2
