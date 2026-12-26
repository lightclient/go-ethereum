import FvSsz2.Proofs.All
/-! Every statement with hypotheses has an instance, so that none of them is vacuous; `build`
against the specification for every constructor of `SszType`; and the definitions that the
statements use, evaluated against what their comments say. A reviewer of the statements wrote
this file. -/
open FvSsz2 FvSsz2.Model FvSsz2.Claims
open FvSsz2.Spec (SszType SszValue)
namespace FvSsz2.Tests.Instances
def u8 : SszType := .basic .uint8
def u64 : SszType := .basic .uint64
theorem rep (x : UInt64) : Represents (Uint64 x) u64 (.uint x.toNat) := (Proofs.basics.2.2.2.2.1 x).1

-- ListOf / VectorOf / ProgressiveListOf / ContainerOf / ProgressiveContainerOf
example : RepresentAll [Uint64 1, Uint64 2] u64 [.uint 1, .uint 2] := .cons (rep 1) (.cons (rep 2) .nil)
example : RepresentFields [Uint64 1, Bool_ true] [u64, .basic .boolean] [.uint 1, .boolean true] :=
  .cons (rep 1) (.cons (Proofs.basics.1 true).1 .nil)
example : ∃ c, NewProgressiveContainer (activeFieldsString [true, false, true]) = some c :=
  let ⟨c, h, _⟩ := Proofs.Composites.newProgressiveContainerLegal [true, false, true] (by decide) (by decide) rfl
  ⟨c, h⟩
-- UnionOf, with and without None; CompatibleUnionOf
example : (SszType.union [none, some u64]).legal = true ∧ ∃ u, NewUnion 2 (firstIsNone [none, some u64]) = some u :=
  ⟨by decide, by have h := Proofs.Composites.newUnion 2 true; rw [ite_eq_left (by decide)] at h; exact ⟨h.choose, h.choose_spec.1⟩⟩
example : (SszType.union [some u64]).legal = true := by decide
example : (SszType.compatibleUnion [(1, u64), (127, u64)]).legal = true ∧
    ∃ u, NewCompatibleUnion [1, 127] = some u :=
  ⟨by decide, by have h := Proofs.Composites.newCompatibleUnion [1, 127]; rw [ite_eq_left (by decide)] at h; exact ⟨h.choose, h.choose_spec.1⟩⟩
-- UnionErrors, SigningHash with an error
example : (Uint8 256).Err = some .range := by decide

-- Build and BuildSound for every constructor of `SszType`
def hex (b : List UInt8) : String := String.join (b.map fun x => let d := Nat.toDigits 16 x.toNat
    String.ofList (if d.length = 1 then '0' :: d else d))
def agrees (t : SszType) (x : SszValue) : String :=
  match build hashPairs t x, Spec.hashTreeRoot t x with
  | some v, some r => if v.Err = none ∧ v.root.toList = r ∧ v.kind = kindOf t then "root" else "MISMATCH"
  | some v, none => if v.Err = none then "UNSOUND" else "error"
  | none, some _ => "INCOMPLETE" | none, none => "none"
def basics : List (Spec.BasicType × Nat) := [(.uint8, 8), (.uint16, 16), (.uint32, 32), (.uint64, 64), (.uint128, 128), (.uint256, 256)]
#guard agrees (.basic .boolean) (.boolean true) = "root"
-- one above the largest integer: `ErrRange`, or `none` where Go cannot hold the number
#guard (basics.map fun (b, n) => (agrees (.basic b) (.uint (2 ^ n - 1)), agrees (.basic b) (.uint (2 ^ n)))) =
  [("root", "error"), ("root", "error"), ("root", "error"), ("root", "none"), ("root", "error"), ("root", "none")]
#guard (basics.map fun (b, _) => [agrees (.vector (.basic b) 3) (.sequence [.uint 1, .uint 2, .uint 3]),
  agrees (.list (.basic b) 100) (.sequence [.uint 1, .uint 2]),
  agrees (.progressiveList (.basic b)) (.sequence [.uint 1, .uint 2])]).all (· = ["root", "root", "root"])
def bs (n : Nat) : SszValue := .bits ((List.range n).map (· % 3 == 0))
#guard [agrees (.bitvector 577) (bs 577), agrees (.bitlist 1000) (bs 577), agrees .progressiveBitlist (bs 577),
  agrees (.container [u64, .basic .boolean]) (.container [.uint 1, .boolean true]),
  agrees (.progressiveContainer [true, false, true] [u64, u8]) (.container [.uint 1, .uint 2]),
  agrees (.union [none, some u64]) (.union 0 none), agrees (.union [none, some u64]) (.union 1 (some (.uint 5))),
  agrees (.compatibleUnion [(1, u64), (127, u8)]) (.union 127 (some (.uint 5))),
  agrees (.list (.container [u8]) 3) (.sequence [.container [.uint 1], .container [.uint 0]])].all
    (· = "root")

-- `maxParam` counts limits that the value never needs: Go hashes this, and `build` gives the root
def deep : SszType := .list (.list u8 (2 ^ 64)) 4
#guard !(maxParam deep < 2 ^ 64 : Bool)
#guard (deep.legal, agrees deep (.sequence [])) = (true, "root")
#guard agrees (.union [none, some (.list u8 (2 ^ 70))]) (.union 0 none) = "root"

-- definitions
#guard [bitsError 0 [], bitsError 0 [0], bitsError 8 [255], bitsError 9 [0], bitsError 9 [0, 1], bitsError 9 [0, 2],
    bitsError 9 [0, 0, 0]] =
  [none, some .length, none, some .length, none, some .range, some .length]
#guard (unpackBits 10 [0x05, 0x02], limbsValue none, limbsValue (some #v[1, 1, 0, 0]) == 2 ^ 64 + 1,
    limbsValue (some #v[0, 0, 0, 1]) == 2 ^ 192) =
  ([true, false, true, false, false, false, false, false, false, true], 0, true, true)
#guard ([SszType.basic .boolean, .basic .uint8, .basic .uint16, .basic .uint32, .basic .uint64, .basic .uint128,
    .basic .uint256, .bitvector 1, .container [u8], .union [some u8]].map kindOf) = [1, 2, 3, 4, 5, 6, 7, 8, 8, 8]
#guard (maxParam (.container [.vector u8 7, .union [none, some (.bitlist 99)],
    .compatibleUnion [(3, .progressiveContainer [true] [.list u64 50])]]), maxParam (.container [u8, u8, u8])) = (99, 3)
#guard (maxLength (.container [.sequence [.uint 9], .union 1 (some (.bits (List.replicate 12 true))), .union 0 none]),
    maxLength (.uint 7)) = (12, 0)
#guard [appendError 5 false 2 [Uint64 1, Uint64 1, Uint64 1] 0, appendError 5 true 2 [Uint64 1, Uint64 1, Uint64 1] 0,
  appendError 5 false 1 [Uint64 1, Uint8 256] 0, appendError 5 false 0 [Uint32 1] 0, appendError 5 false 0 [Value.zero] 0,
  appendError 5 true 2 [Uint64 1] 0] =
  [some .limit, some .length, some .range, some .elementType, some .noValue, none]
end FvSsz2.Tests.Instances
