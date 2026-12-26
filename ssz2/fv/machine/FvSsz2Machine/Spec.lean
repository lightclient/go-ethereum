import Janus
import FvSsz2.Model.Avx2

/-!
# The statement about `ssz2.keccakF1600x4`: its vocabulary

`func keccakF1600x4(a *[25][4]uint64, rc *[24]uint64)` (hash_amd64.go:42) is Go assembly
(hash_amd64.s:138, `TEXT ·keccakF1600x4(SB), 0, $800-16`). The definitions below are the ones
the verified theorem `FvSsz2Machine.Kernel.correctness` mentions: how the two arguments are
read from memory, what a call state must provide, and what the return state provides.

Addresses are natural numbers; `s.regs 4` is `RSP`, which at the entry points at the return
address, with `a` at `8(RSP)` and `rc` at `16(RSP)`.
-/

namespace FvSsz2Machine

open Janus Janus.Amd64 Janus.Amd64.GoABI

/-- The `[25][4]uint64` at address `p`, as Go lays it out: "Lane i of state j is a[i][j]"
(hash_amd64.go:39), the little-endian word at `p + 32 * i + 8 * j`. -/
def lanesAt (m : Memory) (p : Nat) : FvSsz2.Model.Lanes4 :=
  Vector.ofFn fun i : Fin 25 => Vector.ofFn fun j : Fin 4 =>
    UInt64.ofNat (m.readLE (p + 32 * i.val + 8 * j.val) 8)

/-- The `[24]uint64` at address `p`: word `k` is the little-endian word at `p + 8 * k`. -/
def wordsAt24 (m : Memory) (p : Nat) : Vector UInt64 24 :=
  Vector.ofFn fun k : Fin 24 => UInt64.ofNat (m.readLE (p + 8 * k.val) 8)

/-- The stack check of the prologue falls through. The prologue loads `g` from the
thread-local slot at `FS:-8` and compares `RSP - 680` with `g.stackguard0`, the word at
`g + 16`; the call grows the stack (`runtime.morestack_noctxt`) unless `stackguard0 + 680 <
RSP`. Both words are readable, and neither is the word at `[RSP, RSP + 8)` that the caller's
`CALL` writes. -/
def StackCheckPasses (s : State) : Prop :=
  8 ≤ s.fsBase.toNat ∧
  s.mem.accessible (s.fsBase.toNat - 8) 8 false = true ∧
  (s.fsBase.toNat ≤ (s.regs 4).toNat ∨ (s.regs 4).toNat + 16 ≤ s.fsBase.toNat) ∧
  s.mem.accessible (s.mem.readLE (s.fsBase.toNat - 8) 8 + 16) 8 false = true ∧
  (s.mem.readLE (s.fsBase.toNat - 8) 8 + 24 ≤ (s.regs 4).toNat ∨
    (s.regs 4).toNat + 8 ≤ s.mem.readLE (s.fsBase.toNat - 8) 8 + 16) ∧
  s.mem.readLE (s.mem.readLE (s.fsBase.toNat - 8) 8 + 16) 8 + 680 < (s.regs 4).toNat

/-- What a call of `keccakF1600x4(a, rc)` must provide, besides the ABI0 call state
(`CallSetupF`: the two argument words in the caller's frame, that frame writable, `DF` clear):

* the stack check passes (`StackCheckPasses`);
* the 808 bytes below `RSP` are writable: the saved `RBP` and the 800 bytes of locals;
* the 800 bytes at `a` are writable and the 192 bytes at `rc` are readable;
* `a` is apart from the frame and from the return address, `rc` is apart from the frame, and
  `a` and `rc` are apart. -/
def KernelPre (a rc : BitVec 64) (s : State) : Prop :=
  StackCheckPasses s ∧
  808 ≤ (s.regs 4).toNat ∧
  s.mem.accessible ((s.regs 4).toNat - 808) 808 true = true ∧
  Buffer s a 800 true ∧
  Buffer s rc 192 false ∧
  (a.toNat + 800 ≤ (s.regs 4).toNat - 808 ∨ (s.regs 4).toNat + 8 ≤ a.toNat) ∧
  (rc.toNat + 192 ≤ (s.regs 4).toNat - 808 ∨ (s.regs 4).toNat ≤ rc.toNat) ∧
  (rc.toNat + 192 ≤ a.toNat ∨ a.toNat + 800 ≤ rc.toNat)

/-- What the return state `s'` of a call from `s` provides: every word of `*a` is the lane of
`Model.keccakF1600x4` applied to the `*a` and `*rc` of the call state, and memory changed at
most in `*a` and in the 808 bytes below the `RSP` of the call (the frame of the function). -/
def KernelPost (a rc : BitVec 64) (s s' : State) : Prop :=
  (∀ (i : Fin 25) (j : Fin 4),
    s'.mem.readLE (a.toNat + 32 * i.val + 8 * j.val) 8 =
      ((FvSsz2.Model.keccakF1600x4 (lanesAt s.mem a.toNat)
        (wordsAt24 s.mem rc.toNat))[i.val][j.val]).toNat) ∧
  MemFrame s.mem s'.mem
    [(a.toNat, a.toNat + 800), ((s.regs 4).toNat - 808, (s.regs 4).toNat)]

/-! ## Keccak-f[1600]

The vocabulary of `FvSsz2Machine.Kernel.permutes`, which states the same call against the
permutation of the specification: `FvSsz2.Model.f1600` is, by its definition, `keccakF` of
EthLib on the 25 lanes of a state. -/

/-- State `j` of the four interleaved states at address `p`: its lane `i` is the little-endian
word at `p + 32 * i + 8 * j`. -/
def stateAt (m : Memory) (p : Nat) (j : Fin 4) : FvSsz2.Model.Lanes :=
  Vector.ofFn fun i : Fin 25 => UInt64.ofNat (m.readLE (p + 32 * i.val + 8 * j.val) 8)

/-- What a call must provide for `permutes`: `KernelPre`; the 192 bytes at `rc` do not contain
the return-address slot `[RSP, RSP + 8)`, which the caller's `CALL` writes after this condition
is evaluated; and the 24 words at `rc` are the round constants of the package, the initial value
of the variable `roundConstants` (hash_amd64.go:30). -/
def PermutesPre (a rc : BitVec 64) (s : State) : Prop :=
  KernelPre a rc s ∧
  (rc.toNat + 192 ≤ (s.regs 4).toNat ∨ (s.regs 4).toNat + 8 ≤ rc.toNat) ∧
  ∀ k : Fin 24,
    s.mem.readLE (rc.toNat + 8 * k.val) 8 = (FvSsz2.Model.roundConstants[k.val]).toNat

/-- What the return state `s'` of such a call provides: for each of the four states `j`, every
lane `i` of it in `*a` is lane `i` of Keccak-f[1600] of state `j` of the call; and memory
changed at most in `*a` and in the frame of the function, as in `KernelPost`. -/
def PermutesPost (a : BitVec 64) (s s' : State) : Prop :=
  (∀ (j : Fin 4) (i : Fin 25),
    s'.mem.readLE (a.toNat + 32 * i.val + 8 * j.val) 8 =
      ((FvSsz2.Model.f1600 (stateAt s.mem a.toNat j))[i.val]).toNat) ∧
  MemFrame s.mem s'.mem
    [(a.toNat, a.toNat + 800), ((s.regs 4).toNat - 808, (s.regs 4).toNat)]

end FvSsz2Machine
