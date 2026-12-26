import Extracted
import FvSsz2.Model.Tree

/-!
# `ssz2.chunkCount` as compiled

`func chunkCount(n, perChunk uint64) uint64` (tree.go:204) compiles to

    PUSHQ BP ; MOVQ SP, BP ; TESTQ BX, BX ; JEQ panic
    XORL DX, DX ; DIVQ BX ; TESTQ DX, DX ; JEQ +5
    INCQ AX ; POPQ BP ; RET
    POPQ BP ; RET
    panic: CALL runtime.panicdivide

**Guarantee** (`correctness`). For every `n`, every `perChunk ≠ 0` and every Go call state with
8 writable bytes below `RSP`, the call returns, obeys the ABI, and leaves in `RAX` the value
of `Model.chunkCount n perChunk`.

**Guarantee** (`panics`). For `perChunk = 0`, where `Model.chunkCount` is `none`, and 16
writable bytes below `RSP`, the call reaches `runtime.panicdivide`.
-/

namespace FvSsz2Machine.ChunkCount

open Janus.Amd64 Janus.Amd64.GoABI Janus.Amd64.Tactic

/-- `Model.chunkCount` on machine words, as arithmetic. -/
theorem chunkCount_eq (n p : BitVec 64) (hp : p.toNat ≠ 0) :
    FvSsz2.Model.chunkCount (UInt64.ofBitVec n) (UInt64.ofBitVec p) =
      some (UInt64.ofBitVec (BitVec.ofNat 64
        (if n.toNat % p.toNat = 0 then n.toNat / p.toNat else n.toNat / p.toNat + 1))) := by
  have hp0 : UInt64.ofBitVec p ≠ 0 := fun h => hp (by simpa using congrArg UInt64.toNat h)
  have hdiv : n.toNat / p.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) n.isLt
  unfold FvSsz2.Model.chunkCount
  rw [ite_eq_right hp0]
  by_cases hr : n.toNat % p.toNat = 0
  · have h0 : UInt64.ofBitVec n % UInt64.ofBitVec p = 0 :=
      UInt64.toNat_inj.1 (by simpa [UInt64.toNat_mod] using hr)
    rw [ite_eq_right (by simpa using h0), ite_eq_left hr]
    refine congrArg some (UInt64.toNat_inj.1 ?_)
    show (UInt64.ofBitVec n / UInt64.ofBitVec p).toNat = (BitVec.ofNat 64 (n.toNat / p.toNat)).toNat
    rw [UInt64.toNat_div, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv]
    rfl
  · have h0 : UInt64.ofBitVec n % UInt64.ofBitVec p ≠ 0 := fun h =>
      hr (by simpa [UInt64.toNat_mod] using congrArg UInt64.toNat h)
    rw [ite_eq_left h0, ite_eq_right hr]
    refine congrArg some (UInt64.toNat_inj.1 ?_)
    show (UInt64.ofBitVec n / UInt64.ofBitVec p + 1).toNat =
      (BitVec.ofNat 64 (n.toNat / p.toNat + 1)).toNat
    rw [UInt64.toNat_add, UInt64.toNat_div, BitVec.toNat_ofNat]
    rfl

theorem correctness (n p : BitVec 64) (hp : p ≠ 0) :
    Ensures Extracted.program Extracted.entry [n, p]
      (fun s => StackWritable s 8 8)
      (fun _ s' => FvSsz2.Model.chunkCount (UInt64.ofBitVec n) (UInt64.ofBitVec p) =
        some (UInt64.ofBitVec (s'.regs 0))) := by
  janus64_ensures_old [Janus.Amd64.GoABI.StackWritable, Janus.Amd64.GoABI.regSP]
  intro ret hret s hs hpre
  janus64_intro hs
  obtain ⟨hle, hnw, hacc⟩ := hpre
  simp only [regSP] at hacc hle hnw
  have hp' : p.toNat ≠ 0 := fun h => hp (BitVec.eq_of_toNat_eq h)
  have hm : n.toNat % p.toNat < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by have := p.isLt; omega)
  janus64_run
  · rw [chunkCount_eq n p hp', ite_eq_left hbr]
  · rw [chunkCount_eq n p hp', ite_eq_right hbr]

/-- For `perChunk = 0` the call reaches `runtime.panicdivide` (a Go panic). -/
theorem panics (n : BitVec 64) (ret : Nat) (hret : RetAddr Extracted.program ret) (s : State)
    (hs : CallSetup (Extracted.program.withExit ret) Extracted.entry [n, 0] s)
    (hpre : StackWritable s 16 8) : Panics (Extracted.program.withExit ret) s := by
  janus64_intro hs
  obtain ⟨hle, hnw, hacc⟩ := hpre
  simp only [regSP] at hacc hle hnw
  janus64_run

/-! ## The theorems are not vacuous -/

namespace Witness

def ret : Nat := 0x200000
def sp0 : Nat := 0x100000

/-- A call state with 256 bytes of stack around `RSP`, `n` in `RAX` and `perChunk` in `RBX`. -/
def s0 (n p : BitVec 64) : State :=
  { regs := fun i => if i = 0 then n else if i = 3 then p else if i = 4 then BitVec.ofNat 64 sp0
      else 0,
    rip := BitVec.ofNat 64 Extracted.entry, flags := ⟨none, none, none, none, none, none⟩,
    xmm := fun _ => 0, mem := ⟨fun _ => 0, [⟨sp0 - 0x80, 0x100, true⟩]⟩ }

theorem hret : RetAddr Extracted.program ret := RetAddr.of_check (by decide)

theorem setup : CallSetup0 Extracted.entry [(100 : BitVec 64), 7] (s0 100 7) :=
  ⟨rfl, rfl, by decide, by
    intro i h; simp at h; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl, rfl⟩

theorem hpre : StackWritable (s0 100 7) 8 8 := ⟨by decide, by decide, by decide⟩

/-- The hypotheses of `correctness` hold together at a concrete call, and it returns. -/
theorem nonvacuous : ∃ (ret : Nat) (s : State) (n p : BitVec 64),
    RetAddr Extracted.program ret ∧ CallSetup0 Extracted.entry [n, p] s ∧ p ≠ 0 ∧
    StackWritable s 8 8 ∧
    Returns (Extracted.program.withExit ret) (s.setRet ret) (fun s' =>
      ABIReturn (s.setRet ret) s' ∧
        FvSsz2.Model.chunkCount (UInt64.ofBitVec n) (UInt64.ofBitVec p) =
          some (UInt64.ofBitVec (s'.regs 0))) :=
  ⟨ret, s0 100 7, 100, 7, hret, setup, by decide, hpre,
    (correctness 100 7 (by decide)) (s0 100 7) setup hpre ret hret⟩

theorem setupP :
    CallSetup (Extracted.program.withExit ret) Extracted.entry [(100 : BitVec 64), 0]
      ((s0 100 0).setRet ret) :=
  (show CallSetup0 Extracted.entry [(100 : BitVec 64), 0] (s0 100 0) from
    ⟨rfl, rfl, by decide, by
      intro i h; simp at h; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl,
      rfl⟩).setRet (by decide)

theorem hpreP : StackWritable ((s0 100 0).setRet ret) 16 8 := ⟨by decide, by decide, by decide⟩

/-- The hypotheses of `panics` hold together at a concrete call, and it panics. -/
theorem panics : ∃ (ret : Nat) (s : State) (n : BitVec 64), RetAddr Extracted.program ret ∧
    CallSetup (Extracted.program.withExit ret) Extracted.entry [n, 0] s ∧ StackWritable s 16 8 ∧
    Panics (Extracted.program.withExit ret) s :=
  ⟨ret, (s0 100 0).setRet ret, 100, hret, setupP, hpreP,
    ChunkCount.panics 100 ret hret _ setupP hpreP⟩

end Witness

end FvSsz2Machine.ChunkCount
