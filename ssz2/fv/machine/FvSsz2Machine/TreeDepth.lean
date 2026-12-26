import Extracted
import FvSsz2Machine.Bits

/-!
# `ssz2.treeDepth` as compiled

`func treeDepth(chunks uint64) int` (tree.go:212) compiles to ten instructions without a frame:

    TESTQ AX, AX ; JNE +3 ; XORL AX, AX ; RET
    LEAQ -1(AX), CX ; BSRQ CX, AX ; MOVQ $-1, CX ; CMOVQEQ CX, AX ; INCQ AX ; RET

**Guarantee** (`correctness`). For every `chunks` and every Go call state in which the return
address can be read, the call returns, obeys the ABI, and leaves `Model.treeDepth chunks` in
`RAX`.

`BSR` of zero (for `chunks = 1`) sets `ZF` and leaves its destination undefined; Janus makes it
an arbitrary value, and `CMOVQEQ` replaces it.
-/

namespace FvSsz2Machine.TreeDepth

open Janus.Amd64 Janus.Amd64.GoABI Janus.Amd64.Tactic
open FvSsz2Machine

theorem correctness (chunks : BitVec 64) :
    EnsuresResults Extracted.program Extracted.entry [chunks] 1
      (fun s => StackWritable s 0 8)
      (fun r => r = [BitVec.ofNat 64 (FvSsz2.Model.treeDepth (UInt64.ofBitVec chunks))]) := by
  janus64_ensures_old [Janus.Amd64.GoABI.StackWritable, Janus.Amd64.GoABI.regSP]
  intro ret hret s hs hpre
  janus64_intro hs
  obtain ⟨-, hnw, hacc⟩ := hpre
  simp only [regSP, Nat.sub_zero, Nat.zero_add] at hacc hnw
  janus64_run
  · rw [treeDepth_eq]
    have e : (UInt64.ofBitVec chunks).toNat = chunks.toNat := rfl
    rw [e, ite_eq_left hbr]
  · rw [treeDepth_eq]
    have e : (UInt64.ofBitVec chunks).toNat = chunks.toNat := rfl
    rw [e, ite_eq_right hbr]
    by_cases h1 : chunks.toNat - 1 = 0
    · simp [h1, bitLen]
    · have hlt := chunks.isLt
      obtain ⟨h3, h4⟩ := clz_log2 64 (chunks.toNat - 1) (by omega) (by omega)
      simp only [h1, ite_false, bitLen]
      apply congrArg (fun v => [v])
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega

/-! ## The theorem is not vacuous -/

namespace Witness

def ret : Nat := 0x200000
def sp0 : Nat := 0x100000

/-- A call state with 256 bytes of stack around `RSP` and `chunks = 5` in `RAX`. -/
def s0 : State :=
  { regs := fun i => if i = 0 then 5 else if i = 4 then BitVec.ofNat 64 sp0 else 0,
    rip := BitVec.ofNat 64 Extracted.entry, flags := ⟨none, none, none, none, none, none⟩,
    xmm := fun _ => 0, mem := ⟨fun _ => 0, [⟨sp0 - 0x80, 0x100, true⟩]⟩ }

theorem hret : RetAddr Extracted.program ret := RetAddr.of_check (by decide)

theorem setup : CallSetup0 Extracted.entry [(5 : BitVec 64)] s0 :=
  ⟨rfl, rfl, by decide, by intro i h; simp at h; subst h; rfl, rfl⟩

theorem hpre : StackWritable s0 0 8 := ⟨by decide, by decide, by decide⟩

/-- The hypotheses of `correctness` hold together at a concrete call, and it returns. -/
theorem nonvacuous : ∃ (ret : Nat) (s : State) (chunks : BitVec 64),
    RetAddr Extracted.program ret ∧ CallSetup0 Extracted.entry [chunks] s ∧ StackWritable s 0 8 ∧
    Returns (Extracted.program.withExit ret) (s.setRet ret) (fun s' =>
      ABIReturn (s.setRet ret) s' ∧
        results 1 s' = [BitVec.ofNat 64 (FvSsz2.Model.treeDepth (UInt64.ofBitVec chunks))]) :=
  ⟨ret, s0, 5, hret, setup, hpre, (correctness 5) s0 setup hpre ret hret⟩

end Witness

end FvSsz2Machine.TreeDepth
