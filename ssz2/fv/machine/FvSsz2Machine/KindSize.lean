import Extracted
import FvSsz2.Model.Basic

/-!
# `ssz2.Kind.size` as compiled

`func (k Kind) size() int` (value.go:54) is a `switch` over the nine kinds. The compiler turns
it into a tree of byte comparisons on `AL` (36 instructions, no frame) with one `MOVL $n, AX;
RET` per result.

**Guarantee** (`correctness`). For every value `x` of `RAX`, whose low byte is the kind
(`kindOf x`; a `uint8` argument leaves the other bits of the register unspecified), and every
Go call state in which the return address can be read, the call returns, obeys the ABI, and
leaves `Model.Kind.size (kindOf x)` in `RAX`.
-/

namespace FvSsz2Machine.KindSize

open Janus.Amd64 Janus.Amd64.GoABI Janus.Amd64.Tactic

/-- The `Kind` argument that a register value carries: its low byte. -/
def kindOf (x : BitVec 64) : FvSsz2.Model.Kind := UInt8.ofBitVec (x.setWidth 8)

/-- `Model.Kind.size` by the value of the byte. -/
theorem kindSize_eq (b : BitVec 8) :
    FvSsz2.Model.Kind.size (UInt8.ofBitVec b) =
      if b.toNat = 1 ∨ b.toNat = 2 then 1 else if b.toNat = 3 then 2 else if b.toNat = 4 then 4
      else if b.toNat = 5 then 8 else if b.toNat = 6 then 16 else if b.toNat = 7 then 32
      else if b.toNat = 8 then 40 else 0 := by
  have h : ∀ n, n < 256 → FvSsz2.Model.Kind.size (UInt8.ofBitVec (BitVec.ofNat 8 n)) =
      if n = 1 ∨ n = 2 then 1 else if n = 3 then 2 else if n = 4 then 4
      else if n = 5 then 8 else if n = 6 then 16 else if n = 7 then 32
      else if n = 8 then 40 else 0 := by decide +kernel
  have e := h b.toNat b.isLt
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at e

/-- A byte comparison `CMPB $c, AL; JEQ` as an equation of numbers. -/
theorem sub8_eq_zero (b c : BitVec 8) : (b - c = 0#8) = (b.toNat = c.toNat) := by
  apply propext
  constructor <;> intro h <;> bv_omega

theorem correctness (x : BitVec 64) :
    EnsuresResults Extracted.program Extracted.entry [x] 1
      (fun s => StackWritable s 0 8)
      (fun r => r = [BitVec.ofNat 64
        (FvSsz2.Model.Kind.size (kindOf x))]) := by
  janus64_ensures_old [Janus.Amd64.GoABI.StackWritable, Janus.Amd64.GoABI.regSP]
  intro ret hret s hs hpre
  janus64_intro hs
  obtain ⟨-, hnw, hacc⟩ := hpre
  simp only [regSP, Nat.sub_zero, Nat.zero_add] at hacc hnw
  janus64_run
  all_goals
    rw [kindOf, kindSize_eq]
    simp only [sub8_eq_zero] at *
    simp only [← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod] at *
    generalize x.toNat % 256 = n at *
    repeat' split
    all_goals first | rfl | (exfalso; omega)

/-! ## The theorem is not vacuous -/

namespace Witness

def ret : Nat := 0x200000
def sp0 : Nat := 0x100000

/-- A call state with 256 bytes of stack around `RSP` and, in `RAX`, the kind 5 (`KindUint64`)
below bits that do not belong to the argument. -/
def s0 : State :=
  { regs := fun i => if i = 0 then 0xab05 else if i = 4 then BitVec.ofNat 64 sp0 else 0,
    rip := BitVec.ofNat 64 Extracted.entry, flags := ⟨none, none, none, none, none, none⟩,
    xmm := fun _ => 0, mem := ⟨fun _ => 0, [⟨sp0 - 0x80, 0x100, true⟩]⟩ }

theorem hret : RetAddr Extracted.program ret := RetAddr.of_check (by decide)

theorem setup : CallSetup0 Extracted.entry [(0xab05 : BitVec 64)] s0 :=
  ⟨rfl, rfl, by decide, by intro i h; simp at h; subst h; rfl, rfl⟩

theorem hpre : StackWritable s0 0 8 := ⟨by decide, by decide, by decide⟩

/-- The hypotheses of `correctness` hold together at a concrete call, and it returns. -/
theorem nonvacuous : ∃ (ret : Nat) (s : State) (x : BitVec 64),
    RetAddr Extracted.program ret ∧ CallSetup0 Extracted.entry [x] s ∧ StackWritable s 0 8 ∧
    Returns (Extracted.program.withExit ret) (s.setRet ret) (fun s' =>
      ABIReturn (s.setRet ret) s' ∧
        results 1 s' = [BitVec.ofNat 64
          (FvSsz2.Model.Kind.size (kindOf x))]) :=
  ⟨ret, s0, 0xab05, hret, setup, hpre, (correctness 0xab05) s0 setup hpre ret hret⟩

end Witness

end FvSsz2Machine.KindSize
