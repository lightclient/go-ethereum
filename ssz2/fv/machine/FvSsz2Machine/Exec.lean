import Janus

/-!
# Evaluating the AVX2 instructions of the kernel without their address function

Janus executes an instruction of its AVX extension as
`ExecAVX.exec s next pc (fun a => (ea s next a).toNat) i`: the executor receives the
effective-address computation as a function. The simplifier of `janus64_run` rewrites inside
that function for a symbolic address, also when the instruction has no memory operand, and
its side conditions there cannot be proved; in a context with many hypotheses that costs
seconds per instruction. The lemmas below evaluate the three forms the kernel uses
(`VPADDQ`/`VPANDN` on registers, `VPSLLQ`/`VPSRLQ` by a constant, `VPBROADCASTQ` from memory)
with a constant address function instead. They are definitional equalities, and they are
applied before the arguments are visited (`↓`).
-/

namespace FvSsz2Machine

open Janus.Amd64

/-- A packed-integer instruction on registers does not use the address function. -/
@[janus64_exec ↓] theorem exec_avx_pint_reg (op : PIntOp) (l d s1 n len : Nat) (s : State) :
    exec (.avx (.pint op l d s1 (.xmm n))) len s =
      ExecAVX.exec s (BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)) s.rip.toNat (fun _ => 0)
        (.pint op l d s1 (.xmm n)) := rfl

/-- A shift by an immediate count does not use the address function. -/
@[janus64_exec ↓] theorem exec_avx_pshift (op : PShiftOp) (e l d src imm len : Nat) (s : State) :
    exec (.avx (.pshift op e l d src imm)) len s =
      ExecAVX.exec s (BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)) s.rip.toNat (fun _ => 0)
        (.pshift op e l d src imm) := rfl

/-- A broadcast from memory uses the address function at its one operand. -/
@[janus64_exec ↓] theorem exec_avx_bcast_mem (e l d : Nat) (a : Addr) (len : Nat) (s : State) :
    exec (.avx (.bcast e l d (.mem a))) len s =
      ExecAVX.exec s (BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)) s.rip.toNat
        (fun _ => (ea s (BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)) a).toNat)
        (.bcast e l d (.mem a)) := rfl

end FvSsz2Machine
