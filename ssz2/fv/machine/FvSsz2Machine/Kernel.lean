import FvSsz2Machine.Spec
import FvSsz2Machine.Kernel.Loop

/-!
# `ssz2.keccakF1600x4` as compiled: the theorem

`github.com/ethereum/go-ethereum/ssz2.keccakF1600x4.abi0` is the code that the assembler and
the linker made of hash_amd64.s:138-158 (2760 bytes; `Extracted.program` holds them, copied
from the harness binary).

**Guarantee** (`correctness`). For all `a` and `rc` and every ABI0 call state of the function
that satisfies `KernelPre a rc`, and every admissible return address, the call returns to that
address without a fault, restores `RSP`, `RBP`, the `FS` base and `DF` (`ABIReturn0`), and
leaves in the 800 bytes at `a` the lanes of `FvSsz2.Model.keccakF1600x4` applied to the
`[25][4]uint64` at `a` and the `[24]uint64` at `rc` of the call state. Memory outside those
800 bytes and outside the 808 bytes below the `RSP` of the call is unchanged (`KernelPost`).

**How.** `run` executes the prologue and the five `PARITY` macros up to the loop head, where
the invariant `At head` holds with 12 iterations left; `loop` does the rest.
-/

namespace FvSsz2Machine.Kernel

open Janus Janus.Amd64 Janus.Amd64.GoABI Janus.Amd64.GoABI0 Janus.Amd64.Tactic
open FvSsz2.Model FvSsz2Machine

/-- The lanes that `lanesAt` reads are the ones in memory. -/
theorem holdsLanes_lanesAt (m : Memory) (p : Nat) : HoldsLanes m p (lanesAt m p) := by
  intro i hi
  refine readLE_eq_enc fun j hj => ?_
  have hlt : m.readLE (p + 32 * i + 8 * j) 8 < 2 ^ 64 := by
    have := Janus.Arm64.Memory.readLE_lt m (p + 32 * i + 8 * j) 8
    simpa using this
  simp only [lanesAt, Vector.getElem_ofFn, UInt64.toNat_ofNat']
  exact (Nat.mod_eq_of_lt hlt).symm

/-- The words that `wordsAt24` reads are the ones in memory. -/
theorem readLE_wordsAt24 (m : Memory) (p : Nat) (j : Nat) (hj : j < 24) :
    m.readLE (p + 8 * j) 8 = (wordsAt24 m p)[j].toNat := by
  have hlt : m.readLE (p + 8 * j) 8 < 2 ^ 64 := by
    have := Janus.Arm64.Memory.readLE_lt m (p + 8 * j) 8
    simpa using this
  simp only [wordsAt24, Vector.getElem_ofFn, UInt64.toNat_ofNat']
  exact (Nat.mod_eq_of_lt hlt).symm

/-- `HoldsParity` from the five register values. -/
theorem HoldsParity.of5 {S : State} (p0 p1 p2 p3 p4 : Ymm)
    (x0 : S.xmm 0 = BitVec.ofNat 128 (enc p0))
    (y0 : S.ymmHi 0 = BitVec.ofNat 128 (enc p0 / 340282366920938463463374607431768211456))
    (x1 : S.xmm 1 = BitVec.ofNat 128 (enc p1))
    (y1 : S.ymmHi 1 = BitVec.ofNat 128 (enc p1 / 340282366920938463463374607431768211456))
    (x2 : S.xmm 2 = BitVec.ofNat 128 (enc p2))
    (y2 : S.ymmHi 2 = BitVec.ofNat 128 (enc p2 / 340282366920938463463374607431768211456))
    (x3 : S.xmm 3 = BitVec.ofNat 128 (enc p3))
    (y3 : S.ymmHi 3 = BitVec.ofNat 128 (enc p3 / 340282366920938463463374607431768211456))
    (x4 : S.xmm 4 = BitVec.ofNat 128 (enc p4))
    (y4 : S.ymmHi 4 = BitVec.ofNat 128 (enc p4 / 340282366920938463463374607431768211456)) :
    HoldsParity S #v[p0, p1, p2, p3, p4] :=
  ⟨x0, y0, x1, y1, x2, y2, x3, y3, x4, y4⟩

/-- `Done` with the result of the loop is `KernelPost`. -/
theorem kernelPost_of_done {a rc : BitVec 64} {s s' : State} (hsp : 808 ≤ (s.regs 4).toNat)
    (h : Done s s' ((s.regs 4).toNat - 808) a.toNat
      (keccakF1600x4 (lanesAt s.mem a.toNat) (wordsAt24 s.mem rc.toNat))) :
    KernelPost a rc s s' := by
  refine ⟨fun i j => readLE_lane (h.1 i.val i.isLt) j.isLt, ?_⟩
  have e : (s.regs 4).toNat - 808 + 808 = (s.regs 4).toNat := by omega
  have h2 := h.2
  rwa [e] at h2

-- The run is the prologue and the 25 loads of the five `PARITY` macros (36 instructions).
set_option maxHeartbeats 2000000 in
/-- The call returns, in the form that `janus64_ensures_old` asks for: the call state holds
the return address. -/
theorem run (a rc : BitVec 64) (ret : Nat) (hret : RetAddr Extracted.program ret) (s : State)
    (hs : CallSetup0 (Extracted.program.withExit ret) Extracted.entry [a, rc] 0 s)
    (hpre : KernelPre a rc s) :
    Returns (Extracted.program.withExit ret) s
      (fun s' => ABIReturn0 s s' ∧ KernelPost a rc s s') := by
  obtain ⟨⟨hf1, hf3, hf4, hg2, hg3, hg4⟩, hsp, hst, ⟨ha1, ha2⟩, ⟨hr1, hr2⟩, haf, hrf,
    hra⟩ := hpre
  have hg1 := Janus.Arm64.Memory.accessible_bound _ hg2
  janus64_intro0 hs
  obtain ⟨A, hAe⟩ : ∃ A, A = lanesAt s.mem a.toNat := ⟨_, rfl⟩
  obtain ⟨RC, hRCe⟩ : ∃ RC, RC = wordsAt24 s.mem rc.toNat := ⟨_, rfl⟩
  have hA : HoldsLanes s.mem a.toNat A := hAe ▸ holdsLanes_lanesAt s.mem a.toNat
  have hRC : ∀ j (hj : j < 24), s.mem.readLE (rc.toNat + 8 * j) 8 = RC[j].toNat :=
    hRCe ▸ readLE_wordsAt24 s.mem rc.toNat
  have henv : Env s ret ((s.regs 4).toNat - 808) a.toNat rc.toNat := by
    have e : (s.regs 4).toNat - 808 + 808 = (s.regs 4).toNat := by omega
    refine ⟨by omega, by omega, hst, by rw [e]; exact h_facc, ha1, ha2, hr1, hr2, by omega,
      by omega, hra, by rw [e]; exact h_ret⟩
  have hsuff : Reaches (Extracted.program.withExit ret) s
      (IsReturn fun s' => ABIReturn0 s s' ∧
        Done s s' ((s.regs 4).toNat - 808) a.toNat (keccakF1600x4 A RC)) := by
    have hA0 : s.mem.readLE a.toNat 32 = enc (A[0]'(by decide)) := hA 0 (by decide)
    have hA1 : s.mem.readLE (a.toNat + 32) 32 = enc (A[1]'(by decide)) := hA 1 (by decide)
    have hA2 : s.mem.readLE (a.toNat + 64) 32 = enc (A[2]'(by decide)) := hA 2 (by decide)
    have hA3 : s.mem.readLE (a.toNat + 96) 32 = enc (A[3]'(by decide)) := hA 3 (by decide)
    have hA4 : s.mem.readLE (a.toNat + 128) 32 = enc (A[4]'(by decide)) := hA 4 (by decide)
    have hA5 : s.mem.readLE (a.toNat + 160) 32 = enc (A[5]'(by decide)) := hA 5 (by decide)
    have hA6 : s.mem.readLE (a.toNat + 192) 32 = enc (A[6]'(by decide)) := hA 6 (by decide)
    have hA7 : s.mem.readLE (a.toNat + 224) 32 = enc (A[7]'(by decide)) := hA 7 (by decide)
    have hA8 : s.mem.readLE (a.toNat + 256) 32 = enc (A[8]'(by decide)) := hA 8 (by decide)
    have hA9 : s.mem.readLE (a.toNat + 288) 32 = enc (A[9]'(by decide)) := hA 9 (by decide)
    have hA10 : s.mem.readLE (a.toNat + 320) 32 = enc (A[10]'(by decide)) := hA 10 (by decide)
    have hA11 : s.mem.readLE (a.toNat + 352) 32 = enc (A[11]'(by decide)) := hA 11 (by decide)
    have hA12 : s.mem.readLE (a.toNat + 384) 32 = enc (A[12]'(by decide)) := hA 12 (by decide)
    have hA13 : s.mem.readLE (a.toNat + 416) 32 = enc (A[13]'(by decide)) := hA 13 (by decide)
    have hA14 : s.mem.readLE (a.toNat + 448) 32 = enc (A[14]'(by decide)) := hA 14 (by decide)
    have hA15 : s.mem.readLE (a.toNat + 480) 32 = enc (A[15]'(by decide)) := hA 15 (by decide)
    have hA16 : s.mem.readLE (a.toNat + 512) 32 = enc (A[16]'(by decide)) := hA 16 (by decide)
    have hA17 : s.mem.readLE (a.toNat + 544) 32 = enc (A[17]'(by decide)) := hA 17 (by decide)
    have hA18 : s.mem.readLE (a.toNat + 576) 32 = enc (A[18]'(by decide)) := hA 18 (by decide)
    have hA19 : s.mem.readLE (a.toNat + 608) 32 = enc (A[19]'(by decide)) := hA 19 (by decide)
    have hA20 : s.mem.readLE (a.toNat + 640) 32 = enc (A[20]'(by decide)) := hA 20 (by decide)
    have hA21 : s.mem.readLE (a.toNat + 672) 32 = enc (A[21]'(by decide)) := hA 21 (by decide)
    have hA22 : s.mem.readLE (a.toNat + 704) 32 = enc (A[22]'(by decide)) := hA 22 (by decide)
    have hA23 : s.mem.readLE (a.toNat + 736) 32 = enc (A[23]'(by decide)) := hA 23 (by decide)
    have hA24 : s.mem.readLE (a.toNat + 768) 32 = enc (A[24]'(by decide)) := hA 24 (by decide)
    janus64_run [enc_mod, enc_xor] until [head]
    have e8 : (s.regs 4).toNat - 808 + 800 = (s.regs 4).toNat - 8 := by omega
    have hrsp : s.regs 4 - 808#64 = BitVec.ofNat 64 ((s.regs 4).toNat - 808) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    refine Reaches.mono (loop hret henv hRC 11 _ 0 A zeroLanes #v[_, _, _, _, _] rfl
      ⟨rfl, rfl, ?_, hrsp, ?_, hrsp,
        HoldsParity.of5 _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_, ?_, ?_, rfl,
        h_df.symm⟩) ?_
    · show rc = BitVec.ofNat 64 (rc.toNat + 16 * 0)
      simp
    · show a = BitVec.ofNat 64 a.toNat
      simp
    · intro i hi
      show (s.mem.writeLE ((s.regs 4).toNat - 8) 8 (s.regs 5).toNat).readLE
        (a.toNat + 32 * i) 32 = _
      rw [Janus.Arm64.Memory.readLE_writeLE_of_disjoint _ _ (by omega)]
      exact hA i hi
    · constructor
      · intro x m ho
        simp only [outside_cons, outside_nil, and_true] at ho
        exact Janus.Arm64.Memory.readLE_writeLE_of_disjoint _ _ (by omega)
      · intro x m w
        exact Janus.Arm64.Memory.accessible_writeLE _ _ _ _ _ _ _
    · show (s.mem.writeLE ((s.regs 4).toNat - 8) 8 (s.regs 5).toNat).readLE
        ((s.regs 4).toNat - 808 + 800) 8 = _
      rw [e8, Janus.Arm64.Memory.readLE_writeLE_self]
      exact Nat.mod_eq_of_lt (by have := (s.regs 5).isLt; simpa using this)
    · intro o ho
      have hc : x4Loop RC (11 + 1) 0 A zeroLanes
          #v[vpxor (vpxor (vpxor (vpxor A[0] A[5]) A[10]) A[15]) A[20],
            vpxor (vpxor (vpxor (vpxor A[1] A[6]) A[11]) A[16]) A[21],
            vpxor (vpxor (vpxor (vpxor A[2] A[7]) A[12]) A[17]) A[22],
            vpxor (vpxor (vpxor (vpxor A[3] A[8]) A[13]) A[18]) A[23],
            vpxor (vpxor (vpxor (vpxor A[4] A[9]) A[14]) A[19]) A[24]] = keccakF1600x4 A RC := rfl
      rw [← hc]
      exact ho
  subst hAe hRCe
  apply returns_of_reaches
  refine Reaches.mono hsuff ?_
  intro o ho
  cases o with
  | returned s' => exact ⟨ho.1, kernelPost_of_done hsp ho.2⟩
  | stub _ _ _ => exact ho.elim

/-- **`ssz2.keccakF1600x4`, as compiled, computes `Model.keccakF1600x4`.** For every call
that satisfies `KernelPre`, the machine code returns and `KernelPost` holds. -/
theorem correctness (a rc : BitVec 64) :
    Ensures0 Extracted.program Extracted.entry [a, rc] 0 (KernelPre a rc) (KernelPost a rc) := by
  janus64_ensures_old [KernelPre, StackCheckPasses, Janus.Amd64.GoABI.Buffer]
  intro ret hret s hs hpre
  exact run a rc ret hret s hs hpre

/-! ## The theorem is not vacuous

A concrete call state that satisfies every hypothesis of `correctness`: a stack of 1280 bytes
around `RSP = 0x100000`, the `g` at `0x300000` (its `stackguard0` is zero), the thread-local
slot at `0x400000` holding that `g`, 1024 writable bytes at `a = 0x500000` and 256 readable
bytes at `rc = 0x600000`, all zero. -/

namespace Witness

def ret : Nat := 0x200000
def sp0 : Nat := 0x100000
def g0 : Nat := 0x300000
def tls0 : Nat := 0x400000
def abuf : Nat := 0x500000
def rcbuf : Nat := 0x600000

/-- The bytes of the witness memory: the argument words `a` and `rc` at `8(RSP)` and
`16(RSP)`, and the `g` pointer in the thread-local slot. -/
def bytes (x : Nat) : Byte :=
  if x = sp0 + 10 then 0x50 else if x = sp0 + 18 then 0x60 else if x = tls0 + 2 then 0x30 else 0

def s0 : State :=
  { regs := fun i => if i = 4 then BitVec.ofNat 64 sp0 else 0,
    rip := BitVec.ofNat 64 Extracted.entry, flags := ⟨none, none, none, none, none, none⟩,
    xmm := fun _ => 0,
    mem := ⟨bytes, [⟨sp0 - 0x400, 0x500, true⟩, ⟨g0, 0x100, false⟩, ⟨tls0, 0x100, false⟩,
      ⟨abuf, 0x400, true⟩, ⟨rcbuf, 0x100, false⟩]⟩,
    fsBase := BitVec.ofNat 64 (tls0 + 8) }

theorem hret : RetAddr Extracted.program ret := RetAddr.of_check (by decide)

theorem setup : CallSetupF Extracted.entry [(0x500000 : BitVec 64), 0x600000] 0 s0 :=
  ⟨rfl, by
    intro i h
    simp only [List.length_cons, List.length_nil] at h
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact (by decide : s0.mem.readLE ((s0.regs 4).toNat + 8 + 8 * 0) 8 =
        ((0x500000 : BitVec 64)).toNat)
    · exact (by decide : s0.mem.readLE ((s0.regs 4).toNat + 8 + 8 * 1) 8 =
        ((0x600000 : BitVec 64)).toNat),
   ⟨by decide, by decide⟩, rfl⟩

theorem hpre : KernelPre 0x500000 0x600000 s0 := by
  unfold KernelPre StackCheckPasses Buffer
  decide

/-- All the hypotheses of `correctness` hold together at a concrete call, and it returns. -/
theorem nonvacuous : ∃ (ret : Nat) (s : State) (a rc : BitVec 64),
    RetAddr Extracted.program ret ∧
    CallSetupF Extracted.entry [a, rc] 0 s ∧
    KernelPre a rc s ∧
    Returns (Extracted.program.withExit ret) (s.setRet ret)
      (fun s' => ABIReturn0 (s.setRet ret) s' ∧ KernelPost a rc (s.setRet ret) s') :=
  ⟨ret, s0, 0x500000, 0x600000, hret, setup, hpre,
    (correctness 0x500000 0x600000) s0 setup hpre ret hret⟩

end Witness

end FvSsz2Machine.Kernel
