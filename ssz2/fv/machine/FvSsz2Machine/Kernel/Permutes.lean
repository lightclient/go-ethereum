import FvSsz2Machine.Kernel
import FvSsz2.Proofs.Avx2

/-!
# `ssz2.keccakF1600x4` as compiled permutes four states with Keccak-f[1600]

`Kernel.correctness` says that the bytes of the function compute `Model.keccakF1600x4`, the
transcription of the assembly, for any 24 words at `rc`. `FvSsz2.Proofs.keccakF1600x4`
(`lean/FvSsz2/Proofs/Avx2.lean`) says that this transcription, with the round constants of the
package, applies `Model.f1600` to each of the four states. `permutes` joins the two.

**Guarantee** (`permutes`). For all `a` and `rc` and every ABI0 call state of the function that
satisfies `PermutesPre a rc` (`KernelPre`, and the 24 words at `rc` are the round constants),
and every admissible return address, the call returns without a fault, restores what ABI0
requires, and for every state `j < 4` and lane `i < 25` leaves in the 8 bytes at
`a + 32 * i + 8 * j` lane `i` of `Model.f1600` of state `j` of the call. Memory outside the 800
bytes at `a` and the frame of the function is unchanged (`PermutesPost`).
-/

namespace FvSsz2Machine.Kernel

open Janus Janus.Amd64 Janus.Amd64.GoABI Janus.Amd64.GoABI0 Janus.Amd64.Tactic
open FvSsz2Machine

/-- State `j` at `p` is state `j` of the lanes at `p`. -/
theorem stateAt_eq (m : Memory) (p : Nat) (j : Fin 4) :
    stateAt m p j = Vector.ofFn fun i : Fin 25 => (lanesAt m p)[i][j] := by
  apply Vector.ext
  intro i hi
  simp [stateAt, lanesAt]

/-- The words at `p`, when they are the round constants. -/
theorem wordsAt24_eq {m : Memory} {p : Nat}
    (h : ∀ k : Fin 24,
      m.readLE (p + 8 * k.val) 8 = (FvSsz2.Model.roundConstants[k.val]).toNat) :
    wordsAt24 m p = FvSsz2.Model.roundConstants := by
  apply Vector.ext
  intro k hk
  have hk' : m.readLE (p + 8 * k) 8 = (FvSsz2.Model.roundConstants[k]).toNat := h ⟨k, hk⟩
  simp only [wordsAt24, Vector.getElem_ofFn]
  rw [hk']
  exact UInt64.ofNat_toNat

/-- `KernelPre` does not depend on the return address. -/
theorem kernelPre_setRet (a rc : BitVec 64) : ∀ (s : State) (ret : Nat),
    CallSetupF Extracted.entry [a, rc] 0 s → RetAddr Extracted.program ret →
    KernelPre a rc s → KernelPre a rc (s.setRet ret) := by
  janus64_pre_setRet [KernelPre, StackCheckPasses, Janus.Amd64.GoABI.Buffer]

/-- `PermutesPre` does not depend on the return address: the words at `rc` are apart from the
slot that holds it. -/
theorem permutesPre_setRet (a rc : BitVec 64) : ∀ (s : State) (ret : Nat),
    CallSetupF Extracted.entry [a, rc] 0 s → RetAddr Extracted.program ret →
    PermutesPre a rc s → PermutesPre a rc (s.setRet ret) := by
  intro s ret hs hret ⟨hk, hsep, hrc⟩
  refine ⟨kernelPre_setRet a rc s ret hs hret hk, hsep, fun k => ?_⟩
  rw [Janus.Amd64.GoABI.readLE_setRet_of_disjoint (s := s) (ret := ret)
    (a := rc.toNat + 8 * k.val) (n := 8) (by have := k.isLt; omega)]
  exact hrc k

/-- With the round constants at `rc`, `KernelPost` is `PermutesPost`. -/
theorem permutesPost_of {a rc : BitVec 64} {s s' : State} (hp : PermutesPre a rc s)
    (hq : KernelPost a rc s s') : PermutesPost a s s' := by
  refine ⟨fun j i => ?_, hq.2⟩
  have h := hq.1 i j
  rw [wordsAt24_eq hp.2.2] at h
  have hc : (Vector.ofFn fun i : Fin 25 =>
      (FvSsz2.Model.keccakF1600x4 (lanesAt s.mem a.toNat) FvSsz2.Model.roundConstants)[i][j]) =
      FvSsz2.Model.f1600 (stateAt s.mem a.toNat j) := by
    rw [stateAt_eq]
    exact FvSsz2.Proofs.keccakF1600x4 (lanesAt s.mem a.toNat) j
  have hi : (FvSsz2.Model.f1600 (stateAt s.mem a.toNat j))[i.val] =
      (FvSsz2.Model.keccakF1600x4 (lanesAt s.mem a.toNat)
        FvSsz2.Model.roundConstants)[i.val][j.val] := by
    rw [← hc, Vector.getElem_ofFn]
    rfl
  rw [h, hi]

/-- **`ssz2.keccakF1600x4`, as compiled, applies Keccak-f[1600] to each of the four states**,
when the 24 words at `rc` are the round constants. -/
theorem permutes (a rc : BitVec 64) :
    Ensures0 Extracted.program Extracted.entry [a, rc] 0 (PermutesPre a rc) (PermutesPost a) :=
  (correctness a rc).mono (fun _ h => h.1) (fun _ _ hp hq => permutesPost_of hp hq)
    (hinv := permutesPre_setRet a rc)

/-! ## The theorem is not vacuous

The call state of `Kernel.Witness`, with the 24 round constants in the 192 bytes at `rc`. -/

namespace Permutes.Witness

def ret : Nat := 0x200000
def sp0 : Nat := 0x100000
def g0 : Nat := 0x300000
def tls0 : Nat := 0x400000
def abuf : Nat := 0x500000
def rcbuf : Nat := 0x600000

/-- The bytes of the witness memory: the argument words `a` and `rc` at `8(RSP)` and
`16(RSP)`, the `g` pointer in the thread-local slot, and the round constants, little-endian,
at `rcbuf`. -/
def bytes (x : Nat) : Byte :=
  if x = sp0 + 10 then 0x50 else if x = sp0 + 18 then 0x60 else if x = tls0 + 2 then 0x30
  else if rcbuf ≤ x ∧ x < rcbuf + 192 then
    BitVec.ofNat 8
      ((FvSsz2.Model.roundConstants.toArray.getD ((x - rcbuf) / 8) 0).toNat /
        256 ^ ((x - rcbuf) % 8))
  else 0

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

theorem hpre : PermutesPre 0x500000 0x600000 s0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold KernelPre StackCheckPasses Buffer
    decide
  · decide
  · decide +kernel

/-- All the hypotheses of `permutes` hold together at a concrete call, and it returns. -/
theorem nonvacuous : ∃ (ret : Nat) (s : State) (a rc : BitVec 64),
    RetAddr Extracted.program ret ∧
    CallSetupF Extracted.entry [a, rc] 0 s ∧
    PermutesPre a rc s ∧
    Returns (Extracted.program.withExit ret) (s.setRet ret)
      (fun s' => ABIReturn0 (s.setRet ret) s' ∧ PermutesPost a (s.setRet ret) s') :=
  ⟨ret, s0, 0x500000, 0x600000, hret, setup, hpre,
    (permutes 0x500000 0x600000) s0 setup hpre ret hret⟩

end Permutes.Witness

end FvSsz2Machine.Kernel
