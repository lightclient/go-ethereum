import Extracted
import FvSsz2Machine.Round
import FvSsz2Machine.Exec

/-!
# `ROUND(SI, DI, (BX))` of `ssz2.keccakF1600x4`, as compiled

The first `ROUND` of the loop body (hash_amd64.s:151) reads the state at `SI`, writes the
frame at `DI` and takes its round constant from `(BX)`. `roundA` runs its 215 instructions
from the loop head to the first instruction of the second `ROUND`.
-/

namespace FvSsz2Machine.Kernel

open Janus Janus.Amd64 Janus.Amd64.GoABI Janus.Amd64.Tactic
open FvSsz2.Model FvSsz2Machine

/-- The loop head: the first instruction of `ROUND(SI, DI, (BX))`. -/
abbrev head : Nat := Extracted.entry + 0xfc

/-- The first instruction of `ROUND(DI, SI, 8(BX))`. -/
abbrev mid : Nat := Extracted.entry + 0x5d0

-- One `janus64_run` executes the 215 instructions of the round; a split would need the
-- values of all sixteen vector registers at the cut as an invariant.
set_option maxHeartbeats 2000000 in
/-- From `head`, with the lanes `A` at `inp`, their parity `c` in `YMM0`-`YMM4` and the
round constant `r` at `(BX)`, the code reaches `mid` with `Model.x4Round A _ c r` in the
buffer at `out` and in `YMM0`-`YMM4`, having written nothing but the buffer at `out`. -/
theorem roundA (ret : Nat) (hret : RetAddr Extracted.program ret) (S : State) (inp out q : Nat)
    (A : Lanes4) (c : Parity) (r : UInt64)
    (hrip : S.rip = BitVec.ofNat 64 head)
    (hin : S.regs 6 = BitVec.ofNat 64 inp) (hout : S.regs 7 = BitVec.ofNat 64 out)
    (hbx : S.regs 3 = BitVec.ofNat 64 q)
    (hc : HoldsParity S c) (hA : HoldsLanes S.mem inp A) (hr : S.mem.readLE q 8 = r.toNat)
    (hacci : S.mem.accessible inp 800 false = true) (hacco : S.mem.accessible out 800 true = true)
    (haccq : S.mem.accessible q 16 false = true)
    (hbi : inp + 800 ≤ 2 ^ 48) (hbo : out + 800 ≤ 2 ^ 48) (hbq : q + 16 ≤ 2 ^ 48)
    (hdis : inp + 800 ≤ out ∨ out + 800 ≤ inp) (hdq : q + 16 ≤ out ∨ out + 800 ≤ q)
    {Q : Janus.Amd64.Outcome → Prop}
    (hk : ∀ S' : State, S'.rip = BitVec.ofNat 64 mid → S'.regs = S.regs →
      HoldsParity S' (x4Round A zeroLanes c r).2 →
      HoldsLanes S'.mem out (x4Round A zeroLanes c r).1 →
      MemFrame S.mem S'.mem [(out, out + 800)] →
      S'.fsBase = S.fsBase → S'.df = S.df → Reaches (Extracted.program.withExit ret) S' Q) :
    Reaches (Extracted.program.withExit ret) S Q := by
  obtain ⟨hx0, hy0, hx1, hy1, hx2, hy2, hx3, hy3, hx4, hy4⟩ := hc
  have hA0 : S.mem.readLE inp 32 = enc (A[0]'(by decide)) := hA 0 (by decide)
  have hA1 : S.mem.readLE (inp + 32) 32 = enc (A[1]'(by decide)) := hA 1 (by decide)
  have hA2 : S.mem.readLE (inp + 64) 32 = enc (A[2]'(by decide)) := hA 2 (by decide)
  have hA3 : S.mem.readLE (inp + 96) 32 = enc (A[3]'(by decide)) := hA 3 (by decide)
  have hA4 : S.mem.readLE (inp + 128) 32 = enc (A[4]'(by decide)) := hA 4 (by decide)
  have hA5 : S.mem.readLE (inp + 160) 32 = enc (A[5]'(by decide)) := hA 5 (by decide)
  have hA6 : S.mem.readLE (inp + 192) 32 = enc (A[6]'(by decide)) := hA 6 (by decide)
  have hA7 : S.mem.readLE (inp + 224) 32 = enc (A[7]'(by decide)) := hA 7 (by decide)
  have hA8 : S.mem.readLE (inp + 256) 32 = enc (A[8]'(by decide)) := hA 8 (by decide)
  have hA9 : S.mem.readLE (inp + 288) 32 = enc (A[9]'(by decide)) := hA 9 (by decide)
  have hA10 : S.mem.readLE (inp + 320) 32 = enc (A[10]'(by decide)) := hA 10 (by decide)
  have hA11 : S.mem.readLE (inp + 352) 32 = enc (A[11]'(by decide)) := hA 11 (by decide)
  have hA12 : S.mem.readLE (inp + 384) 32 = enc (A[12]'(by decide)) := hA 12 (by decide)
  have hA13 : S.mem.readLE (inp + 416) 32 = enc (A[13]'(by decide)) := hA 13 (by decide)
  have hA14 : S.mem.readLE (inp + 448) 32 = enc (A[14]'(by decide)) := hA 14 (by decide)
  have hA15 : S.mem.readLE (inp + 480) 32 = enc (A[15]'(by decide)) := hA 15 (by decide)
  have hA16 : S.mem.readLE (inp + 512) 32 = enc (A[16]'(by decide)) := hA 16 (by decide)
  have hA17 : S.mem.readLE (inp + 544) 32 = enc (A[17]'(by decide)) := hA 17 (by decide)
  have hA18 : S.mem.readLE (inp + 576) 32 = enc (A[18]'(by decide)) := hA 18 (by decide)
  have hA19 : S.mem.readLE (inp + 608) 32 = enc (A[19]'(by decide)) := hA 19 (by decide)
  have hA20 : S.mem.readLE (inp + 640) 32 = enc (A[20]'(by decide)) := hA 20 (by decide)
  have hA21 : S.mem.readLE (inp + 672) 32 = enc (A[21]'(by decide)) := hA 21 (by decide)
  have hA22 : S.mem.readLE (inp + 704) 32 = enc (A[22]'(by decide)) := hA 22 (by decide)
  have hA23 : S.mem.readLE (inp + 736) 32 = enc (A[23]'(by decide)) := hA 23 (by decide)
  have hA24 : S.mem.readLE (inp + 768) 32 = enc (A[24]'(by decide)) := hA 24 (by decide)
  clear hA
  have hk' : ∀ (S' : State) (p0 p1 p2 p3 p4 : Ymm) (w : Nat)
      (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 :
          Ymm),
      S'.rip = BitVec.ofNat 64 mid → S'.regs = S.regs →
      S'.xmm 0 = BitVec.ofNat 128 (enc p0) →
      S'.ymmHi 0 = BitVec.ofNat 128 (enc p0 / 340282366920938463463374607431768211456) →
      S'.xmm 1 = BitVec.ofNat 128 (enc p1) →
      S'.ymmHi 1 = BitVec.ofNat 128 (enc p1 / 340282366920938463463374607431768211456) →
      S'.xmm 2 = BitVec.ofNat 128 (enc p2) →
      S'.ymmHi 2 = BitVec.ofNat 128 (enc p2 / 340282366920938463463374607431768211456) →
      S'.xmm 3 = BitVec.ofNat 128 (enc p3) →
      S'.ymmHi 3 = BitVec.ofNat 128 (enc p3 / 340282366920938463463374607431768211456) →
      S'.xmm 4 = BitVec.ofNat 128 (enc p4) →
      S'.ymmHi 4 = BitVec.ofNat 128 (enc p4 / 340282366920938463463374607431768211456) →
      S'.mem = roundStores S.mem out w l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17
          l18 l19 l20 l21 l22 l23 l24 →
      #v[p0, p1, p2, p3, p4] = (x4Round A zeroLanes c r).2 →
      #v[l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19,
          l20, l21, l22, l23, l24] =
        (x4Round A zeroLanes c r).1 →
      S'.fsBase = S.fsBase → S'.df = S.df → Reaches (Extracted.program.withExit ret) S' Q := by
    intro S' p0 p1 p2 p3 p4 w l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19
        l20 l21 l22 l23 l24
      h1 h2 x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 hm hP hL
    refine hk S' h1 h2 (hP ▸ ⟨x0, y0, x1, y1, x2, y2, x3, y3, x4, y4⟩) ?_ ?_
    · rw [hm, ← hL]; exact holdsLanes_roundStores _ _ _ l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12
        l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24
    · rw [hm]; exact memFrame_roundStores _ _ _ l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14
        l15 l16 l17 l18 l19 l20 l21 l22 l23 l24
  clear hk
  janus64_run [hy0, hy1, hy2, hy3, hy4, enc_mod, enc_xor, enc_or, enc_add, enc_andn, enc_sll,
    enc_srl, enc_bcast] until [mid]
  refine hk' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ rfl rfl
  · simp only [x4Round, x4Row, x4Chi, x4Lane, x4Theta, Vector.getElem_mk, List.getElem_toArray,
      List.getElem_cons_zero, List.getElem_cons_succ, UInt64.reduceSub]
    rfl
  · simp only [x4Round, x4Row, x4Chi, x4Lane, x4Theta, Vector.getElem_mk, List.getElem_toArray,
      List.getElem_cons_zero, List.getElem_cons_succ, UInt64.reduceSub, Nat.reduceAdd, set25]
    rfl

end FvSsz2Machine.Kernel
