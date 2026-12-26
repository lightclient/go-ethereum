import FvSsz2Machine.Lanes

/-!
# One `ROUND` of the kernel, without a program

What the two round lemmas of the machine-code proof share: the frame that `Model.x4Round`
overwrites does not matter, what it means for five registers to hold a parity and for 800
bytes to hold 25 lanes, and the memory after the 26 stores of a `ROUND`.
-/

namespace FvSsz2Machine

open Janus
open Janus.Amd64 (Memory State)
open FvSsz2.Model

/-- The frame as `Model.keccakF1600x4` starts with it. -/
abbrev zeroLanes : Lanes4 := Vector.replicate 25 (Vector.replicate 4 0)

/-- `Model.x4Round` writes all 25 lanes of `out`: its result does not depend on `out`. -/
theorem x4Round_irrel (A T T' : Lanes4) (c : Parity) (r : UInt64) :
    x4Round A T c r = x4Round A T' c r := by
  apply Prod.ext
  · apply Vector.ext
    intro i hi
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i
        = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i =
        20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [x4Round, x4Row, Vector.getElem_set, Nat.reduceAdd, Nat.reduceEqDiff, ite_true,
        ite_false]
  · simp only [x4Round, x4Row]

/-- Setting all 25 entries of a vector, in order, gives the vector of the new entries. -/
theorem set25 {α : Type} (T : Vector α 25)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 : α)
        :
    (((((((((((((((((((((((((T.set 0 v0).set 1 v1).set 2 v2).set 3 v3).set 4 v4).set 5 v5).set 6
        v6).set 7 v7).set 8 v8).set 9 v9).set 10 v10).set 11 v11).set 12 v12).set 13 v13).set 14
        v14).set 15 v15).set 16 v16).set 17 v17).set 18 v18).set 19 v19).set 20 v20).set 21 v21).set
        22 v22).set 23 v23).set 24 v24) =
      #v[v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19,
          v20, v21, v22, v23, v24] := by
  apply Vector.ext
  intro i hi
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i =
      10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨
      i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

/-- `YMM0` to `YMM4` of `S` hold the parity `c`. -/
structure HoldsParity (S : State) (c : Parity) : Prop where
  x0 : S.xmm 0 = BitVec.ofNat 128 (enc c[0])
  y0 : S.ymmHi 0 = BitVec.ofNat 128 (enc c[0] / 340282366920938463463374607431768211456)
  x1 : S.xmm 1 = BitVec.ofNat 128 (enc c[1])
  y1 : S.ymmHi 1 = BitVec.ofNat 128 (enc c[1] / 340282366920938463463374607431768211456)
  x2 : S.xmm 2 = BitVec.ofNat 128 (enc c[2])
  y2 : S.ymmHi 2 = BitVec.ofNat 128 (enc c[2] / 340282366920938463463374607431768211456)
  x3 : S.xmm 3 = BitVec.ofNat 128 (enc c[3])
  y3 : S.ymmHi 3 = BitVec.ofNat 128 (enc c[3] / 340282366920938463463374607431768211456)
  x4 : S.xmm 4 = BitVec.ofNat 128 (enc c[4])
  y4 : S.ymmHi 4 = BitVec.ofNat 128 (enc c[4] / 340282366920938463463374607431768211456)

/-- The 25 vectors of 32 bytes at `p` hold the lanes `L`. -/
def HoldsLanes (m : Memory) (p : Nat) (L : Lanes4) : Prop :=
  ∀ i (hi : i < 25), m.readLE (p + 32 * i) 32 = enc L[i]

/-- `HoldsLanes` from its 25 instances, with the offsets as numerals. -/
theorem HoldsLanes.intro {m : Memory} {p : Nat} {L : Lanes4}
    (h0 : m.readLE p 32 = enc L[0])
    (h1 : m.readLE (p + 32) 32 = enc L[1])
    (h2 : m.readLE (p + 64) 32 = enc L[2])
    (h3 : m.readLE (p + 96) 32 = enc L[3])
    (h4 : m.readLE (p + 128) 32 = enc L[4])
    (h5 : m.readLE (p + 160) 32 = enc L[5])
    (h6 : m.readLE (p + 192) 32 = enc L[6])
    (h7 : m.readLE (p + 224) 32 = enc L[7])
    (h8 : m.readLE (p + 256) 32 = enc L[8])
    (h9 : m.readLE (p + 288) 32 = enc L[9])
    (h10 : m.readLE (p + 320) 32 = enc L[10])
    (h11 : m.readLE (p + 352) 32 = enc L[11])
    (h12 : m.readLE (p + 384) 32 = enc L[12])
    (h13 : m.readLE (p + 416) 32 = enc L[13])
    (h14 : m.readLE (p + 448) 32 = enc L[14])
    (h15 : m.readLE (p + 480) 32 = enc L[15])
    (h16 : m.readLE (p + 512) 32 = enc L[16])
    (h17 : m.readLE (p + 544) 32 = enc L[17])
    (h18 : m.readLE (p + 576) 32 = enc L[18])
    (h19 : m.readLE (p + 608) 32 = enc L[19])
    (h20 : m.readLE (p + 640) 32 = enc L[20])
    (h21 : m.readLE (p + 672) 32 = enc L[21])
    (h22 : m.readLE (p + 704) 32 = enc L[22])
    (h23 : m.readLE (p + 736) 32 = enc L[23])
    (h24 : m.readLE (p + 768) 32 = enc L[24]) :
    HoldsLanes m p L := by
  intro i hi
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5
  | 6, _ => exact h6
  | 7, _ => exact h7
  | 8, _ => exact h8
  | 9, _ => exact h9
  | 10, _ => exact h10
  | 11, _ => exact h11
  | 12, _ => exact h12
  | 13, _ => exact h13
  | 14, _ => exact h14
  | 15, _ => exact h15
  | 16, _ => exact h16
  | 17, _ => exact h17
  | 18, _ => exact h18
  | 19, _ => exact h19
  | 20, _ => exact h20
  | 21, _ => exact h21
  | 22, _ => exact h22
  | 23, _ => exact h23
  | 24, _ => exact h24
  | n + 25, h => exact absurd h (by omega)

/-- Frames compose when the second one changes a part of what the first one may change. -/
theorem MemFrame.trans_sub {m₀ m₁ m₂ : Memory} {rs : List (Nat × Nat)} {lo hi : Nat}
    (h₁ : MemFrame m₀ m₁ rs) (h₂ : MemFrame m₁ m₂ [(lo, hi)])
    (hsub : ∀ a n, Outside a n rs → a + n ≤ lo ∨ hi ≤ a) : MemFrame m₀ m₂ rs where
  readLE a n ho := by
    rw [h₂.readLE a n (by simp only [outside_cons, outside_nil, and_true]; exact hsub a n ho),
      h₁.readLE a n ho]
  accessible a n w := by rw [h₂.accessible, h₁.accessible]

/-- The memory after the 26 stores of one `ROUND(in, out, rc)` with `out` at `p`: `out[0]`
before the round constant is added (the value `w`), `out[1]` to `out[4]`, `out[0]`, and
`out[5]` to `out[24]`, in the order of the program. -/
def roundStores (m : Memory) (p w : Nat)
    (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 :
        Ymm) : Memory :=
  ((((((((((((((((((((((((((m.writeLE p 32 w).writeLE (p + 32) 32 (enc l1)).writeLE (p + 64) 32 (enc
      l2)).writeLE (p + 96) 32 (enc l3)).writeLE (p + 128) 32 (enc l4)).writeLE p 32 (enc
      l0)).writeLE (p + 160) 32 (enc l5)).writeLE (p + 192) 32 (enc l6)).writeLE (p + 224) 32 (enc
      l7)).writeLE (p + 256) 32 (enc l8)).writeLE (p + 288) 32 (enc l9)).writeLE (p + 320) 32 (enc
      l10)).writeLE (p + 352) 32 (enc l11)).writeLE (p + 384) 32 (enc l12)).writeLE (p + 416) 32
      (enc l13)).writeLE (p + 448) 32 (enc l14)).writeLE (p + 480) 32 (enc l15)).writeLE (p + 512)
      32 (enc l16)).writeLE (p + 544) 32 (enc l17)).writeLE (p + 576) 32 (enc l18)).writeLE (p +
      608) 32 (enc l19)).writeLE (p + 640) 32 (enc l20)).writeLE (p + 672) 32 (enc l21)).writeLE (p
      + 704) 32 (enc l22)).writeLE (p + 736) 32 (enc l23)).writeLE (p + 768) 32 (enc l24))

/-- After the stores of a round, the output buffer holds the lanes. -/
theorem holdsLanes_roundStores (m : Memory) (p w : Nat)
    (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 :
        Ymm) :
    HoldsLanes (roundStores m p w l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18
        l19 l20 l21 l22 l23 l24) p
      #v[l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19,
          l20, l21, l22, l23, l24] := by
  apply HoldsLanes.intro <;>
    (simp (disch := omega) only [roundStores, Janus.Arm64.Memory.readLE_writeLE_of_disjoint,
      Janus.Arm64.Memory.readLE_writeLE_self, enc_mod_bytes]; rfl)

/-- The stores of a round change the output buffer only. -/
theorem memFrame_roundStores (m : Memory) (p w : Nat)
    (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 :
        Ymm) :
    MemFrame m (roundStores m p w l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18
        l19 l20 l21 l22 l23 l24) [(p, p + 800)] where
  readLE a n ho := by
    simp only [outside_cons, outside_nil, and_true] at ho
    simp (disch := omega) only [roundStores, Janus.Arm64.Memory.readLE_writeLE_of_disjoint]
  accessible a n w := by
    simp only [roundStores, Janus.Arm64.Memory.accessible_writeLE]

end FvSsz2Machine
