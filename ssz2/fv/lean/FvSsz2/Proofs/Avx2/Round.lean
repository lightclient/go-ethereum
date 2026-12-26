import FvSsz2.Proofs.Avx2.Rows

/-!
# One AVX2 round

The assembly carries the column parities from one round to the next. First project
ROUND with arbitrary parity registers. Only then identify their values with the
input parities and hence the projected computation with EthLib's `round`.
-/

namespace FvSsz2.Proofs.Avx2

open Model
open EthLib.Cryptography.Hash.Keccak (State ROUNDS RC rotl theta rho pi round)

/-- PARITY XORs the five words in one column of the selected state. -/
private theorem parity_get (j : Fin 4) (a : Lanes4) (x : Fin 5) :
    (x4Parity a x)[j] = (column j a)[x.val] ^^^ (column j a)[x.val + 5] ^^^
      (column j a)[x.val + 10] ^^^ (column j a)[x.val + 15] ^^^ (column j a)[x.val + 20] := by
  simp only [x4Parity, xor_get, column_get]

/-- The five PARITY macros initialize the invariant needed for the first round. -/
theorem initial_parity (j : Fin 4) (a : Lanes4) :
    pick j #v[x4Parity a 0, x4Parity a 1, x4Parity a 2, x4Parity a 3, x4Parity a 4] =
      parity (column j a).toState := by
  simp only [pick_mk, parity_get]
  rfl

/-- Doubling in a 64-bit lane shifts left by one, with the same truncation. -/
private theorem double (x : UInt64) : x + x = x <<< 1 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]
  change (x.toNat + x.toNat) % 2 ^ 64 = x.toNat * 2 % 2 ^ 64
  rw [Nat.mul_two]

/-- THETA combines the left parity with the right parity rotated by one. -/
private theorem theta_get (j : Fin 4) (l r : Ymm) :
    (x4Theta l r)[j] = l[j] ^^^ rotl r[j] 1 := by
  simp only [x4Theta, vpaddq, vpsrlq, vpor, vpxor, Fin.getElem_fin, Vector.getElem_map,
    Vector.getElem_zipWith, double, rotl]
  rw [UInt64.xor_comm, UInt64.or_comm, show (64 - 1 : UInt64) = 63 by decide]

/-- LANE incorporates the theta mask before rotating the source word. -/
private theorem lane_get (j : Fin 4) (a : Lanes4) (i : Fin 25) (d : Ymm) (n : UInt64) :
    (x4Lane a i d n)[j] = rotl ((column j a)[i] ^^^ d[j]) n := by
  simp only [x4Lane, vpxor, vpor, vpsllq, vpsrlq, Fin.getElem_fin, Vector.getElem_zipWith,
    Vector.getElem_map, column_get, rotl]
  rw [UInt64.or_comm, UInt64.xor_comm]

/-- The unrotated first lane is the offset-zero case of rho. -/
private theorem lane_zero (j : Fin 4) (a : Lanes4) (d : Ymm) :
    (vpxor d a[0])[j] = rotl ((column j a)[0] ^^^ d[j]) 0 := by
  rw [xor_get, column_get, UInt64.xor_comm]
  unfold rotl
  rw [UInt64.shiftLeft_zero, UInt64.shiftRight_eq_shiftRight_mod,
    show ((64 - 0) % 64 : UInt64) = 0 by decide, UInt64.shiftRight_zero, UInt64.or_self]

/-- The five THETA results D0 through D4. -/
private def masks4 (c : Parity) : Parity :=
  #v[x4Theta c[4] c[1], x4Theta c[0] c[2], x4Theta c[1] c[3], x4Theta c[2] c[4],
     x4Theta c[3] c[0]]

/-- Theta masks computed from one state's saved parities. -/
private def masks (c : Row) : Row :=
  ⟨c.x4 ^^^ rotl c.x1 1, c.x0 ^^^ rotl c.x2 1, c.x1 ^^^ rotl c.x3 1,
   c.x2 ^^^ rotl c.x4 1, c.x3 ^^^ rotl c.x0 1⟩

/-- Each state gets masks computed only from its own saved parities. -/
private theorem pick_masks (j : Fin 4) (c : Parity) : pick j (masks4 c) = masks (pick j c) := by
  simp only [masks4, pick_mk, theta_get]
  rfl

/-- Each word in column `x` is XORed with the same mask `D[x]`. -/
private def applyMasks (s : State) (d : Row) : State :=
  ⟨s.a0 ^^^ d.x0, s.a1 ^^^ d.x1, s.a2 ^^^ d.x2, s.a3 ^^^ d.x3, s.a4 ^^^ d.x4,
   s.a5 ^^^ d.x0, s.a6 ^^^ d.x1, s.a7 ^^^ d.x2, s.a8 ^^^ d.x3, s.a9 ^^^ d.x4,
   s.a10 ^^^ d.x0, s.a11 ^^^ d.x1, s.a12 ^^^ d.x2, s.a13 ^^^ d.x3, s.a14 ^^^ d.x4,
   s.a15 ^^^ d.x0, s.a16 ^^^ d.x1, s.a17 ^^^ d.x2, s.a18 ^^^ d.x3, s.a19 ^^^ d.x4,
   s.a20 ^^^ d.x0, s.a21 ^^^ d.x1, s.a22 ^^^ d.x2, s.a23 ^^^ d.x3, s.a24 ^^^ d.x4⟩

/-- Given the parity invariant, the scalar mask computation is exactly theta. -/
private theorem masks_correct (s : State) : applyMasks s (masks (parity s)) = theta s := rfl

/-- The register operands and offsets for the first row of ROUND. -/
private def gather0 (a : Lanes4) (d : Parity) : Parity :=
  #v[vpxor d[0] a[0], x4Lane a 6 d[1] 44, x4Lane a 12 d[2] 43, x4Lane a 18 d[3] 21,
     x4Lane a 24 d[4] 14]

/-- The inputs to ROW at offset 5. -/
private def gather1 (a : Lanes4) (d : Parity) : Parity :=
  #v[x4Lane a 3 d[3] 28, x4Lane a 9 d[4] 20, x4Lane a 10 d[0] 3, x4Lane a 16 d[1] 45,
     x4Lane a 22 d[2] 61]

/-- The inputs to ROW at offset 10. -/
private def gather2 (a : Lanes4) (d : Parity) : Parity :=
  #v[x4Lane a 1 d[1] 1, x4Lane a 7 d[2] 6, x4Lane a 13 d[3] 25, x4Lane a 19 d[4] 8,
     x4Lane a 20 d[0] 18]

/-- The inputs to ROW at offset 15. -/
private def gather3 (a : Lanes4) (d : Parity) : Parity :=
  #v[x4Lane a 4 d[4] 27, x4Lane a 5 d[0] 36, x4Lane a 11 d[1] 10, x4Lane a 17 d[2] 15,
     x4Lane a 23 d[3] 56]

/-- The inputs to ROW at offset 20. -/
private def gather4 (a : Lanes4) (d : Parity) : Parity :=
  #v[x4Lane a 2 d[2] 62, x4Lane a 8 d[3] 55, x4Lane a 14 d[4] 39, x4Lane a 15 d[0] 41,
     x4Lane a 21 d[1] 2]

/-- The first row after rho and pi has source indices 0, 6, 12, 18, 24. -/
private theorem pick_gather0 (j : Fin 4) (a : Lanes4) (d : Parity) :
    pick j (gather0 a d) = row0 (pi (rho (applyMasks (column j a).toState (pick j d)))) := by
  simp only [gather0, pick_mk, lane_zero, lane_get]
  rfl

/-- The second row after rho and pi has source indices 3, 9, 10, 16, 22. -/
private theorem pick_gather1 (j : Fin 4) (a : Lanes4) (d : Parity) :
    pick j (gather1 a d) = row1 (pi (rho (applyMasks (column j a).toState (pick j d)))) := by
  simp only [gather1, pick_mk, lane_get]
  rfl

/-- The third row after rho and pi has source indices 1, 7, 13, 19, 20. -/
private theorem pick_gather2 (j : Fin 4) (a : Lanes4) (d : Parity) :
    pick j (gather2 a d) = row2 (pi (rho (applyMasks (column j a).toState (pick j d)))) := by
  simp only [gather2, pick_mk, lane_get]
  rfl

/-- The fourth row after rho and pi has source indices 4, 5, 11, 17, 23. -/
private theorem pick_gather3 (j : Fin 4) (a : Lanes4) (d : Parity) :
    pick j (gather3 a d) = row3 (pi (rho (applyMasks (column j a).toState (pick j d)))) := by
  simp only [gather3, pick_mk, lane_get]
  rfl

/-- The final row after rho and pi has source indices 2, 8, 14, 15, 21. -/
private theorem pick_gather4 (j : Fin 4) (a : Lanes4) (d : Parity) :
    pick j (gather4 a d) = row4 (pi (rho (applyMasks (column j a).toState (pick j d)))) := by
  simp only [gather4, pick_mk, lane_get]
  rfl

/-- Factoring ROUND into the five input rows and the stores does not change its operations. -/
private theorem round_rows (a out : Lanes4) (c : Parity) (rc : UInt64) :
    x4Round a out c rc =
      let d := masks4 c
      finish4 out rc (gather0 a d) (gather1 a d) (gather2 a d) (gather3 a d) (gather4 a d) := rfl

/-- Even for arbitrary saved parities, ROUND acts independently on the four states. -/
private theorem project_round (j : Fin 4) (a out : Lanes4) (c : Parity) (rc : UInt64) :
    project j (x4Round a out c rc) = finish (column j out) rc
      (pi (rho (applyMasks (column j a).toState (masks (pick j c))))) := by
  rw [round_rows, ← pick_masks]
  exact project_finish j out rc _ _ _ _ _ _ (pick_gather0 j a (masks4 c))
    (pick_gather1 j a (masks4 c)) (pick_gather2 j a (masks4 c))
    (pick_gather3 j a (masks4 c)) (pick_gather4 j a (masks4 c))

/-- With correct incoming parities, ROUND writes the EthLib round and its parities. -/
theorem round_correct (j : Fin 4) (a out : Lanes4) (c : Parity) (ir : Fin ROUNDS)
    (s : State) (ha : (column j a).toState = s) (hc : pick j c = parity s) :
    project j (x4Round a out c RC[ir]) = (Lanes.ofState (round ir s), parity (round ir s)) := by
  rw [project_round, ha, hc, masks_correct, finish_correct]
  rfl

end FvSsz2.Proofs.Avx2
