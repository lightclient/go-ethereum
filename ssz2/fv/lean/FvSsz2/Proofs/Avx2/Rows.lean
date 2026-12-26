import FvSsz2.Model.Avx2

/-!
# A single state in the AVX2 row macros

`column j` selects one of the four states. `pick j` does the same for five registers,
which hold either one row of the state or the running column parities.
-/

namespace FvSsz2.Proofs.Avx2

open Model
open EthLib.Cryptography.Hash.Keccak (State ROUNDS RC chi iota)

/-- State `j` of a four-way permutation. -/
def column (j : Fin 4) (a : Lanes4) : Lanes :=
  Vector.ofFn fun i : Fin 25 => a[i][j]

/-- Each lane of the selected state comes from the corresponding register. -/
theorem column_get (j : Fin 4) (a : Lanes4) (i : Nat) (hi : i < 25) :
    (column j a)[i] = a[i][j] := by
  simp only [column, Vector.getElem_ofFn, Fin.getElem_fin]

/-- A register write updates exactly one lane of each state. -/
private theorem column_set (j : Fin 4) (a : Lanes4) (i : Nat) (hi : i < 25) (w : Ymm) :
    column j (a.set i w) = (column j a).set i w[j] := by
  apply Vector.ext
  intro k hk
  simp only [column_get, Vector.getElem_set]
  split <;> rfl

/-- Converting to the named fields of a Keccak state and back preserves all lanes. -/
theorem of_to (a : Lanes) : Lanes.ofState a.toState = a := by
  apply Vector.ext
  intro i hi
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14
  | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 => rfl
  | _ + 25 => omega

/-- Five words, in order of increasing Keccak column number. -/
structure Row where
  x0 : UInt64
  x1 : UInt64
  x2 : UInt64
  x3 : UInt64
  x4 : UInt64

/-- The five words belonging to state `j` in a group of five registers. -/
def pick (j : Fin 4) (b : Parity) : Row :=
  ⟨b[0][j], b[1][j], b[2][j], b[3][j], b[4][j]⟩

/-- Projecting a literal group of registers projects its five entries. -/
theorem pick_mk (j : Fin 4) (a b c d e : Ymm) :
    pick j #v[a, b, c, d, e] = ⟨a[j], b[j], c[j], d[j], e[j]⟩ := rfl

/-- A partially written output state and its running parity, projected together. -/
def project (j : Fin 4) (z : Lanes4 × Parity) : Lanes × Row :=
  (column j z.1, pick j z.2)

/-- The XOR instruction acts independently on each word. -/
theorem xor_get (j : Fin 4) (a b : Ymm) : (vpxor a b)[j] = a[j] ^^^ b[j] := by
  simp only [vpxor, Fin.getElem_fin, Vector.getElem_zipWith]

/-- CHI uses the complement of its second argument, not its third. -/
private theorem chi_get (j : Fin 4) (a b c : Ymm) :
    (x4Chi a b c)[j] = a[j] ^^^ (~~~b[j] &&& c[j]) := by
  simp only [x4Chi, vpxor, vpandn, Fin.getElem_fin, Vector.getElem_zipWith]
  exact UInt64.xor_comm _ _

/-- Broadcast supplies the same round constant to every state. -/
private theorem broadcast_get (j : Fin 4) (rc : UInt64) : (vpbroadcastq rc)[j] = rc := by
  simp only [vpbroadcastq, Fin.getElem_fin, Vector.getElem_replicate]

/-- XOR another row into the running column parities. -/
def Row.add (c e : Row) : Row :=
  ⟨c.x0 ^^^ e.x0, c.x1 ^^^ e.x1, c.x2 ^^^ e.x2, c.x3 ^^^ e.x3, c.x4 ^^^ e.x4⟩

/-- The five applications of chi in a single row. -/
private def mix (b : Row) : Row :=
  ⟨b.x0 ^^^ (~~~b.x1 &&& b.x2), b.x1 ^^^ (~~~b.x2 &&& b.x3),
   b.x2 ^^^ (~~~b.x3 &&& b.x4), b.x3 ^^^ (~~~b.x4 &&& b.x0), b.x4 ^^^ (~~~b.x0 &&& b.x1)⟩

/-- Five consecutive stores, starting at index `i`. -/
private def putRow (a : Lanes) (i : Nat) (h : i + 4 < 25) (e : Row) : Lanes :=
  ((((a.set i e.x0).set (i + 1) e.x1).set (i + 2) e.x2).set (i + 3) e.x3).set (i + 4) e.x4

/-- The first row includes iota and initializes, rather than updates, the parity. -/
private def first (out : Lanes) (rc : UInt64) (b : Row) : Lanes × Row :=
  let e := mix b
  let e := { e with x0 := e.x0 ^^^ rc }
  (putRow out 0 (by decide) e, e)

/-- Each subsequent row extends the output and the parity by the same five words. -/
private def step (i : Nat) (h : i + 4 < 25) (z : Lanes × Row) (b : Row) : Lanes × Row :=
  let e := mix b
  (putRow z.1 i h e, z.2.add e)

/-- The inline first row of ROUND, including the broadcast and the store of lane zero. -/
def first4 (out : Lanes4) (rc : UInt64) (b : Parity) : Lanes4 × Parity :=
  let e0 := vpxor (x4Chi b[0] b[1] b[2]) (vpbroadcastq rc)
  let e1 := x4Chi b[1] b[2] b[3]
  let e2 := x4Chi b[2] b[3] b[4]
  let e3 := x4Chi b[3] b[4] b[0]
  let e4 := x4Chi b[4] b[0] b[1]
  (((((out.set 0 e0).set 1 e1).set 2 e2).set 3 e3).set 4 e4, #v[e0, e1, e2, e3, e4])

/-- The first five stores and the initial parity project to the scalar first row. -/
private theorem project_first (j : Fin 4) (out : Lanes4) (rc : UInt64) (b : Parity) :
    project j (first4 out rc b) = first (column j out) rc (pick j b) := by
  simp only [first4, project, column_set, pick_mk, xor_get, chi_get, broadcast_get]
  rfl

/-- ROW projects to the scalar stores and parity update. -/
private theorem project_row (j : Fin 4) (i : Nat) (h : i + 4 < 25)
    (z : Lanes4 × Parity) (b : Parity) :
    project j (x4Row z.1 z.2 i h b) = step i h (project j z) (pick j b) := by
  simp only [x4Row, project, column_set, pick_mk, xor_get, chi_get]
  rfl

/-- Row zero, before or after the row operations. -/
def row0 (s : State) : Row := ⟨s.a0, s.a1, s.a2, s.a3, s.a4⟩
/-- Row one. -/
def row1 (s : State) : Row := ⟨s.a5, s.a6, s.a7, s.a8, s.a9⟩
/-- Row two. -/
def row2 (s : State) : Row := ⟨s.a10, s.a11, s.a12, s.a13, s.a14⟩
/-- Row three. -/
def row3 (s : State) : Row := ⟨s.a15, s.a16, s.a17, s.a18, s.a19⟩
/-- Row four. -/
def row4 (s : State) : Row := ⟨s.a20, s.a21, s.a22, s.a23, s.a24⟩

/-- The five parities used by theta, accumulated in row order. -/
def parity (s : State) : Row :=
  ((((row0 s).add (row1 s)).add (row2 s)).add (row3 s)).add (row4 s)

/-- The store and parity part of ROUND, given the five rows after pi. -/
def finish4 (out : Lanes4) (rc : UInt64) (b0 b1 b2 b3 b4 : Parity) : Lanes4 × Parity :=
  let z := first4 out rc b0
  let z := x4Row z.1 z.2 5 (by decide) b1
  let z := x4Row z.1 z.2 10 (by decide) b2
  let z := x4Row z.1 z.2 15 (by decide) b3
  x4Row z.1 z.2 20 (by decide) b4

/-- The scalar row operations on a state after pi. -/
def finish (out : Lanes) (rc : UInt64) (s : State) : Lanes × Row :=
  let z := first out rc (row0 s)
  let z := step 5 (by decide) z (row1 s)
  let z := step 10 (by decide) z (row2 s)
  let z := step 15 (by decide) z (row3 s)
  step 20 (by decide) z (row4 s)

/-- Five projected input rows suffice to determine the state and parity written by ROUND. -/
theorem project_finish (j : Fin 4) (out : Lanes4) (rc : UInt64) (b0 b1 b2 b3 b4 : Parity)
    (s : State) (h0 : pick j b0 = row0 s) (h1 : pick j b1 = row1 s)
    (h2 : pick j b2 = row2 s) (h3 : pick j b3 = row3 s) (h4 : pick j b4 = row4 s) :
    project j (finish4 out rc b0 b1 b2 b3 b4) = finish (column j out) rc s := by
  simp only [finish4, project_row, project_first, h0, h1, h2, h3, h4, finish]

/-- The five rows overwrite the entire destination, regardless of its previous contents. -/
private theorem put_all (out : Lanes) (s : State) :
    putRow (putRow (putRow (putRow (putRow out 0 (by decide) (row0 s))
      5 (by decide) (row1 s)) 10 (by decide) (row2 s)) 15 (by decide) (row3 s))
        20 (by decide) (row4 s) = Lanes.ofState s := by
  apply Vector.ext
  intro i hi
  simp only [putRow, Vector.getElem_set]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14
  | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 => rfl
  | _ + 25 => omega

/-- The scalar row operations implement chi and iota and save the parity of their result. -/
theorem finish_correct (out : Lanes) (ir : Fin ROUNDS) (s : State) :
    finish out RC[ir] s = (Lanes.ofState (iota ir (chi s)), parity (iota ir (chi s))) := by
  apply Prod.ext
  · exact put_all out (iota ir (chi s))
  · rfl

end FvSsz2.Proofs.Avx2
