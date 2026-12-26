import FvSsz2Machine.Kernel.RoundB

/-!
# The loop of `ssz2.keccakF1600x4`, as compiled

    loop:
        ROUND(SI, DI, (BX))
        ROUND(DI, SI, 8(BX))
        ADDQ $16, BX
        DECQ CX
        JNE  loop

        VZEROUPPER
        RET

`loop` is the invariant at the loop head, by induction on the iterations left: one iteration
is `roundA`, `roundB` and the three instructions that follow (`tail_back`), the last one ends
with the epilogue (`tail_exit`). The result is `Model.x4Loop`.
-/

namespace FvSsz2Machine.Kernel

open Janus Janus.Amd64 Janus.Amd64.GoABI Janus.Amd64.GoABI0 Janus.Amd64.Tactic
open FvSsz2.Model FvSsz2Machine

/-- What the loop needs of the call state `s` (which holds the return address `ret`): the
frame is the 808 bytes at `f`, below the return address; `a` and `q` are the two arguments;
everything is mapped and the three ranges are apart. -/
structure Env (s : State) (ret f a q : Nat) : Prop where
  sp : (s.regs 4).toNat = f + 808
  fb : f + 832 ≤ 2 ^ 48
  accf : s.mem.accessible f 808 true = true
  accr : s.mem.accessible (f + 808) 24 true = true
  ab : a + 800 ≤ 2 ^ 48
  acca : s.mem.accessible a 800 true = true
  qb : q + 192 ≤ 2 ^ 48
  accq : s.mem.accessible q 192 false = true
  a_f : a + 800 ≤ f ∨ f + 816 ≤ a
  q_f : q + 192 ≤ f ∨ f + 808 ≤ q
  q_a : q + 192 ≤ a ∨ a + 800 ≤ q
  ret : s.mem.readLE (f + 808) 8 = ret

/-- The state `S` at `pc`, with `n + 1` iterations left after `k`: the registers of the loop,
the lanes `A` at `a` with their parity `c` in `YMM0`-`YMM4`, and a memory that differs from
the one of the call state `s` in `*a` and in the frame only. -/
structure At (pc : Nat) (s S : State) (f a q : Nat) (A : Lanes4) (c : Parity) (n k : Nat) :
    Prop where
  rip : S.rip = BitVec.ofNat 64 pc
  cx : S.regs 1 = BitVec.ofNat 64 (n + 1)
  bx : S.regs 3 = BitVec.ofNat 64 (q + 16 * k)
  rsp : S.regs 4 = BitVec.ofNat 64 f
  si : S.regs 6 = BitVec.ofNat 64 a
  di : S.regs 7 = BitVec.ofNat 64 f
  par : HoldsParity S c
  lanes : HoldsLanes S.mem a A
  frame : MemFrame s.mem S.mem [(a, a + 800), (f, f + 808)]
  bp : S.mem.readLE (f + 800) 8 = (s.regs 5).toNat
  fs : S.fsBase = s.fsBase
  df : S.df = s.df

/-- What the return state `s'` provides: the lanes `R` at `a`, and a memory that differs from
the one of the call state in `*a` and in the frame only. -/
def Done (s s' : State) (f a : Nat) (R : Lanes4) : Prop :=
  HoldsLanes s'.mem a R ∧ MemFrame s.mem s'.mem [(a, a + 800), (f, f + 808)]

/-- One iteration of `Model.x4Loop`, with the frame of each round replaced by `zeroLanes`. -/
theorem x4Loop_succ (RC : Vector UInt64 24) (n k : Nat) (A T : Lanes4) (c : Parity) :
    x4Loop RC (n + 1) k A T c =
      x4Loop RC n (k + 1)
        (x4Round (x4Round A zeroLanes c (RC.toArray.getD (2 * k) 0)).1 zeroLanes
          (x4Round A zeroLanes c (RC.toArray.getD (2 * k) 0)).2
          (RC.toArray.getD (2 * k + 1) 0)).1
        (x4Round A zeroLanes c (RC.toArray.getD (2 * k) 0)).1
        (x4Round (x4Round A zeroLanes c (RC.toArray.getD (2 * k) 0)).1 zeroLanes
          (x4Round A zeroLanes c (RC.toArray.getD (2 * k) 0)).2
          (RC.toArray.getD (2 * k + 1) 0)).2 := by
  rw [x4Loop, x4Round_irrel A T zeroLanes]
  rcases x4Round A zeroLanes c (RC.toArray.getD (2 * k) 0) with ⟨T1, c1⟩
  show (match x4Round T1 A c1 (RC.toArray.getD (2 * k + 1) 0) with
    | (a, c) => x4Loop RC n (k + 1) a T1 c) = _
  rw [x4Round_irrel T1 A zeroLanes]

/-- A round constant, read from a memory that differs from the one of the call state in `*a`
and in the frame only. -/
theorem rc_read {s : State} {ret f a q : Nat} (henv : Env s ret f a q) {RC : Vector UInt64 24}
    (hRC : ∀ j (hj : j < 24), s.mem.readLE (q + 8 * j) 8 = RC[j].toNat) {M : Memory}
    (hfr : MemFrame s.mem M [(a, a + 800), (f, f + 808)]) {j : Nat} (hj : j < 24) :
    M.readLE (q + 8 * j) 8 = (RC.toArray.getD j 0).toNat := by
  have h1 := henv.q_f
  have h2 := henv.q_a
  rw [hfr.readLE _ _ (by simp only [outside_cons, outside_nil, and_true]; omega), hRC j hj]
  simp [Array.getD, hj]

/-- The two rounds of one iteration: from the loop head to `ADDQ $16, BX`. -/
theorem body {s : State} {ret f a q : Nat} (hret : RetAddr Extracted.program ret)
    (henv : Env s ret f a q) {RC : Vector UInt64 24}
    (hRC : ∀ j (hj : j < 24), s.mem.readLE (q + 8 * j) 8 = RC[j].toNat)
    {S : State} {A : Lanes4} {c : Parity} {n k : Nat} (hk : n + 1 + k = 12)
    (hS : At head s S f a q A c n k) {Q : Janus.Amd64.Outcome → Prop}
    (hcont : ∀ S' : State,
      At tail s S' f a q
        (x4Round (x4Round A zeroLanes c (RC.toArray.getD (2 * k) 0)).1 zeroLanes
          (x4Round A zeroLanes c (RC.toArray.getD (2 * k) 0)).2
          (RC.toArray.getD (2 * k + 1) 0)).1
        (x4Round (x4Round A zeroLanes c (RC.toArray.getD (2 * k) 0)).1 zeroLanes
          (x4Round A zeroLanes c (RC.toArray.getD (2 * k) 0)).2
          (RC.toArray.getD (2 * k + 1) 0)).2 n k →
      Reaches (Extracted.program.withExit ret) S' Q) :
    Reaches (Extracted.program.withExit ret) S Q := by
  obtain ⟨hrip, hcx, hbx, hrsp, hsi, hdi, hpar, hlanes, hfr, hbp, hfs, hdf⟩ := hS
  obtain ⟨hsp, hfb, haccf, haccr, hab, hacca, hqb, haccq, haf, hqf, hqa, hretw⟩ := henv
  have henv : Env s ret f a q :=
    ⟨hsp, hfb, haccf, haccr, hab, hacca, hqb, haccq, haf, hqf, hqa, hretw⟩
  have hr0 : S.mem.readLE (q + 16 * k) 8 = (RC.toArray.getD (2 * k) 0).toNat := by
    have h := rc_read henv hRC hfr (j := 2 * k) (by omega)
    rwa [show q + 8 * (2 * k) = q + 16 * k by omega] at h
  have hr1 : S.mem.readLE (q + 16 * k + 8) 8 = (RC.toArray.getD (2 * k + 1) 0).toNat := by
    have h := rc_read henv hRC hfr (j := 2 * k + 1) (by omega)
    rwa [show q + 8 * (2 * k + 1) = q + 16 * k + 8 by omega] at h
  have hSa : S.mem.accessible a 800 true = true := by rw [hfr.accessible]; exact hacca
  have hSf : S.mem.accessible f 808 true = true := by rw [hfr.accessible]; exact haccf
  have hSq : S.mem.accessible q 192 false = true := by rw [hfr.accessible]; exact haccq
  refine roundA ret hret S a f (q + 16 * k) A c _ hrip hsi hdi hbx hpar hlanes hr0
    (accessible_sub hSa (Or.inl rfl) (Nat.le_refl _) (Nat.le_refl _))
    (accessible_sub hSf (Or.inr rfl) (Nat.le_refl _) (by omega))
    (accessible_sub hSq (Or.inl rfl) (by omega) (by omega))
    hab (by omega) (by omega) (by omega) (by omega) ?_
  intro S1 hrip1 hregs1 hpar1 hlanes1 hfr1 hfs1 hdf1
  have hr1' : S1.mem.readLE (q + 16 * k + 8) 8 = (RC.toArray.getD (2 * k + 1) 0).toNat := by
    rw [hfr1.readLE _ _ (by simp only [outside_cons, outside_nil, and_true]; omega)]; exact hr1
  refine roundB ret hret S1 f a (q + 16 * k) _ _ _ hrip1 (by rw [hregs1]; exact hdi)
    (by rw [hregs1]; exact hsi) (by rw [hregs1]; exact hbx) hpar1 hlanes1 hr1'
    (by rw [hfr1.accessible]; exact accessible_sub hSf (Or.inl rfl) (Nat.le_refl _) (by omega))
    (by rw [hfr1.accessible]; exact hSa)
    (by rw [hfr1.accessible]; exact accessible_sub hSq (Or.inl rfl) (by omega) (by omega))
    (by omega) hab (by omega) (by omega) (by omega) ?_
  intro S2 hrip2 hregs2 hpar2 hlanes2 hfr2 hfs2 hdf2
  refine hcont S2 ⟨hrip2, ?_, ?_, ?_, ?_, ?_, hpar2, hlanes2, ?_, ?_, ?_, ?_⟩
  · rw [hregs2, hregs1]; exact hcx
  · rw [hregs2, hregs1]; exact hbx
  · rw [hregs2, hregs1]; exact hrsp
  · rw [hregs2, hregs1]; exact hsi
  · rw [hregs2, hregs1]; exact hdi
  · refine MemFrame.trans_sub (MemFrame.trans_sub hfr hfr1 ?_) hfr2 ?_ <;>
      (intro x m ho; simp only [outside_cons, outside_nil, and_true] at ho; omega)
  · rw [hfr2.readLE _ _ (by simp only [outside_cons, outside_nil, and_true]; omega),
      hfr1.readLE _ _ (by simp only [outside_cons, outside_nil, and_true]; omega)]
    exact hbp
  · rw [hfs2, hfs1]; exact hfs
  · rw [hdf2, hdf1]; exact hdf

/-- `ADDQ $16, BX; DECQ CX; JNE loop` with more than one iteration left: back to the head. -/
theorem tail_back {s : State} {ret f a q : Nat} (hret : RetAddr Extracted.program ret)
    (henv : Env s ret f a q) {S : State} {A : Lanes4} {c : Parity} {n k : Nat}
    (hk : n + 2 + k = 12) (hS : At tail s S f a q A c (n + 1) k)
    {Q : Janus.Amd64.Outcome → Prop}
    (hcont : ∀ S' : State, At head s S' f a q A c n (k + 1) →
      Reaches (Extracted.program.withExit ret) S' Q) :
    Reaches (Extracted.program.withExit ret) S Q := by
  obtain ⟨hrip, hcx, hbx, hrsp, hsi, hdi, hpar, hlanes, hfr, hbp, hfs, hdf⟩ := hS
  have hqb := henv.qb
  janus64_run until [head]
  refine hcont _ ⟨rfl, ?_, ?_, hrsp, hsi, hdi,
    ⟨hpar.x0, hpar.y0, hpar.x1, hpar.y1, hpar.x2, hpar.y2, hpar.x3, hpar.y3, hpar.x4, hpar.y4⟩,
    hlanes, hfr, hbp, hfs, rfl⟩
  · show BitVec.ofNat 64 (n + 1 + 1) - 1#64 = BitVec.ofNat 64 (n + 1)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · show BitVec.ofNat 64 (q + 16 * k) + 16#64 = BitVec.ofNat 64 (q + 16 * (k + 1))
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

/-- `ADDQ $16, BX; DECQ CX; JNE loop` after the last iteration, and the epilogue
`VZEROUPPER; ADDQ $800, SP; POPQ BP; RET`: the call returns. -/
theorem tail_exit {s : State} {ret f a q : Nat} (hret : RetAddr Extracted.program ret)
    (henv : Env s ret f a q) {S : State} {A : Lanes4} {c : Parity} {k : Nat}
    (hS : At tail s S f a q A c 0 k) :
    Reaches (Extracted.program.withExit ret) S
      (IsReturn fun s' => ABIReturn0 s s' ∧ Done s s' f a A) := by
  obtain ⟨hrip, hcx, hbx, hrsp, hsi, hdi, hpar, hlanes, hfr, hbp, hfs, hdf⟩ := hS
  obtain ⟨hsp, hfb, haccf, haccr, hab, hacca, hqb, haccq, haf, hqf, hqa, hretw⟩ := henv
  have hcx' : S.regs 1 = 1#64 := hcx
  have hretS : S.mem.readLE (f + 808) 8 = ret := by
    rw [hfr.readLE _ _ (by simp only [outside_cons, outside_nil, and_true]; omega)]; exact hretw
  have hSf : S.mem.accessible f 808 true = true := by rw [hfr.accessible]; exact haccf
  have hSr : S.mem.accessible (f + 808) 24 true = true := by rw [hfr.accessible]; exact haccr
  clear hcx
  janus64_run
  refine ⟨⟨?_, hfs⟩, hlanes, hfr⟩
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hsp]
  omega

/-- The loop: from the head with `n + 1` iterations left after `k`, the call returns with
`Model.x4Loop` of the lanes at `a`. -/
theorem loop {s : State} {ret f a q : Nat} (hret : RetAddr Extracted.program ret)
    (henv : Env s ret f a q) {RC : Vector UInt64 24}
    (hRC : ∀ j (hj : j < 24), s.mem.readLE (q + 8 * j) 8 = RC[j].toNat) :
    ∀ (n : Nat) (S : State) (k : Nat) (A T : Lanes4) (c : Parity), n + 1 + k = 12 →
      At head s S f a q A c n k →
      Reaches (Extracted.program.withExit ret) S
        (IsReturn fun s' => ABIReturn0 s s' ∧ Done s s' f a (x4Loop RC (n + 1) k A T c)) := by
  intro n
  induction n with
  | zero =>
    intro S k A T c hk hS
    rw [x4Loop_succ]
    exact body hret henv hRC hk hS fun S' hS' => tail_exit hret henv hS'
  | succ n ih =>
    intro S k A T c hk hS
    rw [x4Loop_succ]
    exact body hret henv hRC hk hS fun S' hS' =>
      tail_back hret henv (by omega) hS' fun S'' hS'' => ih S'' (k + 1) _ _ _ (by omega) hS''

end FvSsz2Machine.Kernel
