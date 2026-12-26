import FvSsz2.Proofs.Composites.Bits

/-! # Selector sets of unions and compatible unions -/

namespace FvSsz2.Proofs.Composites

open Model

/-- A selector below 128 tests its bit in one of the two option words. -/
private theorem has_bit (u : UnionType) (s : UInt64) (h : s.toNat < 128) :
    u.has s = (u.options[s.toNat / 64]'(by omega)).toNat.testBit (s.toNat % 64) := by
  have hs : s ≤ maxSelector.toUInt64 := UInt64.le_iff_toNat_le.mpr (show s.toNat ≤ 127 by omega)
  have index : (s / 64).toNat = s.toNat / 64 := by
    rw [UInt64.toNat_div, show (64 : UInt64).toNat = 64 from rfl]
  simp only [UnionType.has, dite_eq_left hs, index]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_shiftRight,
    UInt64.toNat_mod, show (64 : UInt64).toNat = 64 from rfl, Nat.mod_mod,
    show (1 : UInt64).toNat = 1 from rfl, ← readBit, decide_eq_true_eq]

/-- Reserved selectors never occur, regardless of the option words. -/
private theorem has_large (u : UnionType) (s : UInt64) (h : ¬ s.toNat < 128) : u.has s = false := by
  have hs : ¬ s ≤ maxSelector.toUInt64 := by
    rw [UInt64.le_iff_toNat_le]; change ¬ s.toNat ≤ 127; omega
  rw [UnionType.has, dite_eq_right hs]

/-- Both words of the zero union are empty. -/
private theorem has_zero (s : UInt64) : UnionType.zero.has s = false := by
  by_cases h : s.toNat < 128
  · rw [has_bit _ _ h]; simp [UnionType.zero]
  · exact has_large _ _ h

/-- Setting an option inserts exactly one selector and preserves the `None` flag. -/
private theorem set_option_bit (u : UnionType) (i : Nat) (hi : i < 128) :
    ∃ next, u.setOption i = some next ∧ next.hasNone = u.hasNone ∧
      ∀ s : UInt64, next.has s = (u.has s || decide (i = s.toNat)) := by
  have hi' : i / 64 < 2 := by omega
  rw [UnionType.setOption, dite_eq_left hi']
  refine ⟨_, rfl, rfl, ?_⟩
  intro s
  by_cases h : s.toNat < 128
  · rw [has_bit _ s h, has_bit u s h]
    simp only [Vector.getElem_set]
    split
    · rename_i hw
      have word : u.options[i / 64] = u.options[s.toNat / 64]'(by omega) := by congr 1
      have shift : (i % 64).toUInt64.toNat % 64 = i % 64 := by
        rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
      rw [word, UInt64.toNat_or, UInt64.toNat_shiftLeft, shift,
        show (1 : UInt64).toNat = 1 from rfl, testBit_set _ _ (show s.toNat % 64 < 64 by omega)]
      simp only [show (i % 64 = s.toNat % 64) ↔ i = s.toNat by omega]
    · simp [show i ≠ s.toNat by omega]
  · rw [has_large _ _ h, has_large _ _ h]
    simp [show i ≠ s.toNat by omega]

/-- Clearing the low bit of word zero removes selector zero only. -/
private theorem clear_none (u : UnionType) (s : UInt64) :
    (UnionType.mk (u.options.set 0 (u.options[0] &&& ~~~(1 : UInt64))) true).has s =
      (u.has s && !(s == 0)) := by
  by_cases h : s.toNat < 128
  · rw [has_bit _ _ h, has_bit _ _ h]
    simp only [Vector.getElem_set]
    split
    · rename_i hw
      have word : u.options[0] = u.options[s.toNat / 64]'(by omega) := by congr 1
      have one : (1 : Nat).testBit (s.toNat % 64) = (s == 0) := by
        rw [Bool.eq_iff_iff, Nat.testBit_one_eq_true_iff_self_eq_zero, beq_iff_eq,
          ← UInt64.toNat_inj, UInt64.toNat_zero]; omega
      rw [word, UInt64.toNat_and, Nat.testBit_and,
        show (~~~(1 : UInt64)).toNat = 2 ^ 64 - (1 + 1) by decide,
        Nat.testBit_two_pow_sub_succ (by decide), one,
        decide_eq_true (show s.toNat % 64 < 64 by omega), Bool.true_and]
    · have hs : s ≠ 0 := by intro e; subst s; contradiction
      simp [hs]
  · rw [has_large _ _ h, has_large _ _ h, Bool.false_and]

/-- Starting with the first `i` options set, the loop extends the prefix by `n` options. -/
private theorem union_loop (n i : Nat) (u : UnionType) (bound : i + n ≤ 128)
    (initial : ∀ s : UInt64, u.has s = decide (s.toNat < i)) :
    ∃ out, newUnionLoop n i u = some out ∧ out.hasNone = u.hasNone ∧
      ∀ s : UInt64, out.has s = decide (s.toNat < i + n) := by
  induction n generalizing i u with
  | zero => exact ⟨u, rfl, rfl, initial⟩
  | succ n ih =>
    obtain ⟨next, set, flag, has⟩ := set_option_bit u i (by omega)
    have extended : ∀ s : UInt64, next.has s = decide (s.toNat < i + 1) := by
      intro s
      rw [has, initial, Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq,
        decide_eq_true_eq, decide_eq_true_eq]
      omega
    obtain ⟨out, loop, flag', has'⟩ := ih (i + 1) next (by omega) extended
    refine ⟨out, ?_, flag'.trans flag, ?_⟩
    · rw [newUnionLoop, set, Option.bind_eq_bind, Option.bind_some, loop]
    · rw [show i + n.succ = i + 1 + n by omega]; exact has'

/-- `NewUnion` checks the size, sets the prefix and reserves zero when `None` is present. -/
theorem newUnion : Claims.NewUnion := by
  intro n b
  have guard : (n < 1 ∨ n > maxSelector + 1 ∨ (b = true ∧ n = 1)) ↔
      ¬ (1 ≤ n ∧ n ≤ 128 ∧ ¬ (b = true ∧ n = 1)) := by
    cases b <;> simp [maxSelector] <;> omega
  split
  · rename_i ok
    obtain ⟨u, loop, flag, has⟩ := union_loop n.toNat 0 UnionType.zero (by omega)
      (by intro s; simp [has_zero])
    rw [NewUnion, ite_eq_right (mt guard.mp (not_not_intro ok)), loop, Option.bind_eq_bind,
      Option.bind_some]
    cases b
    · exact ⟨u, rfl, flag, by intro s; simp [has]⟩
    · refine ⟨_, rfl, rfl, ?_⟩
      intro s
      simp only [clear_none, has, Nat.zero_add, Bool.true_and]
  · rename_i bad
    rw [NewUnion, ite_eq_left (guard.mpr bad)]

/-- Remaining compatible selectors must be legal, distinct and absent from the accumulator. -/
private def Valid (ss : List UInt8) (u : UnionType) : Prop :=
  ss.all (fun s => 1 ≤ s.toNat && s.toNat ≤ 127) = true ∧ ss.Nodup ∧
    ∀ s ∈ ss, u.has s.toUInt64 = false

/-- The loop guard checks the range and absence conditions of the head. -/
private theorem valid_cons (s : UInt8) (ss : List UInt8) (u : UnionType) :
    Valid (s :: ss) u ↔ ¬ (s < 1 ∨ s > maxSelector.toUInt8 ∨ u.has s.toUInt64) ∧
      s ∉ ss ∧ Valid ss u := by
  simp only [Valid, List.all_cons, Bool.and_eq_true_iff, decide_eq_true_eq, List.nodup_cons,
    List.forall_mem_cons, not_or, gt_iff_lt, UInt8.lt_iff_toNat_lt,
    show (1 : UInt8).toNat = 1 from rfl, show maxSelector.toUInt8.toNat = 127 from rfl,
    Nat.not_lt, Bool.not_eq_true]
  grind

/-- After inserting `s`, the absence check also excludes a duplicate of `s` in the tail. -/
private theorem valid_set (s : UInt8) (ss : List UInt8) (u next : UnionType)
    (has : ∀ q : UInt64, next.has q = (u.has q || decide (s.toNat = q.toNat))) :
    Valid ss next ↔ s ∉ ss ∧ Valid ss u := by
  simp only [Valid, has, UInt8.toNat_toUInt64, Bool.or_eq_false_iff, decide_eq_false_iff_not,
    UInt8.toNat_inj]
  constructor
  · rintro ⟨hr, hd, h⟩
    exact ⟨fun hs => (h s hs).2 rfl, hr, hd, fun a ha => (h a ha).1⟩
  · rintro ⟨hs, hr, hd, h⟩
    exact ⟨hr, hd, fun a ha => ⟨h a ha, fun e => hs (e.symm ▸ ha)⟩⟩

/-- The compatible loop either rejects the first invalid insertion or adds exactly the list. -/
private theorem compatible_loop (ss : List UInt8) (u : UnionType) :
    (Valid ss u → ∃ out, newCompatibleUnionLoop ss u = some out ∧ out.hasNone = u.hasNone ∧
      ∀ q, out.has q = (u.has q || ss.any fun s => s.toNat == q.toNat)) ∧
    (¬ Valid ss u → newCompatibleUnionLoop ss u = none) := by
  induction ss generalizing u with
  | nil =>
    refine ⟨fun _ => ⟨u, rfl, rfl, by simp⟩, fun h => (h ?_).elim⟩
    simp [Valid]
  | cons s ss ih =>
    rw [valid_cons, newCompatibleUnionLoop]
    split
    · rename_i bad
      exact ⟨fun h => (h.1 bad).elim, fun _ => rfl⟩
    · rename_i ok
      have bound : s.toNat < 128 := by
        have le : ¬ maxSelector.toUInt8 < s := fun h => ok (.inr (.inl h))
        rw [UInt8.lt_iff_toNat_lt] at le
        change ¬ 127 < s.toNat at le
        omega
      obtain ⟨next, set, flag, has⟩ := set_option_bit u s.toNat bound
      rw [set, Option.bind_eq_bind, Option.bind_some, and_iff_right ok, ← valid_set s ss u next has]
      refine ⟨fun h => ?_, (ih next).2⟩
      obtain ⟨out, loop, flag', has'⟩ := (ih next).1 h
      refine ⟨out, loop, flag'.trans flag, ?_⟩
      intro q
      rw [has', has, List.any_cons, Bool.or_assoc, Bool.beq_eq_decide_eq]

/-- The compatible constructor accepts precisely nonempty lists of distinct legal selectors. -/
theorem newCompatibleUnion : Claims.NewCompatibleUnion := by
  intro ss
  by_cases empty : ss.length = 0
  · simp [NewCompatibleUnion, empty]
  rw [NewCompatibleUnion, ite_eq_right empty]
  have valid : Valid ss UnionType.zero ↔ ss.length ≠ 0 ∧
      ss.all (fun s => 1 ≤ s.toNat && s.toNat ≤ 127) = true ∧ ss.Nodup := by
    simp [Valid, empty, has_zero]
  split
  · rename_i h
    obtain ⟨u, loop, flag, has⟩ := (compatible_loop ss UnionType.zero).1 (valid.mpr h)
    exact ⟨u, loop, flag, by intro s; rw [has, has_zero, Bool.false_or]⟩
  · rename_i h
    exact (compatible_loop ss UnionType.zero).2 (mt valid.mp h)

end FvSsz2.Proofs.Composites
