import FvSsz2.Proofs.Composites.Packing

/-! # Parsing progressive container declarations -/

namespace FvSsz2.Proofs.Composites

open Model

/-- The constructor records the length, population and individual bits of a legal declaration. -/
structure ActiveFields (bs : List Bool) (c : ProgressiveContainer) : Prop where
  nonempty : bs.length ≠ 0
  bound : bs.length ≤ 320
  last : bs.getLast? = some true
  len : c.length = bs.length
  count : c.fields = bs.count true
  bits : ∀ j, activeBit c.active j = (bs[j]?).getD false

/-- A single digit updates the counter and sets its position exactly when the digit is one. -/
private theorem parse_step (s : List UInt8) (n i : Nat) (c : ProgressiveContainer) (b : Bool)
    (hi : i < 320) (he : s[i]? = some (if b then 0x31 else 0x30)) :
    ∃ next, newProgressiveContainerLoop s (n + 1) i c =
        newProgressiveContainerLoop s n (i + 1) next ∧
      next.length = c.length ∧ next.fields = c.fields + b.toNat ∧
      ∀ j, activeBit next.active j = (activeBit c.active j || (b && decide (i = j))) := by
  cases b with
  | false =>
    change s[i]? = some 0x30 at he
    refine ⟨c, ?_, rfl, rfl, by simp⟩
    simp [newProgressiveContainerLoop, he]
  | true =>
    change s[i]? = some 0x31 at he
    have hi' : i / 8 < 40 := by omega
    let r := c.active.set (i / 8) (c.active[i / 8] ||| (1 : UInt8) <<< (i % 8).toUInt8)
    refine ⟨⟨r, c.length, c.fields + 1⟩, ?_, rfl, rfl, fun j => activeBit_set c.active i hi' j⟩
    simp [newProgressiveContainerLoop, he, hi', r]

/-- The loop advances the boundary between the parsed prefix and the as-yet-zero suffix. -/
private theorem parse_loop (full bs : List Bool) (i : Nat) (c : ProgressiveContainer)
    (bound : full.length ≤ 320) (suffix : full.drop i = bs)
    (before : ∀ j, activeBit c.active j = (decide (j < i) && (full[j]?).getD false)) :
    ∃ out, newProgressiveContainerLoop (activeFieldsString full) bs.length i c = some out ∧
      out.length = c.length ∧ out.fields = c.fields + bs.count true ∧
      ∀ j, activeBit out.active j = (full[j]?).getD false := by
  induction bs generalizing i c with
  | nil =>
    refine ⟨c, rfl, rfl, by simp, ?_⟩
    have hlen := congrArg List.length suffix
    rw [List.length_drop, List.length_nil] at hlen
    intro j
    rw [before]
    by_cases hj : j < i
    · simp [hj]
    · simp [List.getElem?_eq_none (show full.length ≤ j by omega)]
  | cons b bs ih =>
    have head : full[i]? = some b := by
      have := congrArg (fun l => l[0]?) suffix
      simpa only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] using this
    have hi := (List.getElem?_eq_some_iff.mp head).choose
    obtain ⟨next, step, len, fields, bits⟩ := parse_step (activeFieldsString full) bs.length
      i c b (by omega) (by rw [activeFieldsString, List.getElem?_map, head]; rfl)
    have tail : full.drop (i + 1) = bs := by rw [← List.drop_drop, suffix]; rfl
    have after : ∀ j, activeBit next.active j =
        (decide (j < i + 1) && (full[j]?).getD false) := by
      intro j
      rw [bits, before]
      by_cases h : i = j
      · subst j; simp [head]
      · simp [h, show (j < i + 1) ↔ j < i by omega]
    obtain ⟨out, loop, hlen, hcount, hbits⟩ := ih (i + 1) next tail after
    refine ⟨out, step.trans loop, hlen.trans len, ?_, hbits⟩
    rw [hcount, fields]
    cases b <;> simp <;> omega

/-- The successful loop on an arbitrary string can have consumed only ASCII zeroes and ones. -/
private theorem parse_digits (s : List UInt8) (n i : Nat) (c out : ProgressiveContainer)
    (hlen : s.length = i + n) (h : newProgressiveContainerLoop s n i c = some out) :
    ∃ bs, s.drop i = activeFieldsString bs := by
  induction n generalizing i c with
  | zero => exact ⟨[], by simp [activeFieldsString, show i = s.length by omega]⟩
  | succ n ih =>
    have hi : i < s.length := by omega
    rw [newProgressiveContainerLoop, List.getElem?_eq_getElem hi, Option.bind_eq_bind,
      Option.bind_some] at h
    rw [List.drop_eq_getElem_cons hi]
    split at h
    · rename_i hd
      obtain ⟨bs, hbs⟩ := ih (i + 1) c (by omega) h
      exact ⟨false :: bs, by rw [hd, hbs]; rfl⟩
    · split at h
      · rename_i hd
        obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · obtain ⟨bs, hbs⟩ := ih (i + 1) _ (by omega) h
          exact ⟨true :: bs, by rw [hd, hbs]; rfl⟩
        · contradiction
      · contradiction

/-- Every well-formed active-fields string constructs a container with the stated bits. -/
private theorem parse_legal (bs : List Bool) (hne : bs.length ≠ 0) (hle : bs.length ≤ 320)
    (hlast : bs.getLast? = some true) :
    ∃ c, NewProgressiveContainer (activeFieldsString bs) = some c ∧ ActiveFields bs c := by
  have len : (activeFieldsString bs).length = bs.length := by simp [activeFieldsString]
  have last : (activeFieldsString bs).getLast? = some 0x31 := by
    rw [activeFieldsString, List.getLast?_map, hlast]; rfl
  obtain ⟨out, loop, hlen, hcount, bits⟩ := parse_loop bs bs 0 ⟨Root.zero, bs.length, 0⟩ hle
    (by simp) (by intro j; simp [activeBit, Root.zero, Vector.getElem?_replicate]; split <;> simp)
  refine ⟨out, ?_, hne, hle, hlast, hlen, by simpa using hcount, bits⟩
  have small : ¬ bs.length > bitsPerChunk := Nat.not_lt_of_ge hle
  simpa [NewProgressiveContainer, len, last, hne, small] using loop

/-- Successful construction requires the length checks and a terminal one. -/
private theorem parse_guard {s : List UInt8} {c : ProgressiveContainer}
    (h : NewProgressiveContainer s = some c) :
    s.length ≠ 0 ∧ s.length ≤ 320 ∧ s.getLast? = some 0x31 ∧
      newProgressiveContainerLoop s s.length 0 ⟨Root.zero, s.length, 0⟩ = some c := by
  simp only [NewProgressiveContainer] at h
  split at h
  · contradiction
  · rename_i ok
    simp only [not_or, Decidable.not_not] at ok
    exact ⟨ok.1, Nat.le_of_not_gt ok.2.1, ok.2.2, h⟩

/-- Every accepted declaration is the encoding of a list of active fields. -/
theorem parsed_string {s : List UInt8} {c : ProgressiveContainer}
    (h : NewProgressiveContainer s = some c) : ∃ bs, s = activeFieldsString bs := by
  obtain ⟨bs, hbs⟩ := parse_digits s s.length 0 _ c (by omega) (parse_guard h).2.2.2
  exact ⟨bs, by simpa using hbs⟩

/-- Recover the legal declaration and its exact bit layout from a successful constructor. -/
theorem parsed_fields {bs : List Bool} {c : ProgressiveContainer}
    (h : NewProgressiveContainer (activeFieldsString bs) = some c) : ActiveFields bs c := by
  obtain ⟨hne, hle, hlast, _⟩ := parse_guard h
  rw [activeFieldsString, List.length_map] at hne hle
  rw [activeFieldsString, List.getLast?_map] at hlast
  have last : bs.getLast? = some true := by
    obtain ⟨b, hb, hd⟩ := Option.map_eq_some_iff.mp hlast
    cases b
    · contradiction
    · exact hb
  obtain ⟨out, hout, fields⟩ := parse_legal bs hne hle last
  exact Option.some.inj (hout.symm.trans h) ▸ fields

/-- A legal declaration returns its length, number of fields and `pack_bits` chunk. -/
theorem newProgressiveContainerLegal : Claims.NewProgressiveContainerLegal := by
  intro bs hne hle hlast
  obtain ⟨c, hc, h⟩ := parse_legal bs hne hle hlast
  exact ⟨c, hc, h.len, h.count, packBits_eq bs c.active hne hle h.bits⟩

/-- Every string other than a legal declaration panics. -/
theorem newProgressiveContainerPanics : Claims.NewProgressiveContainerPanics := by
  intro s bad
  cases h : NewProgressiveContainer s with
  | none => rfl
  | some c =>
    obtain ⟨bs, rfl⟩ := parsed_string h
    have ok := parsed_fields h
    exact (bad ⟨bs, rfl, ok.nonempty, ok.bound, ok.last⟩).elim

end FvSsz2.Proofs.Composites
