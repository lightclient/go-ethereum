import FvSsz2.Proofs.Composites.ActiveFields
import FvSsz2.Proofs.Composites.Containers

/-! # Progressive containers -/

namespace FvSsz2.Proofs.Composites

open EthLib.Serialization.Ssz
open Model
open Spec (SszType)

/-- The shift and mask in `Value` check whether the active bit is false. -/
private theorem inactive_iff (r : Root) (i : Nat) (hi : i / 8 < 40) :
    r[i / 8] >>> (i % 8).toUInt8 &&& 1 = 0 ↔ activeBit r i = false := by
  have shift : (i % 8).toUInt8.toNat % 8 = i % 8 := by
    rw [Nat.toUInt8_eq, UInt8.toNat_ofNat']; omega
  rw [← UInt8.toNat_inj, UInt8.toNat_and, UInt8.toNat_shiftRight, shift,
    show (1 : UInt8).toNat = 1 from rfl, UInt8.toNat_zero, Nat.and_one_is_mod,
    Nat.mod_two_eq_zero_iff_testBit_zero, Nat.testBit_shiftRight, Nat.add_zero,
    activeBit, Vector.getElem?_eq_getElem hi, Option.getD_some]

/-- A position consumes one field if active, and supplies the zero chunk otherwise. -/
private theorem place_step (zeros : Claims.ZeroRoots) (c : ProgressiveContainer) (i : Nat)
    (b : Bool) (bs : List Bool) (vs : List Value) (hi : i < 320)
    (hb : activeBit c.active i = b) (hv : vs.length = (b :: bs).count true) :
    ∃ (node : Root) (rest : List Value), rest.length = bs.count true ∧
      Spec.placeFields (b :: bs) ((vs.map Value.root).map Vector.toList) =
        node.toList :: Spec.placeFields bs ((rest.map Value.root).map Vector.toList) ∧
      ∀ t, progressiveContainerLoop c (bs.length + 1) i t vs =
        (t.add rootEnv node 0).bind fun t' => progressiveContainerLoop c bs.length (i + 1) t' rest := by
  have hbyte : i / 8 < 40 := by omega
  have check := inactive_iff c.active i hbyte
  rw [hb] at check
  cases b with
  | false =>
    refine ⟨zeroRoots[0], vs, by simpa using hv, ?_, ?_⟩
    · rw [Spec.placeFields, zeros 0 (by decide), zeroRoot_zero]
    · intro t
      simp only [progressiveContainerLoop, Vector.getElem?_eq_getElem hbyte,
        Option.bind_eq_bind, Option.bind_some, ite_eq_left (check.mpr rfl)]
  | true =>
    cases vs with
    | nil => simp at hv
    | cons v vs =>
      refine ⟨v.root, vs, by simpa using hv, rfl, ?_⟩
      intro t
      simp only [progressiveContainerLoop, Vector.getElem?_eq_getElem hbyte,
        Option.bind_eq_bind, Option.bind_some, ite_eq_right (mt check.mp (by decide))]

/-- The loop adds the roots of `placeFields`, retaining the 64-slot stack throughout. -/
private theorem progressive_loop (zeros : Claims.ZeroRoots)
    {Holds : Tree Root → List Root → Prop} (laws : Claims.ProgressiveTreeLaws rootEnv Holds)
    (c : ProgressiveContainer) (bs : List Bool) (vs : List Value) (t : Tree Root)
    (chunks : List Root) (ht : Holds t chunks) (size : t.stack.size = 64)
    (room : chunks.length + bs.length ≤ 320) (hv : vs.length = bs.count true)
    (bits : ∀ j, activeBit c.active (chunks.length + j) = (bs[j]?).getD false) :
    ∃ t' suffix, progressiveContainerLoop c bs.length chunks.length t vs = some t' ∧
      Holds t' (chunks ++ suffix) ∧
      suffix.map Vector.toList = Spec.placeFields bs ((vs.map Value.root).map Vector.toList) := by
  induction bs generalizing vs t chunks with
  | nil => exact ⟨t, [], rfl, by simpa using ht, rfl⟩
  | cons b bs ih =>
    rw [List.length_cons] at room
    have hlt : chunks.length < 320 := by omega
    obtain ⟨node, rest, hrest, place, step⟩ :=
      place_step zeros c chunks.length b bs vs hlt (bits 0) hv
    obtain ⟨next, hadd, hold, hsize⟩ := laws.add t chunks node ht (.inr ⟨size, hlt⟩)
    have hbits : ∀ j, activeBit c.active ((chunks ++ [node]).length + j) =
        (bs[j]?).getD false := by
      intro j
      rw [List.length_append, List.length_singleton, Nat.add_assoc, Nat.add_comm 1]
      exact bits (j + 1)
    obtain ⟨t', suffix, hloop, ht', hplace⟩ := ih rest next _ hold (hsize.trans size)
      (by rw [List.length_append, List.length_singleton]; omega) hrest hbits
    refine ⟨t', node :: suffix, ?_, ?_, ?_⟩
    · rw [List.length_cons, step, hadd, Option.bind_some]
      simpa only [List.length_append, List.length_singleton] using hloop
    · simpa only [List.append_assoc, List.singleton_append] using ht'
    · rw [List.map_cons, hplace, place]

/-- With the right number of fields, `Value` hashes the progressive root with the active chunk. -/
private theorem progressive_value (zeros : Claims.ZeroRoots) (lawful : Claims.EnvLawful rootEnv)
    (tree : Claims.ProgressiveTree) {c : ProgressiveContainer} {bs : List Bool}
    (h : ActiveFields bs c) (vs : List Value) (he : firstError vs = none)
    (hv : vs.length = bs.count true) :
    ∃ chunks, c.Value vs = some (composite (hash (progressiveRoot hash Root.zero chunks) c.active)) ∧
      chunks.map Vector.toList = Spec.placeFields bs ((vs.map Value.root).map Vector.toList) := by
  obtain ⟨_, laws⟩ := tree Root rootEnv lawful
  obtain ⟨t, chunks, loop, ht, place⟩ := progressive_loop zeros laws c bs vs _ _ laws.new64
    (by simp [Tree.new]) (by simpa using h.bound) hv (by simpa using h.bits)
  rw [List.nil_append] at ht
  have hroot := laws.root t chunks 0 ht
  change progressiveContainerLoop c bs.length 0 (Tree.new Root.zero 64 true) vs = some t at loop
  refine ⟨chunks, ?_, place⟩
  simp only [ProgressiveContainer.Value, he, h.len, ite_eq_right h.nonempty, h.count,
    ite_eq_right (not_not_intro hv), loop, Option.bind_eq_bind, Option.bind_some, hroot] <;> rfl

/-- Merkleizing the active-fields chunk with limit one gives the chunk itself. -/
private theorem mix_active {bs : List Bool} {c : ProgressiveContainer} (h : ActiveFields bs c)
    (root : Spec.Bytes) : Spec.mixInActiveFields root bs = some (Spec.hash root c.active.toList) := by
  rw [Spec.mixInActiveFields, packBits_eq bs c.active h.nonempty h.bound h.bits,
    merkleize_some _ _ (by simp), show depthFor 1 = 0 from depthFor_pow 0]
  rfl

/-- The progressive value is a length error or the SSZ root with the active fields mixed in. -/
theorem progressiveContainerOf (hashOK : Claims.Hash) (zeros : Claims.ZeroRoots)
    (lawful : Claims.EnvLawful rootEnv) (tree : Claims.ProgressiveTree) :
    Claims.ProgressiveContainerOf := by
  intro bs c ts vs xs hc hr
  have h := parsed_fields hc
  obtain ⟨he, hlen, hlegal, hroots⟩ := fieldFacts hr
  by_cases hv : vs.length ≠ bs.count true
  · refine ⟨fail .length, ?_, by rw [ite_eq_left hv]⟩
    simp only [ProgressiveContainer.Value, he, h.len, ite_eq_right h.nonempty, h.count, ite_eq_left hv]
  · have eq := Decidable.not_not.mp hv
    obtain ⟨chunks, value, placed⟩ := progressive_value zeros lawful tree h vs he eq
    refine ⟨_, value, ?_⟩
    rw [ite_eq_right hv]
    have pos := List.count_pos_iff.mpr (List.mem_of_getLast? h.last)
    have legal : (SszType.progressiveContainer bs ts).legal = true := by
      simp [SszType.legal, Spec.activeFieldsLegal, hlegal, hlen, eq, Nat.ne_of_gt pos,
        Spec.bytesPerChunk, h.bound, h.last]
    refine ⟨_, rfl, ?_⟩
    rw [Spec.hashTreeRoot, ite_eq_left legal, Spec.merkleRoot, hroots, Option.bind_some,
      mix_active h, hashOK, progressiveRoot_toList hashOK, placed]

/-- Field errors precede the zero-type and length checks; valid inputs always yield a root. -/
theorem progressiveContainerErrors (zeros : Claims.ZeroRoots) (lawful : Claims.EnvLawful rootEnv)
    (tree : Claims.ProgressiveTree) : Claims.ProgressiveContainerErrors := by
  intro c vs hc
  cases he : firstError vs with
  | some err => exact ⟨fail err, by simp only [ProgressiveContainer.Value, he], rfl⟩
  | none =>
    by_cases empty : c.length = 0
    · exact ⟨fail .illegalType, by simp only [ProgressiveContainer.Value, he, ite_eq_left empty],
        by simp only [ite_eq_left empty]⟩
    by_cases mismatch : vs.length ≠ c.fields
    · exact ⟨fail .length, by simp only [ProgressiveContainer.Value, he, ite_eq_right empty, ite_eq_left mismatch],
        by simp only [ite_eq_right empty, ite_eq_left mismatch]⟩
    rcases hc with rfl | ⟨s, hs⟩
    · exact (empty rfl).elim
    obtain ⟨bs, rfl⟩ := parsed_string hs
    have h := parsed_fields hs
    obtain ⟨_, value, _⟩ := progressive_value zeros lawful tree h vs he
      ((Decidable.not_not.mp mismatch).trans h.count)
    refine ⟨_, value, ?_⟩
    simp only [ite_eq_right empty, ite_eq_right mismatch]
    exact ⟨_, rfl⟩

end FvSsz2.Proofs.Composites
