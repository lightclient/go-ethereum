import FvSsz2.Proofs.Sequences.Pack

/-!
# `Sequences.Append`: what a sequence holds after `Append`

`Packed Holds s vs` is the invariant of a sequence `s` that has the elements `vs` and no error: the
chunks in its tree are the packed elements of all complete groups, and `chunk` and `used` have the
elements of the last group, which does not fill a chunk yet. `Packed.append` keeps it for one
element, and `appendAll_spec` says what a list of values leads to: the first error, or `Packed`.

The invariant `Holds` of the tree is a parameter, because binary and progressive trees have
different ones.
-/

namespace FvSsz2.Proofs.Sequences

open Model (Root Value Kind Tree Sequence rootEnv)
open Claims (appendAll appendError)
open Spec (Bytes padRight)

/-- What a sequence needs of its tree. `Holds t chunks` is an invariant under which `add` appends
a chunk, for less than `2 ^ 64` of them, and `root depth` returns `treeRoot depth chunks`. -/
structure ChunkTree (Holds : Tree Root → List Root → Prop) (treeRoot : Nat → List Root → Root) :
    Prop where
  add : ∀ (t : Tree Root) (chunks : List Root) (chunk : Root),
    Holds t chunks → chunks.length + 1 < 2 ^ 64 →
    ∃ t', t.add rootEnv chunk 0 = some t' ∧ Holds t' (chunks ++ [chunk])
  root : ∀ (t : Tree Root) (chunks : List Root) (depth : Nat),
    Holds t chunks → depth ≤ 64 → chunks.length ≤ 2 ^ depth →
    t.root rootEnv depth = some (treeRoot depth chunks)

/-- The bytes that an element takes up in a chunk: `elem.root[:size]`. -/
def elemBytes (size : Nat) (v : Value) : Bytes :=
  v.root.toList.take size

/-- The chunks of the elements of a sequence of the given kind. -/
def seqChunks (kind : Kind) (vs : List Value) : List Bytes :=
  packBytes (40 / kind.size) (vs.map (elemBytes kind.size))

/-- No kind takes up more than a chunk. -/
theorem size_le (kind : Kind) : kind.size ≤ 40 := by
  unfold Kind.size
  repeat' split
  all_goals decide

/-- An element takes up the size of its kind. -/
theorem length_elemBytes (kind : Kind) (v : Value) :
    (elemBytes kind.size v).length = kind.size := by
  have := size_le kind
  simp only [elemBytes, List.length_take, Vector.length_toList]
  omega

/-- Elements take up the size of their kind each. -/
theorem length_flatMap_elemBytes (kind : Kind) (vs : List Value) :
    (vs.flatMap (elemBytes kind.size)).length = vs.length * kind.size := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.flatMap_cons, List.length_append, ih, length_elemBytes, List.length_cons, Nat.succ_mul,
      Nat.add_comm]

/-- The number of chunks of the elements of a sequence. -/
theorem length_seqChunks (kind : Kind) (vs : List Value) :
    (seqChunks kind vs).length = vs.length.ceilDiv (40 / kind.size) := by
  simp [seqChunks, length_packBytes]

/-- After whole chunks, more elements that fit one chunk are one more chunk. -/
theorem seqChunks_append (kind : Kind) (full group : List Value)
    (hfull : 40 / kind.size ∣ full.length) (hpos : 0 < group.length)
    (hk : group.length ≤ 40 / kind.size) :
    seqChunks kind (full ++ group) =
      seqChunks kind full ++ [padRight 40 (group.flatMap (elemBytes kind.size))] := by
  simp only [seqChunks, List.map_append, List.flatMap_def]
  exact packBytes_append _ _ _ (by simpa using hfull) (by simpa using hpos) (by simpa using hk)

/-- The sequence `s` has the elements `vs` and no error. The tree holds the chunks of the elements
`full`, which are whole groups, and `chunk` has the bytes of the `rest`, which are less than a
group. -/
structure Packed (Holds : Tree Root → List Root → Prop) (s : Sequence) (vs : List Value) :
    Prop where
  err : s.err = none
  count : s.count.toNat = vs.length
  le_max : vs.length ≤ s.max.toNat
  parts : ∃ (full rest : List Value) (chunks : List Root),
    vs = full ++ rest ∧ 40 / s.kind.size ∣ full.length ∧ rest.length < 40 / s.kind.size ∧
    Holds s.tree chunks ∧ chunks.map Vector.toList = seqChunks s.kind full ∧
    s.chunk.toList = padRight 40 (rest.flatMap (elemBytes s.kind.size)) ∧
    s.used = rest.length * s.kind.size

/-- `s'` is declared like `s`: a list or vector of the same kind and of the same length or limit.
`Append` does not change that. -/
structure SameType (s s' : Sequence) : Prop where
  kind : s'.kind = s.kind
  vector : s'.vector = s.vector
  max : s'.max = s.max

/-- A sequence without elements, whose tree holds no chunks. -/
theorem Packed.new {Holds : Tree Root → List Root → Prop} (s : Sequence)
    (hsize : s.kind.size ≠ 0) (herr : s.err = none) (hcount : s.count = 0)
    (hchunk : s.chunk = Root.zero) (hused : s.used = 0) (htree : Holds s.tree []) :
    Packed Holds s [] where
  err := herr
  count := by simp [hcount]
  le_max := by simp
  parts := by
    refine ⟨[], [], [], rfl, by simp, Nat.div_pos (size_le s.kind) (by omega), htree, ?_, ?_, ?_⟩
    · simp [seqChunks, packBytes_nil]
    · rw [hchunk, zero_toList_padRight]
      rfl
    · simp [hused]

/-- `Append` of a valid element of the right kind to a sequence that has less than `max`. -/
theorem Packed.append {Holds : Tree Root → List Root → Prop} {treeRoot : Nat → List Root → Root}
    (tree : ChunkTree Holds treeRoot) {s : Sequence} {vs : List Value} (h : Packed Holds s vs)
    (hsize : s.kind.size ≠ 0) {v : Value} (hv : v.Err = none) (hkind : v.kind = s.kind)
    (hmax : vs.length ≠ s.max.toNat) :
    ∃ s', s.Append v = some s' ∧ SameType s s' ∧ Packed Holds s' (vs ++ [v]) := by
  obtain ⟨full, rest, chunks, hvs, hfull, hrest, hholds, hchunks, hchunk, hused⟩ := h.parts
  have hcount := h.count
  have hle := h.le_max
  have hlt : s.max.toNat < 2 ^ 64 := s.max.toNat_lt
  have hne : s.count ≠ s.max := fun hc => hmax (by rw [← hcount, hc])
  have hcount' : (s.count + 1).toNat = (vs ++ [v]).length := by
    rw [UInt64.toNat_add, hcount, List.length_append]
    simp only [UInt64.toNat_one, List.length_singleton]
    omega
  have hlen : (elemBytes s.kind.size v).length = s.kind.size := length_elemBytes s.kind v
  have hbytes := length_flatMap_elemBytes s.kind rest
  -- The element fits the chunk, because the last group is not complete.
  have hfit : (rest.length + 1) * s.kind.size ≤ 40 :=
    Nat.le_trans (Nat.mul_le_mul_right _ hrest) (Nat.div_mul_le_self 40 _)
  rw [Nat.succ_mul] at hfit
  have hchunk' : (s.chunk.copyAt s.used (elemBytes s.kind.size v)).toList =
      padRight 40 ((rest ++ [v]).flatMap (elemBytes s.kind.size)) := by
    rw [hused, ← hbytes, copyAt_padRight _ _ _ hchunk (by omega)]
    simp
  have hused' : s.used + min (Model.chunkSize - s.used) (elemBytes s.kind.size v).length =
      (rest ++ [v]).length * s.kind.size := by
    rw [hlen, hused, List.length_append, List.length_singleton, Nat.succ_mul]
    simp only [Model.chunkSize]
    omega
  simp only [Sequence.Append, h.err, ite_true, Sequence.append, hv, hkind, ne_eq, not_true_eq_false,
    ite_false, hne, false_and]
  rw [ite_eq_right (show ¬ Model.chunkSize < s.used by simp only [Model.chunkSize]; omega)]
  simp only [show List.take s.kind.size v.root.toList = elemBytes s.kind.size v from rfl, hused']
  have hle' : (vs ++ [v]).length ≤ s.max.toNat := by
    rw [List.length_append, List.length_singleton]
    omega
  split
  · -- No other element fits the chunk, so that it goes to the tree.
    next hgt =>
    simp only [Model.chunkSize, gt_iff_lt, ← Nat.succ_mul] at hgt
    have hlast := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hsize)).mpr hgt
    have hgroup : (rest ++ [v]).length = 40 / s.kind.size := by
      rw [List.length_append, List.length_singleton] at hlast ⊢
      omega
    have hroom : chunks.length + 1 < 2 ^ 64 := by
      have hnum : chunks.length = full.length.ceilDiv (40 / s.kind.size) := by
        rw [← length_seqChunks, ← hchunks, List.length_map]
      have := ceilDiv_le_self full.length (40 / s.kind.size)
      have : vs.length = full.length + rest.length := by rw [hvs, List.length_append]
      omega
    obtain ⟨t', hadd, hholds'⟩ := tree.add _ _ (s.chunk.copyAt s.used (elemBytes s.kind.size v))
      hholds hroom
    simp only [hadd, Option.bind_eq_bind, Option.bind_some, Option.map_some]
    refine ⟨_, rfl, ⟨rfl, rfl, rfl⟩, rfl, hcount', hle', full ++ (rest ++ [v]), [], _, ?_, ?_, ?_,
      hholds', ?_, zero_toList_padRight, ?_⟩
    · simp [hvs]
    · rw [List.length_append, hgroup]
      exact Nat.dvd_add hfull (Nat.dvd_refl _)
    · exact Nat.lt_of_le_of_lt (Nat.zero_le _) hrest
    · rw [seqChunks_append _ _ _ hfull (by simp) (Nat.le_of_eq hgroup), List.map_append, hchunks,
        List.map_cons, hchunk', List.map_nil]
    · simp
  · -- Another element fits the chunk.
    next hgt =>
    simp only [Model.chunkSize, gt_iff_lt, ← Nat.succ_mul, Nat.not_lt] at hgt
    refine ⟨_, rfl, ⟨rfl, rfl, rfl⟩, rfl, hcount', hle', full, rest ++ [v], chunks, ?_, hfull,
      ?_, hholds, hchunks, hchunk', rfl⟩
    · simp [hvs]
    · exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hsize)).mpr hgt

/-- `Append` of a value that is not an element: it keeps the error. -/
theorem Append_error {s : Sequence} (herr : s.err = none) {v : Value} {e : Model.Err}
    (hv : s.append v = some (s, some e)) : s.Append v = some { s with err := some e } := by
  simp [Sequence.Append, herr, hv]

/-- `Append` after an error does nothing. -/
theorem appendAll_error (s : Sequence) (vs : List Value) (h : s.err ≠ none) :
    appendAll s vs = some s := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [appendAll, Sequence.Append, ite_eq_right h, Option.bind_some, ih]

/-- `Append` of a list of values does not panic, and leads to the first error, or to a sequence
that has all the values. -/
theorem appendAll_spec {Holds : Tree Root → List Root → Prop} {treeRoot : Nat → List Root → Root}
    (tree : ChunkTree Holds treeRoot) {s : Sequence} (hsize : s.kind.size ≠ 0) (vs : List Value)
    {before : List Value} (h : Packed Holds s before) :
    ∃ s', appendAll s vs = some s' ∧ SameType s s' ∧
      match appendError s.kind s.vector s.max.toNat vs before.length with
      | some err => s'.err = some err
      | none => Packed Holds s' (before ++ vs) := by
  induction vs generalizing s before with
  | nil => exact ⟨s, rfl, ⟨rfl, rfl, rfl⟩, by simpa [appendError] using h⟩
  | cons v vs ih =>
    -- An error ends the list: the elements after it are ignored.
    have stop (e : Model.Err) (hv : s.append v = some (s, some e))
        (he : appendError s.kind s.vector s.max.toNat (v :: vs) before.length = some e) :
        ∃ s', appendAll s (v :: vs) = some s' ∧ SameType s s' ∧
          match appendError s.kind s.vector s.max.toNat (v :: vs) before.length with
          | some err => s'.err = some err
          | none => Packed Holds s' (before ++ v :: vs) := by
      refine ⟨{ s with err := some e }, ?_, ⟨rfl, rfl, rfl⟩, by rw [he]⟩
      rw [appendAll, Append_error h.err hv, Option.bind_some, appendAll_error _ _ (by simp)]
    cases hv : v.Err with
    | some e => exact stop e (by simp [Sequence.append, hv]) (by simp [appendError, hv])
    | none =>
      by_cases hkind : v.kind = s.kind
      · by_cases hmax : before.length = s.max.toNat
        · have hcount : s.count = s.max := UInt64.toNat_inj.mp (by rw [h.count, hmax])
          refine stop (if s.vector then .length else .limit) ?_ ?_
          · cases hvec : s.vector <;> simp [Sequence.append, hv, hkind, hcount, hvec]
          · simp [appendError, hv, hkind, hmax]
        · obtain ⟨s₁, hs₁, htype₁, hpacked₁⟩ := h.append tree hsize hv hkind hmax
          obtain ⟨s₂, hs₂, htype₂, hs₂'⟩ := ih (htype₁.kind ▸ hsize) hpacked₁
          refine ⟨s₂, ?_, ⟨htype₂.kind.trans htype₁.kind, htype₂.vector.trans htype₁.vector,
            htype₂.max.trans htype₁.max⟩, ?_⟩
          · rw [appendAll, hs₁, Option.bind_some, hs₂]
          · rw [htype₁.kind, htype₁.vector, htype₁.max, List.length_append,
              List.length_singleton] at hs₂'
            simpa [appendError, hv, hkind, hmax] using hs₂'
      · exact stop .elementType (by simp [Sequence.append, hv, hkind])
          (by simp [appendError, hv, hkind])

/-- `Append` to a sequence of an unknown kind does not panic either. -/
theorem appendAll_unknown (s : Sequence) (vs : List Value) (hsize : s.kind.size = 0)
    (hused : s.used = 0) : ∃ s', appendAll s vs = some s' ∧ SameType s s' := by
  induction vs generalizing s with
  | nil => exact ⟨s, rfl, rfl, rfl, rfl⟩
  | cons v vs ih =>
    have step : ∃ s', s.Append v = some s' ∧ SameType s s' ∧ s'.used = 0 := by
      simp only [Sequence.Append, Sequence.append, hsize, hused, List.take_zero, List.length_nil,
        Nat.min_zero, Nat.add_zero, gt_iff_lt, Nat.not_lt_zero, ite_false]
      repeat' split
      all_goals exact ⟨_, rfl, ⟨rfl, rfl, rfl⟩, by first | exact hused | rfl⟩
    obtain ⟨s₁, hs₁, htype₁, hused₁⟩ := step
    obtain ⟨s₂, hs₂, htype₂⟩ := ih s₁ (htype₁.kind ▸ hsize) hused₁
    exact ⟨s₂, by rw [appendAll, hs₁, Option.bind_some, hs₂],
      htype₂.kind.trans htype₁.kind, htype₂.vector.trans htype₁.vector, htype₂.max.trans htype₁.max⟩

end FvSsz2.Proofs.Sequences
