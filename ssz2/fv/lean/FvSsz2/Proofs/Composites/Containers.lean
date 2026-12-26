import FvSsz2.Proofs.Bridge

/-! # Field roots and binary containers -/

namespace FvSsz2.Proofs.Composites

open EthLib.Serialization.Ssz
open Model
open Spec (SszType SszValue)

/-- A represented value is error-free and has the Merkle root of a legal type. -/
theorem represented {v : Value} {t : SszType} {x : SszValue} (h : Claims.Represents v t x) :
    v.Err = none ∧ t.legal = true ∧ Spec.merkleRoot t x = some v.root.toList := by
  obtain ⟨hk, hr⟩ := h
  have hn : kindOf t ≠ 0 := by
    cases t with
    | basic b => cases b <;> simp only [kindOf] <;> decide
    | _ => simp only [kindOf] <;> decide
  unfold Spec.hashTreeRoot at hr
  split at hr
  · exact ⟨by rw [Value.Err, hk, ite_eq_left hn], ‹t.legal = true›, hr⟩
  · contradiction

/-- Represented fields pass the error and legality checks, with exactly the specified roots. -/
theorem fieldFacts {vs : List Value} {ts : List SszType} {xs : List SszValue}
    (h : Claims.RepresentFields vs ts xs) :
    firstError vs = none ∧ ts.length = vs.length ∧ Spec.typesLegal ts = true ∧
      Spec.fieldRoots ts xs = some ((vs.map Value.root).map Vector.toList) := by
  induction h with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons hv _ ih =>
    obtain ⟨he, ht, hr⟩ := represented hv
    obtain ⟨hes, hlen, hts, hrs⟩ := ih
    simp [firstError, he, hes, hlen, Spec.typesLegal, ht, hts, Spec.fieldRoots, hr, hrs]

/-- Each iteration of `addRoots` appends one leaf to the binary tree. -/
private theorem addRoots_holds {Holds : Tree Root → List Root → Prop}
    (laws : Claims.BinaryTreeLaws rootEnv Holds) (vs : List Value) (t : Tree Root)
    (chunks : List Root) (ht : Holds t chunks) (room : chunks.length + vs.length < 2 ^ 64) :
    ∃ t', addRoots t vs = some t' ∧ Holds t' (chunks ++ vs.map Value.root) := by
  induction vs generalizing t chunks with
  | nil => exact ⟨t, rfl, by simpa using ht⟩
  | cons v vs ih =>
    rw [List.length_cons] at room
    obtain ⟨next, hadd, hnext⟩ := laws.add t chunks [v.root] 0 ht (by decide) (Nat.mod_one _)
      (by simp) (by simp only [Nat.pow_zero]; omega)
    change t.add rootEnv v.root 0 = some next at hadd
    simp only [Nat.pow_zero, List.length_singleton, Nat.sub_self, List.replicate_zero,
      List.append_nil] at hnext
    obtain ⟨t', hloop, ht'⟩ := ih next (chunks ++ [v.root]) hnext
      (by simp only [List.length_append, List.length_singleton]; omega)
    exact ⟨t', by simp only [addRoots, hadd, Option.bind_eq_bind, Option.bind_some, hloop],
      by simpa only [List.append_assoc, List.singleton_append, List.map_cons] using ht'⟩

/-- A nonempty container without field errors returns the padded binary root of its fields. -/
private theorem container_root (lawful : Claims.EnvLawful rootEnv) (depth : Claims.TreeDepth)
    (tree : Claims.BinaryTree) (vs : List Value) (he : firstError vs = none)
    (hne : vs.length ≠ 0) (room : vs.length < 2 ^ 64) :
    Container vs = some (composite (subtreeRoot hash (depthFor vs.length)
      (padded Root.zero (vs.map Value.root).toArray))) := by
  obtain ⟨_, laws⟩ := tree Root rootEnv lawful
  obtain ⟨t, hloop, ht⟩ := addRoots_holds laws vs _ _ laws.new (by simpa using room)
  rw [List.nil_append] at ht
  have hroot := laws.root t _ (depthFor vs.length) ht (depthFor_le_of_le_two_pow (Nat.le_of_lt room))
    (by rw [List.length_map]; exact le_two_pow_depthFor _)
  change addRoots (Tree.new Root.zero 64) vs = some t at hloop
  simp only [Container, he, ite_eq_right hne, hloop, Option.bind_eq_bind, Option.bind_some,
    depth vs.length.toUInt64, Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' room, hroot] <;> rfl

/-- Binary container values implement `hash_tree_root` for their represented fields. -/
theorem containerOf (hashOK : Claims.Hash) (lawful : Claims.EnvLawful rootEnv)
    (depth : Claims.TreeDepth) (tree : Claims.BinaryTree) : Claims.ContainerOf := by
  intro ts vs xs h hne room
  obtain ⟨he, hlen, hlegal, hroots⟩ := fieldFacts h
  refine ⟨_, container_root lawful depth tree vs he hne room, _, rfl, ?_⟩
  have ht : (SszType.container ts).legal = true := by
    simp [SszType.legal, hlen, hne, hlegal]
  rw [Spec.hashTreeRoot, ite_eq_left ht, Spec.merkleRoot, hroots, Option.bind_some, merkleize_none,
    subtreeRoot_toList hashOK, List.length_map, List.length_map]

/-- A field error takes priority over the empty-container check and root computation. -/
theorem containerErrors (lawful : Claims.EnvLawful rootEnv) (depth : Claims.TreeDepth)
    (tree : Claims.BinaryTree) : Claims.ContainerErrors := by
  intro vs room
  cases he : firstError vs with
  | some err => exact ⟨fail err, by simp only [Container, he], rfl⟩
  | none =>
    by_cases hempty : vs.length = 0
    · exact ⟨fail .illegalType, by simp only [Container, he, ite_eq_left hempty],
        by simp only [ite_eq_left hempty]⟩
    · refine ⟨_, container_root lawful depth tree vs he hempty room, ?_⟩
      simp only [ite_eq_right hempty]
      exact ⟨_, rfl⟩

end FvSsz2.Proofs.Composites
