# Guide for proof work on fv-ssz2

fv-ssz2 verifies `ssz2`, the SSZ SHAKE256/320 Merkleization library of go-ethereum branch
`hegota-devnet-2`, with Lean 4. This guide is for whoever proves a work package.

## Layout

```
ethlibspec/          8 specification modules and 5 lemma modules of ethereum/EthLib, unchanged
lean/FvSsz2/Spec/    the specification: hash_tree_root under Hasher.shake256_320
lean/FvSsz2/Model/   transcriptions of the Go functions (docs/MODELS.md)
lean/FvSsz2/Driver.lean   `build`: hashing a typed value with the functions of the package
lean/FvSsz2/Claims.lean   every statement to prove, as a `Prop`
lean/FvSsz2/Proofs/  the proofs; `Bridge.lean` is there already
lean/tests/          tests of the transcriptions (not proofs)
scripts/axioms.sh    prints the axioms of theorems
scripts/lint.sh      source lint
```

Lean is `leanprover/lean4:v4.34.1`, with no Mathlib and no Batteries: only the Lean toolchain and
`ethlibspec`. `lake` and `lean` are in `~/.elan/bin`.

## Rules

1. **Frozen files.** Do not edit anything under `ethlibspec/`, `lean/FvSsz2/Spec/`,
   `lean/FvSsz2/Model/`, `lean/FvSsz2/Driver.lean`, `lean/FvSsz2/Claims.lean`,
   `lean/FvSsz2/Proofs/Bridge.lean`, `lean/lakefile.toml`, `lean/FvSsz2.lean`, `scripts/` or
   `docs/`. Your files are the ones your task names, all new.
2. **A statement that cannot be proved.** If a claim is false as stated, or a model does not match
   the Go source it cites (the directory above this one), do not work around it and do not
   prove a weaker statement in its place. Find the smallest counterexample, confirm it with
   `#eval`, write it down in your report with the correction you propose, and go on with the rest
   of the package. Such a finding is a result, not a failure.
3. **What counts as proved.** A theorem whose statement is exactly the claim, checked by
   `lake build` with no error and no `sorry`, depending on no axioms other than `propext`,
   `Classical.choice` and `Quot.sound`. Not allowed anywhere: `sorry`, `admit`, `axiom`,
   `native_decide`, `decide +native`, `bv_decide`, `implemented_by`, `@[extern]`, `unsafe`,
   `set_option debug.skipKernelTC`. `decide`, `decide +kernel`, `simp`, `omega`, `bv_omega`,
   `grind`, `ac_rfl` and `rfl` are fine. Check with
   `scripts/axioms.sh <module> <theorem>...` and `scripts/lint.sh`.
4. **Hypotheses first.** A package does not import another package's proofs. Where your proof
   needs another claim, take it as a hypothesis, as your task shows. The claims are joined in
   `Proofs/All.lean` at the end.
5. **Builds.** Build your own modules: `cd lean && lake build FvSsz2.Proofs.<Your.Module>`. One
   build at a time, `LEAN_NUM_THREADS=4`. Do not run anything in another worktree.
6. **Git.** Work in your worktree, on your branch. Commit as you go, with messages of the form
   `Proofs/<Package>: what`. Do not push, do not touch other branches or worktrees.
7. **Proof style.** Small lemmas with a one-line doc comment that says what the lemma states. Keep
   modules below about 800 lines; split by topic under `Proofs/<Package>/`. No `set_option
   maxHeartbeats` above 1000000 without a comment that says why; prefer splitting the lemma.
   No commented-out code and no notes about how the proof was found.

## The entry module of a package

`lean/FvSsz2/Proofs/<Package>.lean` imports the modules of the package and states the final
theorems, with the names and statements that your task gives. Everything else is yours to
organize.

## What is there to use

- `ethlibspec/EthLib/Serialization/Proofs/Ssz/Merkle/Merkleize.lean`: `zeroRoot_zero`,
  `zeroRoot_succ`, `subtreeRoot_zero`, `subtreeRoot_halves`, `subtreeRoot_congr`,
  `subtreeRoot_const_zero`, `depthFor_pow`, `padded_append_zeros`,
  `subtreeRoot_padded_append_zeros`, `subtreeRoot_padded_past_data`, `spine_nil`, `spine_cons`,
  `progressiveWindows_unfold`, `progressiveRoot_unfold`.
- `ethlibspec/EthLib/Serialization/Ssz/Merkle/Merkleize.lean`: `le_two_pow_depthFor`,
  `depthFor_le_of_le_two_pow`, `depthFor_le_depthFor`.
- `ethlibspec/EthLib/Serialization/Proofs/Ssz/Flat/{Fold,Walk}.lean`: the level-by-level tree
  (`pairLevel`, `paddedList`, `subtreeRoot_succ`, `paddedList_pairLevel`, `merkleizeFlat_eq`).
- `ethlibspec/EthLib/Cryptography/Proofs/Merkle/{Position,Completeness}.lean`.
- `lean/FvSsz2/Proofs/Bridge.lean`: `zeroRoot_map`, `subtreeRoot_map`, `padded_map`,
  `progressiveRoot_map`, `zero_toList`, `subtreeRoot_toList`, `zeroRoot_toList`,
  `progressiveRoot_toList`, `merkleize_some`, `merkleize_none`.
- The sources of the toolchain, for lemma names:
  `~/.elan/toolchains/leanprover--lean4---v4.34.1/src/lean/`. `exact?`, `rw?` and `simp?` work.
- EthLib with all its proofs (Lean 4.36 and Mathlib, so for reading only):
  <https://github.com/ethereum/EthLib>. Related work: `libssz/verification`, `fv-modexp`,
  `fv-uint256`, `Janus`.

## Report

When you stop, write your report to the path your task gives:

- the final theorems that are proved, by name, and the output of `scripts/axioms.sh` for them;
- every claim that is not proved, with the reason, and how far the proof got;
- every counterexample or model issue (rule 2);
- preconditions that a proof needed and a claim did not state;
- the commit of your branch.

End your last message with one line: `PROOF DONE <name>: <n> of <m> claims proved, <k> findings`.
