# Machine code

The proofs under `lean/` are about Lean transcriptions of the Go source (`docs/MODELS.md`). This
page is about the code that runs: theorems about bytes of a linux/amd64 binary, stated and
checked with [Janus](https://github.com/Giulio2002/Janus) v0.4.0, a Lean 4 model of x86-64 and of
the Go calling conventions. Each theorem below was accepted by `janus verify` together with its
non-vacuity witness; `scripts/verify-machine.sh` reruns all of it.

## What is verified

| Row | Symbol in the binary | Theorem | Model it is stated against | Status |
|---|---|---|---|---|
| kernel | `ssz2.keccakF1600x4.abi0` (assembly, 2760 bytes) | `FvSsz2Machine.Kernel.correctness` | `FvSsz2.Model.keccakF1600x4` | verified, witness `Kernel.Witness.nonvacuous` |
| kernel | the same | `FvSsz2Machine.Kernel.permutes` | `FvSsz2.Model.f1600`, the Keccak-f[1600] of the specification | verified, witness `Kernel.Permutes.Witness.nonvacuous` |
| chunkCount | `ssz2.chunkCount` (compiled Go, 32 bytes) | `FvSsz2Machine.ChunkCount.correctness` and `.panics` | `FvSsz2.Model.chunkCount` | verified, witnesses `ChunkCount.Witness.nonvacuous` and `.panics` |
| treeDepth | `ssz2.treeDepth` (compiled Go, 31 bytes) | `FvSsz2Machine.TreeDepth.correctness` | `FvSsz2.Model.treeDepth` | verified, witness `TreeDepth.Witness.nonvacuous` |
| kindSize | `ssz2.Kind.size` (compiled Go, 83 bytes) | `FvSsz2Machine.KindSize.correctness` | `FvSsz2.Model.Kind.size` | verified, witness `KindSize.Witness.nonvacuous` |

All symbols are in package `github.com/ethereum/go-ethereum/ssz2`. "Verified" means that
`janus verify` printed `Verified: <theorem>` for it: it extracted the bytes again from the
binary, compiled the proof in a sandbox, audited the statement and its axioms (`propext`,
`Quot.sound`, `Classical.choice` only), and replayed every module with `leanchecker`. The
output of those runs and the `verified.json` reports are in `machine/verified/`.

Nothing else of the package is verified at this level. In particular `hashPairs`, the only
caller of the kernel, is not: that the kernel is called as its theorem requires is read off the
Go source (below), not proved.

## The kernel: `keccakF1600x4`

`func keccakF1600x4(a *[25][4]uint64, rc *[24]uint64)` is hand-written AVX2 assembly
(`hash_amd64.s:138`, `TEXT ·keccakF1600x4(SB), 0, $800-16`). `Model.keccakF1600x4`
(`lean/FvSsz2/Model/Avx2.lean`) transcribes its macros. The theorem says that the bytes the
assembler and the linker made of that file compute what the transcription computes.

### The statement

The statement is the last declaration below; the others are the definitions it mentions
(`machine/FvSsz2Machine/Spec.lean`). `s.regs 4` is `RSP`. Addresses are natural numbers.

```lean
def lanesAt (m : Memory) (p : Nat) : FvSsz2.Model.Lanes4 :=
  Vector.ofFn fun i : Fin 25 => Vector.ofFn fun j : Fin 4 =>
    UInt64.ofNat (m.readLE (p + 32 * i.val + 8 * j.val) 8)

def wordsAt24 (m : Memory) (p : Nat) : Vector UInt64 24 :=
  Vector.ofFn fun k : Fin 24 => UInt64.ofNat (m.readLE (p + 8 * k.val) 8)

def StackCheckPasses (s : State) : Prop :=
  8 ≤ s.fsBase.toNat ∧
  s.mem.accessible (s.fsBase.toNat - 8) 8 false = true ∧
  (s.fsBase.toNat ≤ (s.regs 4).toNat ∨ (s.regs 4).toNat + 16 ≤ s.fsBase.toNat) ∧
  s.mem.accessible (s.mem.readLE (s.fsBase.toNat - 8) 8 + 16) 8 false = true ∧
  (s.mem.readLE (s.fsBase.toNat - 8) 8 + 24 ≤ (s.regs 4).toNat ∨
    (s.regs 4).toNat + 8 ≤ s.mem.readLE (s.fsBase.toNat - 8) 8 + 16) ∧
  s.mem.readLE (s.mem.readLE (s.fsBase.toNat - 8) 8 + 16) 8 + 680 < (s.regs 4).toNat

def KernelPre (a rc : BitVec 64) (s : State) : Prop :=
  StackCheckPasses s ∧
  808 ≤ (s.regs 4).toNat ∧
  s.mem.accessible ((s.regs 4).toNat - 808) 808 true = true ∧
  Buffer s a 800 true ∧
  Buffer s rc 192 false ∧
  (a.toNat + 800 ≤ (s.regs 4).toNat - 808 ∨ (s.regs 4).toNat + 8 ≤ a.toNat) ∧
  (rc.toNat + 192 ≤ (s.regs 4).toNat - 808 ∨ (s.regs 4).toNat ≤ rc.toNat) ∧
  (rc.toNat + 192 ≤ a.toNat ∨ a.toNat + 800 ≤ rc.toNat)

def KernelPost (a rc : BitVec 64) (s s' : State) : Prop :=
  (∀ (i : Fin 25) (j : Fin 4),
    s'.mem.readLE (a.toNat + 32 * i.val + 8 * j.val) 8 =
      ((FvSsz2.Model.keccakF1600x4 (lanesAt s.mem a.toNat)
        (wordsAt24 s.mem rc.toNat))[i.val][j.val]).toNat) ∧
  MemFrame s.mem s'.mem
    [(a.toNat, a.toNat + 800), ((s.regs 4).toNat - 808, (s.regs 4).toNat)]

theorem FvSsz2Machine.Kernel.correctness (a rc : BitVec 64) :
    Ensures0 Extracted.program Extracted.entry [a, rc] 0 (KernelPre a rc) (KernelPost a rc)
```

`Extracted.program` is the 2760 bytes of the function and the address of the one stub it can
reach, `runtime.morestack_noctxt`; `janus extract` copies them from the binary and `janus verify`
compares them with the binary again. `Ensures0` is Janus's contract for a Go assembly function
(`Janus/Amd64/GoABI0.lean`). Unfolded, the theorem reads:

> For all `a` and `rc`, every machine state `s` that is an ABI0 call of the function with the
> argument words `a` and `rc` and satisfies `KernelPre a rc`, and every admissible return address
> `ret`: started from `s` with `ret` written at `[RSP]`, the program reaches `ret` after finitely
> many instructions, without a fault and without reaching the stack-growth stub; on return
> `RSP` is the call's `RSP + 8` and `RBP`, the `FS` base and the direction flag are as at the
> call; and `KernelPost` holds between the call state and the return state.

`KernelPost` has two parts. For every `i < 25` and `j < 4`, the 8 bytes at `a + 32·i + 8·j` are
lane `[i][j]` of `Model.keccakF1600x4 a₀ rc₀`, where `a₀` is the `[25][4]uint64` at `a` and `rc₀`
the `[24]uint64` at `rc` in the memory of the call. `rc₀` is whatever 24 words are there: the
theorem does not mention the variable `roundConstants`. And `MemFrame`: every read that lies
outside both `[a, a + 800)` and `[RSP - 808, RSP)` gives the same bytes as at the call, and the
mapped regions are the same. The second range is the function's own frame: the saved `RBP` and
its 800 bytes of locals.

### What it assumes

From `CallSetupF` (the ABI0 call state):

- `RIP` is the entry of the function; the word at `8(RSP)` is `a` and the word at `16(RSP)` is
  `rc`; the 24 bytes at `RSP` (return address and both argument words) are writable and below
  `2^48`; the direction flag is clear.
- The return address is any address below `2^47` that is not inside the function's code and is
  not the stub.

From `KernelPre`:

- **The stack check passes** (`StackCheckPasses`). The function has a frame and no `NOSPLIT`, so
  the assembler put a stack check in front of it: it loads `g` from the thread-local slot at
  `FS:-8`, and calls `runtime.morestack_noctxt` unless `g.stackguard0 + 680 < RSP`. The
  precondition says that the slot and the word at `g + 16` are readable, that neither of them is
  the return-address slot, and that the comparison falls through. A call that has to grow the
  stack is outside the theorem. `R14` is not assumed to hold `g`: the code loads it.
- **The frame is writable**: the 808 bytes below `RSP`.
- **`*a` is writable** for 800 bytes and **`*rc` is readable** for 192 bytes.
- **The regions are apart**: `*a` from the frame and the return-address slot, `*rc` from the
  frame, and `*a` from `*rc`.

Nothing is assumed about the contents of `*a` or `*rc`, about alignment, or about any register
other than `RSP`.

The only call of the package, `keccakF1600x4(&a, &roundConstants)` in `hashPairs`
(`hash_amd64.go:61`), passes a local variable of the caller, which lies above the callee's
frame, and a global: by reading, it satisfies the three separation conditions. That is not a
theorem.

The witness `Kernel.Witness.nonvacuous` is a concrete call state (a stack around
`RSP = 0x100000`, `g`, the thread-local slot, 1024 zero bytes at `a`, 256 zero bytes at `rc`) for
which `janus verify` checked `CallSetupF`, `KernelPre` and the return with `KernelPost`.

### What it does not say

- Nothing about a call whose stack check fails, and nothing about the callers.
- Nothing about the registers on return beyond `RSP`, `RBP`, the `FS` base and `DF`. ABI0 makes
  all others scratch. In particular the effect of `VZEROUPPER` is not part of the statement.
- Keccak-f[1600] does not occur in it: the statement is about `Model.keccakF1600x4`, the
  transcription of the assembly, for any 24 words at `rc`. The theorem `permutes`, below, states
  the same call against the permutation of the specification.

### How the proof goes

`machine/FvSsz2Machine/` (1,738 lines of Lean for the four rows together):

- `Lanes.lean`: a YMM register is a natural number in Janus; `enc x` is the number that holds
  four 64-bit lanes. For each instruction of the kernel (`VPXOR`, `VPOR`, `VPADDQ`, `VPANDN`,
  `VPSLLQ`, `VPSRLQ` by a constant, `VPBROADCASTQ`), Janus's semantics on encoded operands is the
  encoding of the corresponding operation of `Model/Avx2.lean`. Janus ships such lemmas for 8-
  and 32-bit lanes only.
- `Kernel/RoundA.lean`, `Kernel/RoundB.lean`: one lemma per `ROUND` of the loop body, from a
  state that is described only by equations (the lanes of the input buffer, the five parity
  registers, the round constant). Each is one symbolic run of 215 instructions, after which the
  16 register values and the 26 stores are compared with `Model.x4Round`.
- `Kernel/Loop.lean`: the invariant at the loop head and induction on the iterations left; the
  result is `Model.x4Loop`. The model threads the frame through the rounds; `x4Round_irrel`
  (`Round.lean`) shows that a round overwrites all 25 lanes of its output, so the uninitialised
  frame of the machine does not matter.
- `Kernel.lean`: the prologue and the five `PARITY` macros up to the loop head, then the loop.
- `Kernel/Permutes.lean`: `permutes`, from `correctness` and `FvSsz2.Proofs.keccakF1600x4`.

`Exec.lean` holds three definitional equations (`rfl`) that keep Janus's simplifier from
rewriting inside the address function of AVX instructions that have no memory operand. Without
them each `VPADDQ` and `VPSRLQ` step that was timed cost about five seconds; with them a round
lemma elaborates in 30 to 45 seconds. They change what the tactic does, not what is
trusted.

## The kernel permutes four states: `permutes`

`correctness` is about the transcription of the assembly. `FvSsz2.Proofs.keccakF1600x4`
(`lean/FvSsz2/Proofs/Avx2.lean`, the claim `Claims.KeccakF1600x4`) is about that transcription
too: with the round constants of the package, it applies `Model.f1600` to each of the four
states. `FvSsz2Machine.Kernel.permutes` joins the two in one theorem that `janus verify`
accepted. Its statement mentions neither the transcription nor the proof about it
(`machine/FvSsz2Machine/Spec.lean`, with `KernelPre` as above):

```lean
def stateAt (m : Memory) (p : Nat) (j : Fin 4) : FvSsz2.Model.Lanes :=
  Vector.ofFn fun i : Fin 25 => UInt64.ofNat (m.readLE (p + 32 * i.val + 8 * j.val) 8)

def PermutesPre (a rc : BitVec 64) (s : State) : Prop :=
  KernelPre a rc s ∧
  (rc.toNat + 192 ≤ (s.regs 4).toNat ∨ (s.regs 4).toNat + 8 ≤ rc.toNat) ∧
  ∀ k : Fin 24,
    s.mem.readLE (rc.toNat + 8 * k.val) 8 = (FvSsz2.Model.roundConstants[k.val]).toNat

def PermutesPost (a : BitVec 64) (s s' : State) : Prop :=
  (∀ (j : Fin 4) (i : Fin 25),
    s'.mem.readLE (a.toNat + 32 * i.val + 8 * j.val) 8 =
      ((FvSsz2.Model.f1600 (stateAt s.mem a.toNat j))[i.val]).toNat) ∧
  MemFrame s.mem s'.mem
    [(a.toNat, a.toNat + 800), ((s.regs 4).toNat - 808, (s.regs 4).toNat)]

theorem FvSsz2Machine.Kernel.permutes (a rc : BitVec 64) :
    Ensures0 Extracted.program Extracted.entry [a, rc] 0 (PermutesPre a rc) (PermutesPost a)
```

`FvSsz2.Model.f1600` is the Keccak-f[1600] of the specification on 25 lanes
(`lean/FvSsz2/Model/Hash.lean`):

```lean
abbrev Lanes := Vector UInt64 25
def f1600 (a : Lanes) : Lanes := Lanes.ofState (keccakF a.toState)
```

Here `keccakF` is `EthLib.Cryptography.Hash.Keccak.keccakF`, and `toState` and `ofState` move
the 25 lanes into and out of EthLib's `State`, lane `(x, y)` at index `x + 5·y`.

In words: for every call that satisfies `PermutesPre a rc`, the bytes return as in
`correctness`, and for each of the four states `j` and each lane `i`, the 8 bytes at
`a + 32·i + 8·j` are lane `i` of Keccak-f[1600] of state `j` of the call, that is, of the 25
words that were at `a + 32·i + 8·j` for `i < 25`. The frame condition is that of `KernelPost`.

**What it adds over `correctness`.** The conclusion is the permutation of the specification
instead of `Model.keccakF1600x4`: a reader of the statement does not have to read the
transcription of the assembly or believe that it is a Keccak. The proof of
`Claims.KeccakF1600x4` (`lean/FvSsz2/Proofs/Avx2/`) becomes part of what Janus checks: it
compiled those modules from the sources and replayed them with `leanchecker`, 362 modules for
this theorem against 343 for `correctness`.

**What it assumes in addition** (`PermutesPre`):

- The 24 words at `rc` are `Model.roundConstants`, the initial value of the variable
  `roundConstants` (`hash_amd64.go:30`). `correctness` holds for any 24 words; this theorem is
  about these.
- The 192 bytes at `rc` do not contain the return-address slot `[RSP, RSP + 8)`. A precondition
  of `Ensures0` is evaluated before the caller's `CALL` writes the return address. If that slot
  were one of the 24 words, the code would run with another word than the one the precondition
  saw; `KernelPre` alone allows `rc = RSP`. The proof needs this condition.

The witness `Kernel.Permutes.Witness.nonvacuous` is the call state of the first witness with the
24 round constants in the memory at `rc`.

**With `Proofs.verified`.** `FvSsz2.Proofs.verified` (`lean/FvSsz2/Proofs/All.lean`) proves
every claim about the package as modelled. The AVX2 path of the model makes one call of the
kernel, `Model.keccakF1600x4 a Model.roundConstants`, and `Proofs.keccakF1600x4`, which
`permutes` uses, is one of the three parts of `Proofs.verified`. The two theorems together
give: on a processor with AVX2, the bytes of the kernel compute what the specification's
Keccak-f[1600] computes, for the one call that the package makes, given that this call
satisfies `KernelPre` and that the variable `roundConstants` holds its initial value at that
call (the third condition of `PermutesPre` then holds too: the variable is a global, not a
slot of the stack). These conditions are read off the Go source and not proved: `hashPairs`
passes `&a`, a local variable of its own frame, and `&roundConstants`, a global that no
statement of the package assigns, and `hashPairs` is not verified at this level. "On a processor with AVX2" is
the assumption of the model that the instructions execute; Go makes the call only when
`useAVX2` is set.

## The three leaves

These are ordinary compiled Go. Their theorems use `Ensures`/`EnsuresResults`, the contract for
Go's register calling convention.

```lean
theorem FvSsz2Machine.ChunkCount.correctness (n p : BitVec 64) (hp : p ≠ 0) :
    Ensures Extracted.program Extracted.entry [n, p]
      (fun s => StackWritable s 8 8)
      (fun _ s' => FvSsz2.Model.chunkCount (UInt64.ofBitVec n) (UInt64.ofBitVec p) =
        some (UInt64.ofBitVec (s'.regs 0)))

theorem FvSsz2Machine.ChunkCount.panics (n : BitVec 64) (ret : Nat)
    (hret : RetAddr Extracted.program ret) (s : State)
    (hs : CallSetup (Extracted.program.withExit ret) Extracted.entry [n, 0] s)
    (hpre : StackWritable s 16 8) : Panics (Extracted.program.withExit ret) s

theorem FvSsz2Machine.TreeDepth.correctness (chunks : BitVec 64) :
    EnsuresResults Extracted.program Extracted.entry [chunks] 1
      (fun s => StackWritable s 0 8)
      (fun r => r = [BitVec.ofNat 64 (FvSsz2.Model.treeDepth (UInt64.ofBitVec chunks))])

def FvSsz2Machine.KindSize.kindOf (x : BitVec 64) : FvSsz2.Model.Kind :=
  UInt8.ofBitVec (x.setWidth 8)

theorem FvSsz2Machine.KindSize.correctness (x : BitVec 64) :
    EnsuresResults Extracted.program Extracted.entry [x] 1
      (fun s => StackWritable s 0 8)
      (fun r => r = [BitVec.ofNat 64 (FvSsz2.Model.Kind.size (kindOf x))])
```

- `chunkCount`: for a divisor that is not zero the call returns and `RAX` holds the value of
  the model; for a zero divisor, where the model is `none`, the call reaches
  `runtime.panicdivide`. `StackWritable s k 8` asks for `k` writable bytes below `RSP` and the
  return-address slot. `panics` is stated on the call state that already holds the return
  address, the form Janus uses for theorems that are not an `Ensures`.
- `treeDepth`: `RAX` holds `Model.treeDepth`. The compiler turns `bits.Len64` into `BSR`, which
  leaves its destination undefined for a zero source (`chunks = 1`); Janus makes it an arbitrary
  value and the following `CMOVQEQ` replaces it. `Bits.lean` proves `Model.len64` equal to the
  bit length that `BSR` computes.
- `Kind.size`: `RAX` holds `Model.Kind.size` of the low byte of the argument register, for all
  256 values of that byte and whatever the other 56 bits are (a `uint8` argument leaves them
  unspecified). The report of `janus verify` prints the result as `(kindOf x).size`.

**These three are theorems about code that the package does not execute.** The functions are not
exported and the compiler inlines them into every caller, so a normal build contains no
out-of-line copy. The harness refers to them with `//go:linkname`, which makes the linker keep
the body the compiler generated for each. The theorems are about those bodies; the inlined
copies inside `sequence.Value`, `ByteVector`, `Container` and the other callers are separate
machine code and are not covered.

## The binary

| | |
|---|---|
| Source | `go/harness`: packages `ssz2` and `crypto/keccak` of go-ethereum at commit `5a467b0c044e568d6edac758db1d6c5ecafbc9c8` (`git archive`, without tests), under the module path `github.com/ethereum/go-ethereum`, so the symbols have the names they have in geth; `holiman/uint256` v1.3.2 and `golang.org/x/sys` v0.47.0 as in geth's `go.mod` |
| `main.go` | keeps the exported API of `ssz2` alive, and the three leaves by `//go:linkname` |
| Toolchain | `GOTOOLCHAIN=go1.26.10` |
| Build | `CGO_ENABLED=0 GOOS=linux GOARCH=amd64 GOAMD64=v1 go build -trimpath -buildvcs=false` in `go/harness` |
| File | `build/harness-amd64` (not committed; `scripts/build-harness.sh` rebuilds it) |
| SHA-256 | `abcd88bad9ecbb035a3f93f35d06f5f43e1331636387933263cd6ed1cc8a2b45` (`scripts/harness.sha256`) |

The build is reproducible on this machine: every rebuild gave this hash, also one with an
empty Go build cache.

A theorem is about the bytes of this file. It is not a theorem about a geth release binary:
another Go version may assemble the prologue differently, and another build may compile the
three leaves differently. Go 1.26.10 is the newest toolchain Janus v0.4.0 has runtime pins for;
geth's `go.mod` asks for Go 1.25.

## What is trusted

- **Janus's model of the instructions.** The theorems say what the bytes do according to
  `Janus.Amd64.decode` and `exec`. For AVX and AVX2 that model is validated against hardware
  only: Janus's `docs/SOUNDNESS.md` lists them among the classes that "are cross-checked against
  hardware oracles only, because the Sail x86 model has no semantics for them". The kernel is
  made of such instructions. The three leaves use scalar instructions only.
- **The limits of that model**: one thread, no signals, no asynchronous preemption, no garbage
  collector; memory is a set of regions below `2^48`; the CPU is assumed to execute AVX2 (Go
  guards the call with `useAVX2`).
- **Lean**: the kernel and `leanchecker`, with the three standard axioms.
- **The `janus` binary**: the copy of the bytes from the ELF file and the audit of the
  statements.
- **The statements**: the definitions quoted above, the Janus vocabulary they use, and the
  models under `lean/FvSsz2/Model/`; for `permutes` that is `Model.f1600`, and with it
  `keccakF` of `ethlibspec/` as the Keccak-f[1600] of the specification. Janus does not look
  into a definition of a dependency: it lists `Model.f1600` with its body and stops there.
  `machine/` takes `lean/` and `ethlibspec/` as path dependencies, which Janus accepts with
  `--allow-path-deps` and records by tree hash instead of by git revision (`fvssz2`
  `2fa71e4f…`, `ethlibspec` `a58c5b73…` in the reports): the models are the ones of the worktree
  at the time of the run.
- **The printed definitions.** In its reports Janus marks `lanesAt`, `KernelPost`, `stateAt`,
  `PermutesPost` and `kindOf` as "not round-tripped: read with care": it could not confirm that
  the printed text reads back as the definition. The likely cause is that their bodies use a
  type abbreviation of `lean/` (`Lanes4`, `Lanes`, `Kind`), which the environment Janus prints
  in does not unfold; the audit rejected a first statement of `KindSize` for that reason. Read
  these definitions in `machine/FvSsz2Machine/Spec.lean` and `KindSize.lean`, as quoted on this
  page.

Not trusted: the proofs, the tactics, and the lemmas of `machine/FvSsz2Machine/`.

## Rerunning

```sh
scripts/verify-machine.sh                # all four rows
scripts/verify-machine.sh kernel         # one row
```

The script rebuilds the harness and stops if its hash is not the one of
`scripts/harness.sha256`, then for each row runs `janus extract` and

```sh
janus verify machine/verified/<row> --proof machine/FvSsz2Machine/<Module>.lean \
  --proof-root machine --allow-path-deps --theorem <main> --theorem <witness>
```

with `JANUS_MEM_MAX=12G` and `LEAN_NUM_THREADS=4`, and fails unless `Verified:` was printed for
every theorem of the row. It unsets `LEAN_PATH`, so that no compiled module of the caller's
environment can take the place of one that Janus compiles from the sources. It needs
`janus` v0.4.0 on the `PATH` (or `JANUS=…`), `~/.elan` with
Lean 4.34.1, a Go toolchain that can fetch go1.26.10, and `machine/.lake/packages/janus`, which
`lake update` in `machine/` fetches at the pinned revision
`b5db64328e92cf4a5d5b87c32a9c66844b0d892b`.

A theorem that is in another module of the package than the `--proof` file is passed as
`<file>::<theorem>`; the kernel row passes `permutes` and its witness that way.

The reports in `machine/verified/` are from one run of the script with
`JANUS_CACHE_DIR=<empty directory>`: Janus built its framework and every module from source,
and replayed the modules of the kernel row with nothing taken from a replay cache, 343 for
`correctness` and 362 for `permutes` (the three rows after it reuse the replay of the framework
modules that the kernel row had just done). That run took 16 minutes 51 seconds on this
machine; the largest job peaked at 6.1 GiB. With the cache in `~/.cache/janus` warm the four
rows take under a minute, and two to three minutes when the modules of the kernel row have to
be compiled.

Files in `machine/verified/`:

- `<row>.verify.txt`: the output of `janus verify` for the row;
- `<row>/Extracted.lean`, `<row>/identity.json`: the extraction;
- `<row>/verified.json`, `<row>/verified/<theorem>.json`: Janus's reports.

The theorem modules import `Extracted`, which only `janus verify` supplies, so `lake build` in
`machine/` could cover the modules listed in `FvSsz2Machine.lean` at most, and none of the
theorems. It was not run; `janus verify` is the check.

## Findings

- No disagreement between the assembly as assembled and its transcription: for every input the
  bytes compute `Model.keccakF1600x4`. Likewise for the three leaves and their models,
  including the panic of `chunkCount` on a zero divisor.
- A precondition that reads memory which the return address may overwrite is not stable under
  the call. `permutes` therefore needs the words at `rc` apart from the return-address slot,
  which `correctness`, whose precondition reads nothing at `rc`, does not.
- A statement that passes a structure literal to a function whose parameter type is an
  abbreviation defined in a dependency (`Kind := UInt8`) is rejected by Janus's audit: the
  printed statement does not elaborate back. `KindSize` therefore names the argument with the
  definition `kindOf`, whose body the report discloses.
